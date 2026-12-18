import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


VALID = "prelude\n\nnamespace N\n\nuniverse «1»\n\nstructure Sample : Type «1»\n\nend N\n"


def patch(body):
    return "*** Begin Patch\n" + body + "\n*** End Patch"


def add(name, text):
    return f"*** Add File: {name}\n" + "\n".join("+" + line for line in text.splitlines())


class HookTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        hooks = self.root / ".codex/hooks"
        shutil.copytree(Path(__file__).parent, hooks)
        self.guard = hooks / "guard.py"
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        (self.root / "lakefile.toml").write_text(
            '[[lean_lib]]\nname="N"\n'
            'globs=["Foundations.+","Langlands.+"]\n'
            '[[lean_lib]]\nname="ProjectRoots"\n'
            'roots=["«Standard Library»","«Hilbert Problems»","«Millennium Problems»"]\n'
        )
        self.name = "Foundations/ToN/Sample.lean"
        self.path = self.root / self.name
        self.path.parent.mkdir(parents=True)
        self.path.write_text(VALID)

    def hook(self, tool, args, error=None, phase="PreToolUse", cwd=None, call="test"):
        event = dict(hook_event_name=phase, tool_name=tool, tool_input=args,
                     cwd=str(cwd or self.root), tool_use_id=call)
        result = subprocess.run([sys.executable, "-B", self.guard], cwd=self.root,
                                input=json.dumps(event), capture_output=True, text=True)
        self.assertEqual(result.returncode, 2 if error else 0, result.stderr)
        if error:
            self.assertIn(error, result.stderr)

    def test_add_checks_all_files_before_writing(self):
        for text, error in [(VALID + "-- forbidden\n", "comments"),
                            (VALID.replace("universe «1»", "universe «2»"), "expected «1»"),
                            (VALID.replace("end N", "end Bad"), "close namespace"),
                            (VALID.replace(" : Type «1»", ""), "result universe")]:
            with self.subTest(error=error):
                body = add("Foundations/A.lean", VALID) + "\n" + add("Foundations/B.lean", text)
                self.hook("apply_patch", {"input": patch(body)}, error)
                self.assertFalse((self.root / "Foundations/A.lean").exists())
                self.assertFalse((self.root / "Foundations/B.lean").exists())

    def test_only_standalone_pinned_source_links_are_comments(self):
        url = "https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656"
        args = {"file_path": self.name}
        for link in (url, url + "-L1657", url.replace("v4.37.1", "a" * 40)):
            self.hook("Write", dict(args, content=VALID.replace("structure", f"-- {link}\nstructure")))
        for comment in (f"-- source {url}", f"-- {url} text", f"/-- {url} -/",
                        "-- " + url.replace("v4.37.1", "main"), "-- " + url.split("#")[0],
                        "-- " + url.replace("github.com", "github.com.example"),
                        "-- " + url.replace("https:", "http:"), f"open Nat -- {url}"):
            with self.subTest(comment=comment):
                self.hook("Write", dict(args, content=VALID.replace("structure", comment + "\nstructure")), "comments")

    def test_foundations_require_prelude_once_on_line_one(self):
        body = VALID.removeprefix("prelude\n\n")
        for name in ("Foundations/A.lean", "Foundations/ZFC/A.lean", "Foundations/Lean/A.lean", self.name):
            with self.subTest(name=name):
                self.hook("Write", {"file_path": name, "content": VALID})
                for prefix in ("", "\nprelude\n", "module\nprelude\n", "import Init\n", "prelude\nprelude\n"):
                    self.hook("Write", {"file_path": name, "content": prefix + body}, "prelude")
        imported = VALID.replace("prelude", "prelude\nimport Foundations.ToN.N")
        self.hook("Write", {"file_path": self.name, "content": imported})
        self.hook("Write", {"file_path": "Foundations/ToN/N.lean", "content": imported}, "only permitted import")

    def test_foundation_rejects_extra_or_modified_imports(self):
        args = {"file_path": "Foundations/ToN/N.lean"}
        for command in ("import Init", "import Init.Prelude Extra", "public import Init.Prelude",
                        "import Init.Prelude\nimport Init.Prelude", "import Init.Prelude\nimport Extra",
                        "import Init.Prelude\n  Extra"):
            with self.subTest(command=command):
                source = VALID.replace("prelude", "prelude\n" + command)
                self.hook("Write", dict(args, content=source), "only permitted import")
        source = VALID.replace("prelude", "prelude\nimport Init.Prelude")
        self.hook("Write", dict(args, content=source))

    def test_standard_library_import_chain(self):
        for name, imports in (
            ("Foundations/ToN/N.lean", "import Init.Prelude\nimport «Standard Library».Async"),
            ("Standard Library/Async.lean", "import «Standard Library».Result"),
            ("Standard Library/Result.lean", "import Init.Prelude"),
        ):
            with self.subTest(name=name):
                source = VALID.replace("prelude", "prelude\n" + imports)
                args = {"file_path": name, "content": source}
                self.hook("Write", args)
                self.hook("Write", dict(args, content=source.removeprefix("prelude\n")), "prelude")
                for extra in ("import Init", imports):
                    bad = source.replace("namespace N", extra + "\nnamespace N")
                    self.hook("Write", dict(args, content=bad), "only permitted imports")

    def test_bootstrap_note_requires_the_pinned_source_and_import_in_n(self):
        link = "-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L26-L30"
        note = "-- Lean needs lcErased.\n-- Check for axiom dependencies."
        header = f"{link}\n{note}\nimport Init.Prelude"
        source = VALID.replace("prelude", "prelude\n\n" + header)
        args = {"file_path": "Foundations/ToN/N.lean"}
        self.hook("Write", dict(args, content=source))
        self.hook("Write", {"file_path": self.name, "content": source}, "comments")
        for invalid in (source.replace(link, ""), source.replace("v4.37.1", "main"),
                        source.replace("Prelude.lean", "Core.lean"), source.replace("import Init.Prelude", ""),
                        source.replace("structure", f"{link}\n{note}\nstructure")):
            with self.subTest(source=invalid):
                self.hook("Write", dict(args, content=invalid), "comments")

    def test_foundation_introduces_each_universe_at_first_use(self):
        path = "Foundations/ToN/N.lean"
        source = VALID.replace("end N", """universe «2»

structure Layout (Position : Type «1») (Symbol : Type «2») : Type (max «1» «2») where
  symbolAt : Position → Symbol

abbrev Space := Type «1»

end N""")
        self.hook("Write", {"file_path": path, "content": VALID})
        self.hook("apply_patch", patch(add(path, source)))
        for invalid, error in (
            (source.replace("universe «2»", ""), "declared universe"),
            (source.replace("universe «2»", "universe «3»"), "expected «2»"),
            (source.replace("universe «2»", "universe «1»"), "expected «2»"),
            (source.replace("universe «2»", "universe «2» «3»"), "one universe at a time"),
            (source.replace("universe «2»", "universes «2»"), "one universe at a time"),
            (source.replace("universe «2»", "").replace("universe «1»", "universe «1»\nuniverse «2»"),
             "move universe «2» directly before its first use"),
            (source.replace("end N", "universe «3»\nend N"), "unused universe «3»"),
        ):
            with self.subTest(source=invalid):
                self.hook("Write", {"file_path": path, "content": invalid}, error)

    def test_prime_universe_alphabet(self):
        symbols = ("«1»", "«2»", "«3»", "i", "«5»", "ζ", "«7»")
        declarations = "\n".join(f"universe {name}" for name in symbols)
        source = f"""prelude
namespace N
{declarations}
abbrev Levels := Sort (imax «1» «2» «3» i «5» ζ («7» + 1))
def step (A : Sort «1») := Time.Prime.{{«1» + 1}} (Time.Prime.{{«1»}} A)
end N
"""
        args = {"file_path": self.name}
        self.hook("Write", dict(args, content=source))
        for invalid, error in (
            (source.replace("«1»", "a"), "expected «1»"),
            (source.replace("«1»", "«0»"), "expected «1»"),
            (source.replace("universe i", "universe «4»"), "expected i"),
            (source.replace("universe ζ", "universe «6»"), "expected ζ"),
            (source.replace("end N", "universe «8»\nend N"), "Stop at 7"),
            (source.replace("Sort «1»", "Sort 1"), "declared universe"),
            (source.replace("«2» «3»", "«2» a"), "declared universe"),
            (source.replace(".{«1»}", ".{«8»}"), "declared universe"),
            (source.replace("def step", "def step.{a}"), "inline universe names"),
        ):
            with self.subTest(source=invalid):
                self.hook("Write", dict(args, content=invalid), error)

    def test_foundation_universes_follow_section_scope(self):
        path = "Foundations/ToN/N.lean"
        block = "section\nuniverse «2»\nabbrev Inner := Type «2»\nend\n"
        source = VALID.replace("end N", block + "abbrev Outer := Type «1»\nend N")
        self.hook("Write", {"file_path": path, "content": source})
        leaked = source.replace("Outer := Type «1»", "Outer := Type «2»")
        self.hook("Write", {"file_path": path, "content": leaked}, "declared universe")
        unused = source.replace(block, "section\nuniverse «2»\nend\n" + block)
        self.hook("Write", {"file_path": path, "content": unused}, "unused universe «2»")

    def test_prelude_is_forbidden_in_other_roots_and_on_moves(self):
        body = VALID.removeprefix("prelude\n\n")
        for root in ("Langlands", "Hilbert Problems", "Millennium Problems"):
            name = f"{root}/Foundations/A.lean"
            with self.subTest(root=root):
                self.hook("Write", {"file_path": name, "content": body})
                for prefix in ("prelude\n", "module prelude\n", "module\n  prelude\n", "import Init\nprelude\n"):
                    self.hook("Write", {"file_path": name, "content": prefix + body}, "outside Foundations")
        update = f"*** Update File: {self.name}\n*** Move to: Langlands/Sample.lean\n@@\n"
        self.hook("apply_patch", patch(update + " prelude"), "outside Foundations")
        self.hook("apply_patch", patch(update + "-prelude\n-\n namespace N"))

    def test_proposition_without_universe_parameters(self):
        text = "prelude\n\nnamespace N\n\ntheorem propext {p q : Prop} (h : p ↔ q) : p = q := by\n  exact ?_\n\nend N\n"
        args = {"file_path": self.name, "content": text}
        self.hook("Write", args)
        for level in ("Type «1»", "Sort «1»"):
            self.hook("Write", dict(args, content=text.replace("{p q", " {α : " + level + "} {p q")), "universe «1»")
        self.hook("Write", dict(args, content=text.replace("exact ?_", "exact id.{«2»} ?_")), "declared universe")

    def test_hunks_and_move_are_checked_as_a_complete_file(self):
        update = f"*** Update File: {self.name}\n*** Move to: Foundations/ToN/New.lean"
        hunks = "\n@@\n-universe «1»\n+universe «2»\n@@\n-structure Sample : Type «1»\n+structure Sample : Type «2»"
        self.hook("apply_patch", {"command": patch(update + hunks)}, "expected «1»")
        self.assertEqual(self.path.read_text(), VALID)
        self.assertFalse((self.path.parent / "New.lean").exists())
        self.hook("apply_patch", patch(update + "\n@@\n-namespace N\n+namespace Other"), "namespace N")
        self.hook("apply_patch", patch(update + "\n@@\n-structure Sample : Type «1»\n+structure New : Type «1»"))

    def test_existing_violations_block_move(self):
        self.path.write_text(VALID + "-- old\n")
        self.hook("apply_patch", patch(f"*** Update File: {self.name}\n*** Move to: Foundations/New.lean\n@@\n prelude"), "comments")

    def test_protected_paths_and_hooks(self):
        for name in ("lakefile.toml", "lean-toolchain", "Foundations/notes.md", "New.lean",
                     "Hilbert Problems/.gitkeep", "Millennium Problems/.gitkeep", "Standard Library/notes.md"):
            self.hook("apply_patch", patch(add(name, VALID)), "locked")
            self.hook("Write", {"file_path": name, "content": VALID}, "locked")
        self.hook("apply_patch", patch("*** Delete File: Foundations/ToN/N.lean"), "regular file")
        self.hook("apply_patch", patch(f"*** Update File: {self.name}\n*** Move to: other.txt\n@@\n prelude"), "locked")
        self.hook("apply_patch", patch(add(".codex/hooks/test.py", "pass")))
        self.hook("Write", {"file_path": ".codex/hooks.json", "content": "{}"})
        self.hook("apply_patch", patch(f"*** Delete File: {self.name}"))

    def test_relative_absolute_and_symlink_paths(self):
        self.hook("apply_patch", patch(add("New.lean", VALID)), cwd=self.path.parent)
        self.hook("apply_patch", patch(add(str(self.path.parent / "New.lean"), VALID)))
        self.hook("apply_patch", patch(add("../../lakefile.toml", VALID)), "locked", cwd=self.path.parent)
        (self.path.parent / "Link.lean").symlink_to(self.root / "lakefile.toml")
        self.hook("apply_patch", patch(add("Link.lean", VALID)), "symlink", cwd=self.path.parent)

    def test_editor_tools(self):
        args = {"file_path": self.name}
        self.hook("Write", dict(args, content=VALID + "-- bad"), "comments")
        self.hook("Edit", dict(args, old_string="Type «1»", new_string="Type «2»"), "declared universe")
        edits = [dict(old_string="Type «1»", new_string="Type «2»"),
                 dict(old_string="Type «2»", new_string="Type «1»")]
        self.hook("MultiEdit", dict(args, edits=edits))
        self.hook("MultiEdit", dict(args, edits=edits[:1]), "declared universe")
        self.assertEqual(self.path.read_text(), VALID)

    def test_post_formats_only_matching_preview(self):
        text = VALID.replace("\n\n", "\n", 2)
        args = {"file_path": self.name, "content": text}
        self.hook("Write", args)
        self.assertEqual(self.path.read_text(), VALID)
        self.path.write_text(text)
        self.hook("Write", args, phase="PostToolUse")
        self.assertEqual(self.path.read_text(), VALID)
        self.hook("Write", args)
        self.path.write_text(VALID + "\n")
        self.hook("Write", args, "differ from preview", phase="PostToolUse")
        self.assertEqual(self.path.read_text(), VALID + "\n")

    def test_rmdir_allows_only_empty_source_subdirectories(self):
        empty = self.root / "Foundations/Empty"
        empty.mkdir()
        (empty.parent / "Link").symlink_to(empty, target_is_directory=True)
        (self.root / "Outside").mkdir()
        self.hook("Bash", {"command": "rmdir Foundations/Empty"})
        self.hook("Bash", {"command": "rmdir -- Empty"}, cwd=empty.parent)
        self.hook("exec_command", {"cmd": "rmdir Empty", "workdir": str(empty.parent)})
        self.assertTrue(empty.is_dir())
        for path in ("Foundations/ToN", self.name, "Outside", "Foundations/Link",
                     "Foundations/../Outside", "Foundations/E*", "-p Foundations/Empty",
                     "Foundations/Empty Outside"):
            with self.subTest(path=path):
                self.hook("Bash", {"command": "rmdir " + path}, "rmdir")
        self.hook("Bash", {"command": "cd Foundations && rmdir Empty"}, "apply_patch")
        self.hook("Bash", {"command": "rm -r Foundations/Empty"}, "apply_patch")
        (empty / ".hidden").touch()
        self.hook("Bash", {"command": "rmdir Foundations/Empty"}, "empty")

    def test_shell(self):
        for cmd in ("git status --short", "git diff --cached --check", "git add -- sample.lean",
                    "git config --get remote.origin.url", "rg 'end N$' Foundations",
                    "git commit -m test", "git push origin main", "cat lakefile.toml | head -12"):
            self.hook("Bash", {"command": cmd})
        for cmd in ("rm lakefile.toml", "printf bad > file.lean", "git mv A.lean B.lean",
                    "git config key value", "echo $(touch x)", "echo a#b > file.lean",
                    "git apply changes.patch", "echo ok\npython3 script.py", "cat x | tee y.lean",
                    "sed -i 's/a/b/' f.lean", "find . -delete", "git diff --output=test",
                    "git status && touch x", "python3 -c 'open(\"File.lean\", \"w\")'"):
            self.hook("Bash", {"command": cmd}, "apply_patch")


if __name__ == "__main__":
    unittest.main()
