OUT ?= $(HOME)/Library/Caches/near-n/bootstrap
PREFIX ?= $(HOME)/.local
SEED ?= $(PREFIX)/bin/emit
REPO ?= near-research-org/N
export VERSION

.PHONY: check install

# The older seed reads one stream. Subsequent generations discover the web.
shared := ../stdlib/Core.n ../stdlib/Sequence.n
seed_sources := $(shared) ../stdlib/Bits.n Instructions.n Project.n Files.n Diagnostics.n Explain.n ARM64.n
project := $(abspath ..)
output := $(abspath $(OUT))

# Prefix expansions printed by --unfold.
keep := ⊙ ⊥ ⊥
root_tick := ⊙ τ $(keep)

# The linker passes the libSystem branch table in X2. Everything
# from the first stack frame through the return instruction comes from N.
define link
printf '.text\nLio:\n b _read\n b _write\n b _mmap\n b _fts_open\n b _fts_read\n b _fts_set\n b _fts_close\n b _lstat\n b _open\n b _close\n b _calloc\n b ___error\n.globl _main\n_main:\n adr x2, Lio\n .incbin "%s"\n' "$(OUT)/$(1)/body.bin" | \
  xcrun clang -arch arm64 -mmacosx-version-min=13.0 -x assembler -o "$(OUT)/$(1)/emit" -
endef

# Only the first generation needs an installed N emitter.
check:
	@test -x "$(SEED)" || { echo 'Install an N release with make install or set SEED to its executable path.' >&2; exit 1; }
	mkdir -p "$(OUT)/0" "$(OUT)/1" "$(OUT)/2"
	cat $(seed_sources) > "$(OUT)/seed"
	"$(SEED)" Emit < "$(OUT)/seed" > "$(OUT)/0/body.bin"
	$(call link,0)
	cd "$(project)" && "$(output)/0/emit" bootstrap/ARM64.n > "$(output)/1/body.bin"
	cmp "$(OUT)/0/body.bin" "$(OUT)/1/body.bin"
	$(call link,1)
	cd "$(project)" && "$(output)/1/emit" bootstrap/ARM64.n Emit > "$(output)/2/body.bin"
	cmp "$(OUT)/1/body.bin" "$(OUT)/2/body.bin"
	$(call link,2)
	cmp "$(OUT)/0/emit" "$(OUT)/1/emit"
	cmp "$(OUT)/1/emit" "$(OUT)/2/emit"
	# A fully unfolded Emit must reproduce the same machine code.
	cd "$(project)" && "$(output)/2/emit" --unfold bootstrap/ARM64.n > "$(output)/form"
	(printf 'body '; cat "$(OUT)/form") | "$(OUT)/2/emit" body > "$(OUT)/roundtrip.bin"
	cmp "$(OUT)/2/body.bin" "$(OUT)/roundtrip.bin"
	# A root tick wraps the lift. Evolution ticks the leaf inside it.
	printf 'keep $(keep)\nstep τ keep\nlift ↑ keep\nboth ∥ ⊙ step lift τ lift\n' | "$(OUT)/2/emit" --unfold both > "$(OUT)/ticks"
	printf '∥ $(root_tick) ↑ $(keep) ↑ $(root_tick) $(keep)\n' | cmp - "$(OUT)/ticks"
	(printf 'again '; cat "$(OUT)/ticks") | "$(OUT)/2/emit" --unfold again | cmp - "$(OUT)/ticks"
	# Polarity reverses a sequence, evolution preserves it, and ⊙ composes it.
	printf 'k $(keep)\ns ∘ ↑ k τ k\nx ⊙ ⊥ s\ny τ s\nz ⊙ s ⊥\nall ∥ x ∥ y z\n' | "$(OUT)/2/emit" --unfold all > "$(OUT)/forms"
	printf '∥ ∘ $(root_tick) ⊥ ↑ ⊥ ∥ ∘ ↑ $(root_tick) $(keep) $(root_tick) $(root_tick) $(keep) ↑ $(root_tick) ⊥\n' | cmp - "$(OUT)/forms"
	printf 'k $(keep)\ns ⊙ ∥ k ⊥ ∘ k k\n' | "$(OUT)/2/emit" --unfold s > "$(OUT)/parallel"
	printf '∥ ∘ $(keep) $(keep) ∘ ⊥ ⊥\n' | cmp - "$(OUT)/parallel"
	# The same body accepts a binary rule or two unary rules. Compare with
	# hand expansions, including the reversed operands of a user rule.
	printf '%s\n' 'k $(keep)' '𝒩 twice kira near kira near near' \
	  '𝒩 exchange kira l m ∥ kira l m kira m l' \
	  '𝒩 join near ↑ near' '𝒩 join l m ∘ m l' \
	  'a exchange join k ⊥' 'b exchange ↑ k τ' \
	  'c twice join join ⊥' 'actual ∥ a ∥ b c' > "$(OUT)/open.stream"
	"$(OUT)/2/emit" --unfold actual < "$(OUT)/open.stream" > "$(OUT)/open"
	printf 'k $(keep)\nexpected ∥ ∥ ∘ ⊥ k ∘ k ⊥ ∥ ∥ ↑ k τ ↑ τ k ∘ ↑ ⊥ ↑ ⊥\n' | \
	  "$(OUT)/2/emit" --unfold expected | cmp - "$(OUT)/open"
	# A fifth parameter can supply a four-argument rule through another mint.
	printf '%s\n' '𝒩 run kira l near m last kira l near m last' \
	  '𝒩 pairs l near m kira ∥ ∥ l near ∥ m kira' \
	  '𝒩 repeatFour kira near run kira near near near near' \
	  'result repeatFour pairs ⊥' | "$(OUT)/2/emit" --unfold result > "$(OUT)/four"
	printf '∥ ∥ ⊥ ⊥ ∥ ⊥ ⊥\n' | cmp - "$(OUT)/four"
	"$(OUT)/2/emit" --unfold join < "$(OUT)/open.stream" > "$(OUT)/invalid.bin"; test $$? -eq 1
	test ! -s "$(OUT)/invalid.bin"
	# Every declaration must check, even after the requested name.
	@for bad in '𝒩' '𝒩 f ⊥' '𝒩 f near' '𝒩 f near m ↑ near' '𝒩 f k ↑ k' \
	  '𝒩 f near f near' '𝒩 f near ∥ near later\nlater ⊥' '𝒩 f near ∥ near' \
	  'x twice ↑ k' 'x twice ∘' 'x twice ∘ k k' 'x twice twice k' \
	  '𝒩 join near τ near\nx join k' '𝒩 join l m ∥ l m\nx twice join k' \
	  '𝒩 join l m ∘ m l\nx twice join k' 'k ⊥' '𝒩 k near near'; do \
	  (cat "$(OUT)/open.stream"; printf '%b\n' "$$bad") | "$(OUT)/2/emit" --unfold k > "$(OUT)/invalid.bin"; \
	  rc=$$?; { test $$rc -eq 1 || test $$rc -eq 2; } && test ! -s "$(OUT)/invalid.bin" || \
	    { echo "Expected invalid mint for $$bad" >&2; exit 1; }; \
	done
	# Reserve whole tokens only. No retired spelling can be rebound or used.
	@for line in '⊥ ⊥' '↑ ⊥' '∥ ⊥' '∘ ⊥' 'τ ⊥' '⊙ ⊥' '⊤ ⊥' '→ ⊥' '† ⊥' 'x ⊤' 'x → ⊥' 'x † ⊥'; do \
	  printf 's ⊥\n%s\n' "$$line" | "$(OUT)/2/emit" --unfold s > "$(OUT)/invalid.bin"; \
	  test $$? -eq 1 && test ! -s "$(OUT)/invalid.bin" || { echo "Expected syntax error for $$line" >&2; exit 1; }; \
	done
	printf 'τ1 ⊥\n⊥1 τ1\ns ⊥1\n' | "$(OUT)/2/emit" --unfold s | grep -qx '⊥'
	# Check all declarations before either kind of output.
	printf 's ⊥\nbad τ\n' | "$(OUT)/2/emit" --unfold s > "$(OUT)/invalid.bin"; test $$? -eq 1
	test ! -s "$(OUT)/invalid.bin"
	printf 's ↑ missing\n' | "$(OUT)/2/emit" --unfold s > "$(OUT)/invalid.bin"; test $$? -eq 2
	test ! -s "$(OUT)/invalid.bin"
	printf 's τ ⊥\n' | "$(OUT)/2/emit" s > "$(OUT)/invalid.bin"; test $$? -eq 3
	test ! -s "$(OUT)/invalid.bin"
	printf '\300\003\137\326' > "$(OUT)/ret.bin"
	cd "$(project)" && "$(output)/2/emit" bootstrap/Instructions.n RET > "$(output)/instruction.bin"
	cmp "$(OUT)/ret.bin" "$(OUT)/instruction.bin"
	(cat "$(OUT)/seed"; printf 'instructionPair ∘ ⊙ flip RET MOV\n') | "$(OUT)/2/emit" instructionPair > "$(OUT)/pair.bin"
	printf '\340\003\001\252\051\240\374\077' | cmp - "$(OUT)/pair.bin"
	(cat "$(OUT)/seed"; printf '\nwords » move X0 X1 ⊙ flip RET\n') | \
	  "$(OUT)/2/emit" words | cmp - "$(OUT)/pair.bin"
	# A named and an inline instruction must have the same byte boundary.
	(cat "$(OUT)/seed"; printf '\nbranch word 94₁₆ 00₁₆ 00₁₆ 02₁₆\nprogram » branch RET\n') | \
	  "$(OUT)/2/emit" program > "$(OUT)/branch.bin"
	printf '\002\000\000\224\300\003\137\326' | cmp - "$(OUT)/branch.bin"
	(cat "$(OUT)/seed"; printf '\nprogram » word 94₁₆ 00₁₆ 00₁₆ 02₁₆ RET\n') | \
	  "$(OUT)/2/emit" program | cmp - "$(OUT)/branch.bin"
	printf 'bad ∘ ⊥\n' | "$(OUT)/2/emit" bad > "$(OUT)/invalid.bin"; test $$? -eq 1
	test ! -s "$(OUT)/invalid.bin"
	cd "$(project)" && "$(output)/2/emit" --unfold ToN.n > "$(output)/theory"
	(cat $(shared) ../stdlib/Natural.n ../stdlib/Logic.n ../ToN.n) | "$(OUT)/2/emit" --unfold ToN | cmp - "$(OUT)/theory"
	cd "$(project)" && "$(output)/2/emit" --unfold ToN.n pastCopy > "$(output)/past"
	cd "$(project)" && "$(output)/2/emit" --unfold ToN.n pastLeaves | cmp - "$(output)/past"
	# Check numeral results against raw tick chains, independently of +.
	@set -eu; cd "$(project)"; compiler="$(output)/2/emit"; \
	  check_ticks() { \
	    "$$compiler" --unfold "$$1" "$$2" > "$(output)/actual"; \
	    awk -v k="$$3" 'BEGIN {for(i=0;i<k;i++) printf "$(root_tick) "; print "$(keep)"}' | cmp - "$(output)/actual"; \
	  }; \
	  for n in 0 1 2 3 4 5 6 7 8 9 10; do check_ticks stdlib/Natural.n "$$n" "$$n"; done; \
	  check_ticks ToN.n scaleProbe 42
	# Both readings of observe, with explicit expected trees from N.Observation.
	@set -eu; cd "$(project)"; compiler="$(output)/2/emit"; \
	  check_tree() { \
	    "$$compiler" --unfold ToN.n "$$1" > "$(output)/actual"; \
	    printf '%s\n' "$$2" | cmp - "$(output)/actual"; \
	  }; \
	  z='$(keep)'; a="$(root_tick) $$z"; b="$(root_tick) $$a"; \
	  check_tree naturalOrder "∥ $$z ∥ $$a $$a"; \
	  check_tree naturalReverse "∥ $$z ∥ $$a $$a"; \
	  check_tree liftOrder "∥ ↑ $$z ∥ ↑ $$a ↑ $$a"; \
	  check_tree liftReverse "∥ ↑ $$z ∥ ↑ $$a $(root_tick) ↑ $$z"; \
	  check_tree paceOne "∥ $$a ∥ $$b $$b"; \
	  check_tree paceTwo "∥ $$z ∥ $$a $$b"; \
	  check_tree beforeRun "∥ ∘ $$z $$z ∥ ∘ $$a $$a ∘ $$b $$z"; \
	  check_tree afterRun "∥ $$z ∥ $$b $$b"
	(cat ../stdlib/Core.n ../stdlib/Natural.n; echo 'bad + 1') | \
	  "$(OUT)/2/emit" --unfold bad > "$(OUT)/invalid.bin"; test $$? -eq 1
	test ! -s "$(OUT)/invalid.bin"
	# Emit all 256 named bytes. Each word stores its low byte first.
	(cat "$(OUT)/seed"; LC_ALL=C awk 'BEGIN { \
	  for(i=0;i<256;i+=4) printf "group%d word %02X₁₆ %02X₁₆ %02X₁₆ %02X₁₆\n",i,i+3,i+2,i+1,i; \
	  printf "allBytes "; for(i=0;i<252;i+=4) printf "» group%d ",i; print "group252" }') | \
	  "$(OUT)/2/emit" allBytes > "$(OUT)/bytes.bin"
	LC_ALL=C awk 'BEGIN {for(i=0;i<256;i++) printf "%c",i}' | cmp - "$(OUT)/bytes.bin"
	# Overloads across files, forward references and a file cycle with finite mints.
	@set -eu; compiler="$(output)/2/emit"; \
	  web=$$(mktemp -d "$(output)/.web.XXXXXXXX"); cd "$$web"; \
	  trap 'rm -rf "$$web"' EXIT; \
	  mkdir 'new folder' .hidden; \
	  printf '%s\n' '𝒩 probe l m ⊙ l m' 'six twice probe three' 'three τ τ τ zero' 'zero ⊙ ⊥ ⊥' > values.n; \
	  printf '%s\n' '𝒩 probe near τ near' '𝒩 twice kira near kira near near' 'seven probe six' > 'new folder/rules.n'; \
	  printf '%s\n' 'unused badName' 'loop τ loop' 'a b' 'b a' 'answer ∥ six seven' > demo.n; \
	  printf 'six ⊥\n' > .hidden/skip.n; cp .hidden/skip.n .skip.n; ln -s values.n skip.n; \
	  printf 'k ⊙ ⊥ ⊥\ns τ τ τ τ τ τ k\nr ∥ s τ s\n' | "$$compiler" --unfold r > want; \
	  "$$compiler" --unfold demo.n | cmp - want; \
	  mv 'new folder/rules.n' before.n; "$$compiler" --unfold ./demo.n answer | cmp - want; \
	  reject() { rc=0; "$$compiler" --unfold demo.n "$$1" > got || rc=$$?; test "$$rc" -eq "$$2"; test ! -s got; }; \
	  reject unused 2; reject loop 1; reject a 1; reject three 2; \
	  printf '𝒩 probe near ↑ near\n' > extra.n; reject answer 1; \
	  printf 'six ⊥\n' > extra.n; reject answer 1; \
	  printf 'tiny deep\n' > tiny.n; \
	  printf '%s\n' 'pair ∥ zero zero' 'four ∥ pair pair' 'byte ∥ four four' 'half ∘ byte byte' 'ins ∘ half half' > deep.n; \
	  awk 'BEGIN {printf "deep "; for(i=1;i<2100;i++) printf "∘ ins "; print "ins"}' >> deep.n; \
	  "$$compiler" tiny.n > got; dd if=/dev/zero bs=4 count=2100 2>/dev/null | cmp - got
	# Errors retain exit status, leave stdout empty and locate the actual source.
	@set -eu; compiler="$(output)/2/emit"; \
	  web=$$(mktemp -d "$(output)/.reports.XXXXXXXX"); cd "$$web"; \
	  trap 'rm -rf "$$web"' EXIT; \
	  expect_error() { code=$$1; message=$$2; shift 2; rc=0; \
	    "$$compiler" "$$@" >out 2>err || rc=$$?; \
	    test "$$rc" = "$$code"; test ! -s out; printf '%s\n' "$$message" | cmp - err; }; \
	  printf '# comment\n\n𝒩 bad x ∥ x\n' | expect_error 1 '<stdin>:3: no complete reading: bad' --unfold bad; \
	  printf 'a τ ⊥\n' | expect_error 3 'expected whole ARM64 instructions: a' a; \
	  printf 'entry use\n' >main.n; mkdir 'sub dir'; \
	  printf '# comment\r\n\r\nuse missing' >'sub dir/β.n'; \
	  expect_error 2 './sub dir/β.n:3: unknown name: missing in use' --unfold main.n; \
	  printf '\nuse other\nother use\n' >'sub dir/β.n'; \
	  expect_error 1 './sub dir/β.n:2: cyclic dependency: use' --unfold main.n; \
	  printf '𝒩 swap kira l m near kira m l near\nuse swap ∥ ↑ ⊥ ↑ ⊥\n' >'sub dir/β.n'; \
	  expect_error 1 './sub dir/β.n:2: ambiguous mint: use' --unfold main.n; \
	  printf '%s\n' './sub dir/β.n:2: ambiguous mint: use' \
	    'swap kira/2 l/0 m/1 near/0 = kira m l near' \
	    'swap kira/2 l/1 m/0 near/0 = kira m l near' > want; \
	  expect_error 1 "$$(cat want)" --explain main.n; \
	  expect_error 2 './main.n: unknown name: swap' --explain main.n swap; \
	  printf '𝒩 f x y y x\n' > family.n; \
	  "$$compiler" --explain family.n f > actual; echo 'f x/0 y/1 = y x' | cmp - actual; \
	  printf '𝒩 y v ↑ v\n' > y.n; \
	  "$$compiler" --explain family.n f > actual; echo 'f x/0 = y y x' | cmp - actual
	# --explain preserves alternative readings, parameter order and arbitrary ranks.
	@set -eu; cd "$(project)"; compiler="$(output)/2/emit"; \
	  "$$compiler" --explain stdlib/Core.n Δ | grep -Fx 'Δ kira/2 near/0 = kira near near'; \
	  "$$compiler" --explain stdlib/Core.n ∘₁ | grep -Fx '∘₁ l/1 m/1 near/0 = l · m/1 near'; \
	  "$$compiler" --explain stdlib/Natural.n + | grep -Fx '+ l/0 m/0 = ⊙ l m'; \
	  "$$compiler" --explain ToN.n apart > "$(output)/readings"; \
	  printf '%s\n' 'apart near/0 = crossed ∥/2 ↑ near ↑/1 near' \
	    'apart near/0 = crossed ∥/2 ↑/1 near ↑ near' | cmp - "$(output)/readings"; \
	  "$$compiler" --explain ToN.n > "$(output)/explained"; \
	  (printf 'ToN = '; cat "$(output)/theory") | cmp - "$(output)/explained"; \
	  printf '𝒩 sample kira l kira l l l l l l l l l l l l\n' | "$$compiler" --explain sample | \
	    grep -Fx 'sample kira/12 l/0 = kira l l l l l l l l l l l l'; \
	  printf '𝒩 f x x\n𝒩 f l m ∥ l m\n' | "$$compiler" --explain f > "$(output)/overloads"; \
	  printf 'f l/0 m/0 = ∥ l m\nf x/0 = x\n' | cmp - "$(output)/overloads"
	codesign --verify "$(OUT)/2/emit"
	install -m 755 "$(OUT)/2/emit" "$(OUT)/emit"

# Each release lives in its own directory. Only the active symlink moves.
install:
	@set -eu; \
	tag="$$VERSION"; \
	if [ -z "$$tag" ]; then \
	  tag=$$(gh release list -R "$(REPO)" --exclude-drafts --exclude-pre-releases --json tagName \
	    --jq '[.[].tagName | select(startswith("n-v"))][0] // empty'); \
	fi; \
	printf '%s\n' "$$tag" | grep -Eq '^n-v[0-9]+\.[0-9]+\.[0-9]+$$' || { echo 'Expected a release such as n-v0.1.0' >&2; exit 1; }; \
	root="$(PREFIX)/share/near-n"; active="$(PREFIX)/bin/emit"; \
	if [ -e "$$active" ] || [ -L "$$active" ]; then \
	  case "$$(readlink "$$active" || true)" in "$$root"/n-v*/emit-macos-arm64) ;; *) echo "Refusing to replace $$active" >&2; exit 1 ;; esac; \
	fi; \
	mkdir -p "$$root" "$(PREFIX)/bin"; \
	if [ ! -d "$$root/$$tag" ]; then \
	  tmp=$$(mktemp -d "$$root/.install.XXXXXXXX"); \
	  trap 'rm -f "$$tmp/emit-macos-arm64" "$$tmp/SHA256SUMS"; rmdir "$$tmp"' EXIT; \
	  gh release download "$$tag" -R "$(REPO)" -D "$$tmp" -p emit-macos-arm64 -p SHA256SUMS; \
	  (cd "$$tmp" && shasum -a 256 emit-macos-arm64 | cmp - SHA256SUMS && codesign --verify emit-macos-arm64); \
	  chmod 755 "$$tmp/emit-macos-arm64"; \
	  mv "$$tmp" "$$root/$$tag"; trap - EXIT; \
	fi; \
	(cd "$$root/$$tag" && shasum -a 256 emit-macos-arm64 | cmp - SHA256SUMS); \
	ln -sfn "$$root/$$tag/emit-macos-arm64" "$$active"; \
	echo "Installed $$tag at $$active"
