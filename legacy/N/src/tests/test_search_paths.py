"""Untrusted search metadata must not choose paths outside the registry cache."""
import os

import pytest

from n import packages, search
from n.jsonio import read, write


def source_for(package):
    return search._sources(None, [package])[0]


@pytest.mark.parametrize("digest", ["../outside", "../../../../outside", "/tmp/outside", r"a\b",
                                   ".", "..", "0" * 64])
def test_search_source_digest_is_bound_before_any_cache_access(package, tmp_path, monkeypatch, digest):
    source = {**source_for(package), "package_sha256": digest}
    monkeypatch.setattr(search, "_meta", lambda *args: pytest.fail("must not read a cache"))
    monkeypatch.setattr(search, "build_index", lambda *args: pytest.fail("must not write a cache"))
    with pytest.raises(ValueError, match="identity differs"):
        search.ensure_index(source, tmp_path / "registry")
    assert not (tmp_path / "registry").exists()


@pytest.mark.parametrize("name", ["../outside", "/tmp/outside", "another"])
def test_search_source_name_must_match_its_package(package, tmp_path, name):
    source = {**source_for(package), "name": name}
    with pytest.raises(ValueError, match="identity differs"):
        search.ensure_index(source, tmp_path / "registry")
    assert not (tmp_path / "registry").exists()


@pytest.mark.parametrize("digest", ["../outside", "/tmp/outside", "0" * 64])
def test_search_validates_manifest_identity_before_using_its_digest(package, tmp_path, digest):
    manifest = read(package / "manifest.json")
    manifest["package_sha256"] = digest
    write(package / "manifest.json", manifest)
    with pytest.raises(ValueError, match="manifest digest mismatch"):
        search.by_name("use", package_dirs=[package], registry_dir=tmp_path / "registry")
    assert not (tmp_path / "registry").exists()


@pytest.mark.parametrize("component", ["registry", "search", "scheme", "index"])
@pytest.mark.parametrize("dangling", [False, True])
def test_search_cache_rejects_symlink_components(package, tmp_path, component, dangling):
    source = source_for(package)
    root = tmp_path / "registry"
    scheme = root / "search" / search.SCHEME
    paths = {"registry": root, "search": root / "search", "scheme": scheme,
             "index": scheme / f"{source['package_sha256']}.sqlite"}
    link = paths[component]
    link.parent.mkdir(parents=True, exist_ok=True)
    outside = tmp_path / "outside"
    if not dangling:
        if component == "index":
            outside.write_text("unchanged")
        else:
            outside.mkdir()
            (outside / "sentinel").write_text("unchanged")
    link.symlink_to(outside, target_is_directory=component != "index")
    with pytest.raises(ValueError, match="symbolic link"):
        search.ensure_index(source, root)
    assert link.is_symlink()
    if not dangling:
        sentinel = outside if component == "index" else outside / "sentinel"
        assert sentinel.read_text() == "unchanged"
        if component != "index":
            assert list(outside.iterdir()) == [sentinel]
    else:
        assert not outside.exists()


@pytest.mark.parametrize("node", ["directory", "fifo"])
def test_search_rejects_nonregular_cache_before_building(package, tmp_path, monkeypatch, node):
    source = source_for(package)
    root = tmp_path / "registry"
    cache = root / "search" / search.SCHEME / f"{source['package_sha256']}.sqlite"
    cache.parent.mkdir(parents=True)
    if node == "directory":
        cache.mkdir()
    else:
        os.mkfifo(cache)
    monkeypatch.setattr(search, "build_index", lambda *args: pytest.fail("must reject before building"))
    with pytest.raises(ValueError, match="regular file"):
        search.ensure_index(source, root)


def test_search_manifest_symlink_is_rejected(package, tmp_path):
    path = package / "manifest.json"
    external = tmp_path / "manifest.json"
    path.rename(external)
    path.symlink_to(external)
    with pytest.raises(ValueError, match="symbolic links"):
        search.by_name("use", package_dirs=[package], registry_dir=tmp_path / "registry")


def test_normal_cache_reuse_and_search_with_uri_characters(package, tmp_path, monkeypatch):
    source = source_for(package)
    root = tmp_path / "registry ? # %"
    path, built = search.ensure_index(source, root)
    assert built["declarations"] == 9
    monkeypatch.setattr(packages, "artifact_digest", lambda *args: pytest.fail("cached query rehashes artifacts"))
    reused, built = search.ensure_index(source, root)
    assert reused == path and built is None
    assert [item["name"] for item in search.by_name("use", package_dirs=[package], registry_dir=root)] == ["useAx"]
