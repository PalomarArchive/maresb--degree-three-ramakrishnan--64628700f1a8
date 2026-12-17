#!/usr/bin/env python3
"""Check the exact OpenAI sources, using an optional local Git repository."""

import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = "https://github.com/openai/math.git"
REV = "d8a83e95f2784780115951f4e26343f0de305676"
# SHA-256 of the sorted list of vendored OAI/*.lean paths, one per line.
PATHS = "12181f2c2336feddeb7bee9ba1a8dce59028f0e09a8b26cf10d7942a5f0e8fa2"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args])


def tree(repo):
    rows = git(repo, "ls-tree", "-rz", REV, "--", "lean/OAI", "LICENSE")
    entries = {}
    for row in rows.split(b"\0"):
        if row:
            header, path = row.decode().split("\t", 1)
            mode, kind, oid = header.split()
            if mode == "100644" and kind == "blob":
                entries[path] = oid
    return entries


def inventory(root):
    if (root / "OAI").is_symlink():
        raise SystemExit("OAI must be a directory in this checkout")
    paths = []
    for path in (root / "OAI").rglob("*"):
        if path.is_symlink() or not (path.is_dir() or path.is_file()):
            raise SystemExit(f"Unexpected file type at {path}")
        if path.is_file() and path != root / "OAI/LICENSE":
            paths.append(path.relative_to(root).as_posix())
    paths.sort()
    if hashlib.sha256("".join(p + "\n" for p in paths).encode()).hexdigest() != PATHS:
        raise SystemExit("The set of vendored modules differs from the recorded import closure")
    return paths


def check(repo, tmp):
    if repo is None:
        repo = tmp / "upstream"
        git(tmp, "init", "-q", "--bare", str(repo))
        git(repo, "fetch", "--quiet", "--depth=1", "--no-tags", "--filter=blob:none", UPSTREAM, REV)
    pinned = tree(repo)
    paths = inventory(ROOT)
    # Reverse the patch in a disposable copy. This needs only Git tree hashes
    # from upstream, and ignores any uncommitted changes in a local checkout.
    copy = tmp / "copy"
    shutil.copytree(ROOT / "OAI", copy / "OAI")
    git(copy, "init", "-q")
    git(copy, "apply", "--reverse", "-p2", str(ROOT / "patches/openai-math.patch"))
    inventory(copy)
    for path in [*paths, "OAI/LICENSE"]:
        upstream = "LICENSE" if path == "OAI/LICENSE" else "lean/" + path
        content = (copy / path).read_bytes()
        oid = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
        if oid != pinned.get(upstream):
            raise SystemExit(f"{path} differs from openai/math at {REV} after reversing the patch")
    print(f"Verified {len(paths)} Lean files and OAI/LICENSE against openai/math at {REV} plus patch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="Local openai/math repository containing the pinned revision")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(args.repo, Path(work))
