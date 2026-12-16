#!/usr/bin/env bash
# Fetch the part of openai/math used by the proof, at the pinned commit, into openai-math/
# and apply the four memory adaptations in patches/. Git checks the sources against the commit.
set -euo pipefail
cd "$(dirname "$0")/.."
rev=d8a83e95f2784780115951f4e26343f0de305676
dir=openai-math
patch=$PWD/patches/openai-math-memory.patch
if [[ -e $dir ]]; then
    echo "$dir already exists. Delete it to fetch again." >&2
    exit 1
fi
tmp=$(mktemp -d "$PWD/.openai-math.XXXXXX")
trap 'rm -rf -- "${tmp:?}"' EXIT
git -C "$tmp" init -q
git -C "$tmp" remote add origin https://github.com/openai/math.git
git -C "$tmp" sparse-checkout set --cone \
    lean/OAI/NumberTheory/Transcendence lean/OAI/NumberTheory/Approximation
git -C "$tmp" fetch -q --depth 1 --filter=blob:none origin "$rev"
git -C "$tmp" -c advice.detachedHead=false checkout -q --detach "$rev"
git -C "$tmp" apply "$patch"
mv -- "$tmp" "$dir"
trap - EXIT
chmod 755 "$dir"
echo "Fetched openai/math at $rev. Local changes:"
git -C "$dir" status --short
