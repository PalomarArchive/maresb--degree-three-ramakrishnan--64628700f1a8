# Lean supplement for Ramakrishnan’s conjecture in degree three

For an algebraic extension of the rationals, a nonzero Bloch–Wigner volume at one embedding implies transcendence of every normalized complex regulator representative at every embedding. The kernel inclusion alone excludes rational representatives. The argument for algebraic irrational values uses the comparison theorem again. The real specialization allows rational coefficients and a rational additive constant.

Full injectivity in Lean takes [number field volume detection](RamakrishnanDescent.lean) as a hypothesis. The paper uses Borel's theorem to supply it. The identification of the instanton level and the geometric interpretation of the regulator are external to this code. In particular, the arithmetic example and the class of the represented fundamental cycle are separate applications.

## What to inspect

- [Public statements](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanStatement.lean) use only Mathlib. The rationalization map `unitTensor` kills roots of unity.
- [Main theorems](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanMain.lean) use the comparison library. [Finite descent](RamakrishnanDescent.lean) reduces joint detection to finite extensions of the rationals.
- [Publication checks](PublicationChecks.lean) check all four theorems against the public statements, the two descent results with their hypothesis, and definitional equality with the [original Q23 statement](20261215-q23-lean/Q23Statement.lean). The theorem `Ramakrishnan.sextic_witness` exhibits a nonzero class with zero volume at the real embedding and nonzero volume at another embedding.

The first 23 application modules come from `cc8153be976899aaa0a887740d0d0d6c8314b164` of `chern-simons-values`. The two files for the main statements and proofs have corrected comments only. Finite descent comes from `6d36c10d892321a71ddb99fed904ed7e489df38e` with the import and theorem name adjusted to match this assembly. The checks, the general verification script and its report belong to this edition of the supplement.

## Check the archived records

Use Python 3.10 or later. Run from the extracted `degree-three-lean` directory. The SHA-256 printed in the paper identifies the whole ZIP. The manifest checks the individual files.

```sh
set -eu
here=$PWD
sha256sum --check SHA256SUMS
python3 -B 20261215-q23-integration/replay.py
python3 -B 20261215-q23-lean/verify.py
python3 -B 20261215-ramakrishnan-degree3-lean/verify.py
```

These commands check the archived sources, version pins, axiom reports, control results and replay lists offline. Only the build below invokes Lean. The offline checks cannot by themselves establish theorem types.

## Prepare a fresh build

Use a fresh directory on x86-64 Linux, with Git, Python, GNU tar, zstd and a filesystem supporting hard links. The upstream build is substantial. The local verification of the article reused the compiled base. The following complete bootstrap has not been tested end to end from an empty machine.

Set `archive` to the absolute path of [lean-4.34.1-linux.tar.zst](https://github.com/leanprover/lean4/releases/tag/v4.34.1). Continue in the same shell.

```sh
work=$(mktemp -d)
cd "$work"
cp "$archive" lean.tar.zst
echo "47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4  lean.tar.zst" | sha256sum --check
mkdir lean
tar --zstd -xf lean.tar.zst -C lean --strip-components=1
export PATH="$work/lean/bin:$PATH"

git clone --filter=blob:none --no-checkout https://github.com/openai/math.git source
git -C source sparse-checkout init --cone
git -C source sparse-checkout set lean/OAI/NumberTheory/Transcendence
git -C source checkout --detach d8a83e95f2784780115951f4e26343f0de305676
git -C source checkout --ignore-skip-worktree-bits HEAD -- lean/OAI/NumberTheory/Approximation/Weak.lean
python3 -B "$here/20261215-q23-integration/replay.py" --work "$work" --action inputs

git clone --no-checkout https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
(cd mathlib && lake exe cache get)
python3 -B "$here/20261215-q23-integration/replay.py" --work "$work" --action build --jobs 1
```

The base script checks 4,594 original source blobs. It adapts four modules in a separate build directory to reduce memory use. It omits unused declarations in `PPOmegaAction`, generalizes a proof in `PPProjective` and uses the resulting identity in `Reflect` and `RelayEval`. See the [exact transformations](20261215-q23-integration/replay.py) and [digests](20261215-q23-integration/receipt.json). The path assembly in [Q23Imports.lean](20261215-q23-lean/Q23Imports.lean) credits the upstream source and includes the [license](20261215-q23-lean/LICENSE-openai-math).

## Compile and replay the application

With the prepared workspace above, run these commands in order. The first build compiles 31 additional upstream modules and the 17 modules of the example. The second uses those imports to compile the six general modules, finite descent and the publication checks sequentially. Both output directories must be new. Omitting `--dest` on the second command allocates a unique temporary directory and prints its path.

```sh
python3 -B "$here/20261215-q23-lean/verify.py" \
  --work "$work" --out "$work/clean-q23-1" --jobs 1
python3 -B "$here/20261215-ramakrishnan-degree3-lean/verify.py" \
  --workspace "$work" --build --dest "$work/degree-three"
cmp "$work/clean-q23-1/verified.json" "$here/20261215-q23-lean/verified.json"
cmp "$work/degree-three/verified.json" "$here/20261215-ramakrishnan-degree3-lean/verified.json"
```

Both builds run `leanchecker -v` against their imports. This uses the same Lean kernel and trusts the imported objects. All seven declarations in Section 8 should report exactly `propext`, `Classical.choice` and `Quot.sound`. The general build checks the OpenAI source revision, the example report against the archived digest and its 17 sources, and the hashes of the statement, descent and checking files. It compiles the statement without the comparison library on the search path.

The negative controls require the specific diagnostics for a proof placeholder and an unavailable OpenAI import, and check that the axiom validator rejects an added axiom. A fourth control replaces the four proofs with proofs of the real inequality `3/2 < 2` under the same names. Their axiom lists still match. Each must fail the corresponding type check. The reports are written to the new output directories only.

## License

This repository is released under the [Apache License 2.0](LICENSE). Parts of `Q23Imports.lean` and `Q23Paths.lean` are adapted from [openai/math](https://github.com/openai/math), which uses [the same license](20261215-q23-lean/LICENSE-openai-math). The header of each file names the upstream source.
