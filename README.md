# Lean formalization of the degree-three Ramakrishnan conjecture

For every algebraic extension $K/\mathbb Q$ and every complex embedding $s\colon K\hookrightarrow\mathbb C$, this repository formally proves in Lean 4.34.1 that the normalized complex Rogers regulator $\mathcal R_s\colon \mathcal B(K)_{\mathbb Q}\to \mathbb C/\mathbb Q$ is **unconditionally injective**, that every complex representative of $\mathcal R_s(\beta)$ for $\beta\ne 0$ is **transcendental over $\mathbb Q$**, and that for any finite family $\beta_1,\ldots,\beta_r\in\mathcal B(K)_{\mathbb Q}$ with representatives $q_j$, a $\mathbb Q$-linear combination $\sum_j c_j q_j$ is algebraic over $\mathbb Q$ if and only if $\sum_j c_j\beta_j = 0$, if and only if $\sum_j c_j q_j\in\mathbb Q$.

Both components are proved unconditionally in Lean using only the three standard axioms `[propext, Classical.choice, Quot.sound]`:
- **Single-conjugate transcendence** (`RamakrishnanMain.lean`, `RamakrishnanDescent.lean`): a nonzero conjugate Bloch–Wigner volume implies transcendence at every embedding, plus the real Rogers specialization on $(0,1)$ and finite-support descent from number fields.
- **Unconditional Borel volume detection** (`BorelInterface.lean`, `BorelUpstream.lean`, `BorelPinch.lean`, `BorelSpan.lean`, `BorelPreBlochSymm.lean`, `BorelGTZCocycle.lean`, `BorelGL2Surj.lean`, `RamakrishnanBorel.lean`): eliminates the number-field volume-detection hypothesis `(V)` via a totally complex four-domino dimension pinch (Dupont–Sah $\mathrm{GL}_2$ surjectivity, Garoufalidis–Thurston–Zickert all-rank flag cocycle, OpenAI's formalized Borel rank bound and field-extension injectivity, and arithmetic interpolation for Bloch–Wigner volumes) followed by quadratic descent $F\hookrightarrow F(i)$.

## What to inspect

- [Public statements](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanStatement.lean) and [unconditional public statements](RamakrishnanUnconditionalStatement.lean) import **only Mathlib**. The rationalization map `unitTensor` kills roots of unity.
- [Paper theorem checks](PaperTypes.lean) and [short paper statements](ShortStatements.lean) apply the compiled proofs directly to the paper theorem types and print their axioms.
- [Unconditional assembly](RamakrishnanBorel.lean) proves `Ramakrishnan.numberFieldVolumeDetection` and `Ramakrishnan.ramakrishnan_degree3_unconditional`.
- [Main transcendence theorems](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanMain.lean) and [finite descent](RamakrishnanDescent.lean) remain unchanged from the pinned base archive, along with [Publication checks](PublicationChecks.lean) (`sextic_witness`).
- [Borel build script](build_borel.py), [type/closure checker](check_proofs.py), and [closure auditor](Replay.lean) reproduce the Borel build, `leanchecker` replay, axiom checks, and constant-closure audit (`248,184` reachable declarations across `6,766` modules, `2,724` in `OAI`).

To check only that the public statements compile with Mathlib alone, run `lake build RamakrishnanStatement RamakrishnanUnconditionalStatement`. For the full proof, use `LEAN_NUM_THREADS=1 lake build` after `scripts/fetch_openai_math.sh` and `lake exe cache get`.

The first 23 application modules come from `cc8153be976899aaa0a887740d0d0d6c8314b164` of `chern-simons-values`. The two files for the main statements and proofs have corrected comments only. Finite descent comes from `6d36c10d892321a71ddb99fed904ed7e489df38e` with the import and theorem name adjusted to match this assembly. The checks, the general verification script and its report belong to this edition of the supplement.

## Build with Lake

Install [elan](https://github.com/leanprover/elan), which reads the Lean version from `lean-toolchain`. From the root of the repository, run

```sh
scripts/fetch_openai_math.sh
lake exe cache get
lake build
```

The script downloads two folders of [openai/math](https://github.com/openai/math) at commit `d8a83e95f2784780115951f4e26343f0de305676` into `openai-math/` and applies a [patch to four files](patches/openai-math-memory.patch) that reduces memory use. The patch removes unused declarations from `PPOmegaAction`, generalizes a proof in `PPProjective` and uses the result in `RelayEval` and `Reflect`. Lean checks the patched files like all others, and the public statements import only Mathlib, so the patch cannot change what is proved.

The second command downloads compiled Mathlib files. The third compiles the upstream modules that the proof uses and all modules of this repository, then prints the axioms of the main results. The upstream part has about 3,100 modules and needs a lot of memory. One module alone used about 56 GB. On 16 December 2026 a build with `LEAN_NUM_THREADS=8` reached a 100 GB memory limit, and three modules were killed. Running `LEAN_NUM_THREADS=1 lake build` afterwards compiled the rest, since finished modules are kept. The two runs took 23 and 22 minutes. All modules compiled, and the main results use only `propext`, `Classical.choice` and `Quot.sound`.

To check only that the public statements compile, skip the script and run `lake build RamakrishnanStatement`. This needs only Mathlib.

Commit `c715452431a07df5c6e983da7237860974084fee` contains exactly the files of the archive cited in the paper. Later commits add the license and the Lake project, and edit this README. The sections below describe the archive and its own verification scripts, which do not use Lake.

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
