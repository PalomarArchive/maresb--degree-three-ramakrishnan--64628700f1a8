# Lean formalization of Ramakrishnan's conjecture in degree three

For every algebraic extension $K/\mathbb Q$ and every embedding $s\colon K\hookrightarrow\mathbb C$, this repository proves in Lean 4.34.1 that the normalized regulator $`\mathcal R_s\colon \mathcal B(K)_{\mathbb Q}\to \mathbb C/\mathbb Q`$ is injective and that every representative of $\mathcal R_s(\beta)$ is transcendental when $\beta\ne 0$. For $`\beta_1,\ldots,\beta_r\in\mathcal B(K)_{\mathbb Q}`$ with representatives $q_j$ and rational $c_j$, the sum $\sum_j c_j q_j$ is algebraic if and only if $\sum_j c_j\beta_j = 0$, if and only if $\sum_j c_j q_j$ is rational.

The proof includes Borel's theorem in the form needed here: a class of the rational Bloch group of a number field is zero if its Bloch–Wigner volume vanishes at every embedding. No hypothesis is left open. The main results use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Ramakrishnan's [Conjecture 7.1.2](https://doi.org/10.1090/conm/083/991982) concerns the algebraic closure of $\mathbb Q$. The theorem is the Bloch group form of its degree-three case, with the rational Bloch group and its regulator in place of $K_3$ and Beilinson's Chern class. The repository does not treat that identification or the relation to Chern–Simons invariants of 3-manifolds. Up to nonzero rational factors, $(2\pi i)^2\mathcal R_s$ has the same imaginary part as the Chern class. Dupont, Hain and Zucker [conjecture](https://arxiv.org/pdf/alg-geom/9202023v2#page=4) that the full classes agree. Neumann and Yang [state the conjecture](https://arxiv.org/pdf/math/9712225v1#page=10) for every subfield of $\mathbb C$. That form is stronger and is not proved here.

**Paper.** [A Lean-verified proof of Ramakrishnan's conjecture in degree 3](https://hexagonmath.org/2612.03158) is a short paper that explains the proof.

## How the proof works

Fix a nonzero class $\beta$ over $K$.

1. **Some conjugate volume is nonzero.** The class comes from a number field $F$. By Borel's theorem, a class over $F$ is zero if its Bloch–Wigner volume vanishes at every embedding. To prove this, flag cross-ratios map a model of $`K_3(F)_{\mathbb Q}`$, built from the homology of general linear groups, onto the rational Bloch group. Over $E=F(i)$ the dimension of the model is at most the number $r$ of complex places, while the volume vectors span $\mathbb C^r$. The volume map on the model is therefore injective over $E$, and the model of $F$ embeds in that of $E$.
2. **A rational value would make every conjugate volume vanish.** The regulator at $s$ is built from periods of paths on the line without $0$ and $1$. If it is rational, a certain subspace for these periods is defined over $\mathbb Q$. OpenAI's comparison theorem carries a rational subspace to every conjugate embedding. There it is stable under complex conjugation, so it contains a real vector, and this makes the volume zero. This contradicts step 1.
3. **An algebraic irrational value is impossible.** A two-dimensional quotient of the same periods involves only $(2\pi i)^2$ and the regulator. If the value were algebraic and irrational, a field automorphism moving it would contradict the comparison theorem.

The path comparison, the bound on the $K$-theory model and the interpolation theorem behind the span come from [openai/math](https://github.com/openai/math). Steps 2 and 3 draw on [Krisman's work](https://hexagonmath.org/2612.01585v1) on the Rogers dilogarithm. [Goel](https://hexagonmath.org/2612.01631v1) announced injectivity over $\overline{\mathbb Q}$, and no priority is claimed for the mathematical result.

## Read the proof

- [ShortStatements.lean](ShortStatements.lean) states and proves the three main results and the volume identity.
- [RamakrishnanStatement.lean](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanStatement.lean) has the definitions and [RamakrishnanUnconditionalStatement.lean](RamakrishnanUnconditionalStatement.lean) the full theorem statement. Both depend only on Mathlib.
- [PROOF.md](PROOF.md) links the steps of the proof to their Lean declarations.

## Build with Lake

Install [elan](https://github.com/leanprover/elan), which reads the Lean version from `lean-toolchain`. From the root of the repository, run

```sh
sha256sum --check SHA256SUMS
scripts/fetch_openai_math.sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
```

The script downloads two folders of [openai/math](https://github.com/openai/math) at commit `d8a83e95f2784780115951f4e26343f0de305676` into `openai-math/` and applies a [patch to four files](patches/openai-math-memory.patch) that reduces memory use. The patch removes unused declarations from `PPOmegaAction`, generalizes a proof in `PPProjective` and uses the result in `RelayEval` and `Reflect`. Lean checks the patched files like all others, and the public statements import only Mathlib, so the patch cannot change what is proved.

The third command downloads compiled Mathlib files. The last one compiles the upstream modules that the proof uses and all library modules of this repository, then prints the axioms of the main results. It needs a lot of memory. One upstream module alone used about 56 GB. On 16 December 2026 a build with `LEAN_NUM_THREADS=8` reached a 100 GB memory limit, and three modules were killed. Running it again with one thread compiled the rest, since finished modules are kept. The two runs took 23 and 22 minutes. The modules for Borel's theorem took two more minutes.

To check only that the public statements compile, skip the script and run `lake build RamakrishnanStatement RamakrishnanUnconditionalStatement`. This needs only Mathlib.

## Check the result

After the build, run

```sh
scripts/check.sh
```

The [script](scripts/check.sh) stops with a nonzero status at the first failure. [CheckOriginal.lean](CheckOriginal.lean) writes out the main results from the public definitions and checks the compiled proofs against them. [ReplayShort.lean](ReplayShort.lean) follows every declaration used by these results and rejects any other axiom. `leanchecker` then checks the 37 modules of the proof again with Lean's kernel. It trusts the compiled Mathlib and OpenAI modules. [verification.txt](verification.txt) records the output of these commands.

## Build with the Python scripts

The Python scripts build the same proof with a separate copy of Lean. Only the Mathlib cache is fetched with Lake. They need Python 3.10 or later, Git, GNU tar, zstd and a filesystem supporting hard links on x86-64 Linux. Use a fresh directory for the workspace, since compiled files that already exist there are reused. The first script also requires 15 GiB of free space.

Set `archive` to the absolute path of [lean-4.34.1-linux.tar.zst](https://github.com/leanprover/lean4/releases/tag/v4.34.1). Set it in a shell at the root of this repository and continue there.

```sh
sha256sum --check SHA256SUMS
here=$PWD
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

The base script checks 4,594 original source blobs and adapts the same four modules as the patch. See the [exact transformations](20261215-q23-integration/replay.py) and [digests](20261215-q23-integration/receipt.json).

In the same shell, build the proof in three steps. The first compiles the path comparison and an explicit sextic example, the second the transcendence criterion and finite descent, and the third Borel's theorem and the main results.

```sh
python3 -B "$here/20261215-q23-lean/verify.py" \
  --work "$work" --out "$work/clean-q23-1" --jobs 1
python3 -B "$here/20261215-ramakrishnan-degree3-lean/verify.py" \
  --workspace "$work" --build --dest "$work/degree-three"
python3 -B "$here/build_borel.py" --work "$work"
python3 -B "$here/check_proofs.py" --work "$work" --audit-only
```

On 16 December 2026 the last three commands passed, starting from an existing `clean-q23-1` and empty output folders. With `--workers 8`, `build_borel.py` compiled 185 further upstream modules and 12 modules of this repository in about five minutes. It first compares the upstream files with the pinned commit. The whole sequence has not been run on an empty machine.

## Earlier edition

Commit [`c715452`](https://github.com/maresb/degree-three-ramakrishnan/tree/c715452431a07df5c6e983da7237860974084fee) is an earlier edition. It proves the transcendence criterion and finite descent but assumes volume detection over number fields. The three dated folders are unchanged since then, and their `verified.json` files record that build. The README of that commit describes its own verification.

## License

This repository is released under the [Apache License 2.0](LICENSE). Parts of `Q23Imports.lean` and `Q23Paths.lean` are adapted from [openai/math](https://github.com/openai/math), which uses [the same license](20261215-q23-lean/LICENSE-openai-math). The header of each file names the upstream source.
