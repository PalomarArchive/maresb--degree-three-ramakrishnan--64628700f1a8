# Ramakrishnan's conjecture in degree three, for the Bloch group

The [Hexagon paper](https://hexagonmath.org/2612.03158) outlines the proof. Its links lead to the [proof guide](PROOF.md), where you can follow each step to the Lean source.

The [current build](#build-and-check) uses Lean 4.35.0-rc2 and is prepared for the [Palomar registry](https://palomar-registry.org). The [Lean 4.34.1 build described on page 3](#reproducing-the-paper) remains available. Both versions prove the [same four results](PROOF.md#main-results).

Let $K$ be an algebraic extension of $\mathbb Q$ and $s\colon K\hookrightarrow\mathbb C$ an embedding. The Rogers dilogarithm gives a regulator $`\mathcal R_s\colon \mathcal B(K)_{\mathbb Q}\to \mathbb C/\mathbb Q`$ on the rational Bloch group of $K$. [Challenge.lean](Challenge.lean) defines these objects from Mathlib and states four theorems. [Solution.lean](Solution.lean) proves them.

## The theorems

- **`regulator_injective_transcendental`.** The regulator and volume maps exist and are uniquely determined by the formulas on cycles. The regulator at $s$ is injective. If $\beta\ne 0$, every complex number $q$ with $q+\mathbb Q=\mathcal R_s(\beta)$ is transcendental.
- **`algebraic_combination_iff`.** Let $q_1,\ldots,q_r$ represent $\mathcal R_s(\beta_1),\ldots,\mathcal R_s(\beta_r)$ and let $c_1,\ldots,c_r$ be rational. Then $\sum_j c_jq_j$ is algebraic if and only if $\sum_j c_j\beta_j=0$, if and only if $\sum_j c_jq_j$ is rational. If the $\beta_j$ are linearly independent over $\mathbb Q$, so are $1,q_1,\ldots,q_r$.
- **`borel_volume_detection`.** For a number field, if a cycle has zero Bloch–Wigner volume at every complex embedding, then its class in the rational Bloch group is zero. This is the part of Borel's theorem that the proof needs.
- **`volume_eq`.** For any field embedded in $\mathbb C$, given the maps specified by `RegulatorData`, the volume at $s$ of a class $\beta$ with regulator representative $q$ is $D_s(\beta)=-4\pi^2\operatorname{Im}q$. The proof [constructs the maps](PROOF.md#construction-of-the-regulator) in this generality.

The first two results apply to algebraic extensions of $\mathbb Q$, including infinite extensions. The second includes the empty family, when both sums are zero. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. The four `sorry` placeholders in `Challenge.lean` mark the statements for comparison. There are none in the proof development.

## Scope

Ramakrishnan's [Conjecture 7.1.2](https://doi.org/10.1090/conm/083/991982) says that Beilinson's regulator is injective on the rational odd $K$-theory of the algebraic closure of $\mathbb Q$, in every degree. The first theorem is the degree-three case with the rational Bloch group in place of $K_3$ and the dilogarithm regulator in place of the Chern class.

The following are not formalized here.

- The isomorphism of $`\mathcal B(K)_{\mathbb Q}`$ with $`K_3(K)_{\mathbb Q}`$.
- The comparison of $\mathcal R_s$ with the Chern class. Up to nonzero rational factors, $(2\pi i)^2\mathcal R_s$ has the same imaginary part. Dupont, Hain and Zucker [conjecture](https://arxiv.org/pdf/alg-geom/9202023v2#page=4) that the full classes agree.
- Injectivity for transcendental extensions of $\mathbb Q$ inside $\mathbb C$. Neumann and Yang [state the conjecture](https://arxiv.org/pdf/math/9712225v1#page=10) for every subfield, which is stronger.
- Chern–Simons invariants of 3-manifolds.

## Sources

[Goel](https://hexagonmath.org/2612.01631v1) announced injectivity over the algebraic numbers in Theorem 1.2(3), and no priority is claimed for the mathematical result. Whether the Lean formalization is the first is unknown. [Krisman's work](https://hexagonmath.org/2612.01585v1) on the Rogers dilogarithm suggested the two-dimensional quotient in step 3 below. The proof derives the required comparison statements from the Lean library below, without the motivic hypotheses of either preprint. The regulator uses the wedge formula of [Neumann and Yang](https://arxiv.org/abs/math/9712224v1). The map from the homology of $\mathrm{GL}_n$ to the Bloch group uses the flag cross-ratios of Garoufalidis, Thurston and Zickert (Duke Math. J. 164, 2015).

The comparison of path periods, the rank bound in $K$-theory and the interpolation theorem come from OpenAI's Lean library in [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). The files that the proof uses are copied to [OAI](OAI). [PORTING.md](PORTING.md) lists every change to them.

## How the proof works

The five-term identities make the wedge formula and the Bloch–Wigner volume independent of the cycle representative. A decomposition of the logarithms gives a representative $q$ of the regulator. The wedge equation determines $q$ modulo $\mathbb Q$, and its imaginary part gives the volume identity.

Fix a nonzero class $\beta$ over $K$.

1. **Find a conjugate with nonzero volume.** The cycle and its wedge relation descend to a number field $F$. Flag cross-ratios give a natural surjection from a homological model of $`K_3(F)_{\mathbb Q}`$ to the rational Bloch group. Over $E=F(i)$ the model has rational dimension at most the number $r$ of complex places of $E$. Arithmetic interpolation shows that the volume vectors span $\mathbb C^r$ over $\mathbb C$. The composite from the model to the volume vectors is therefore injective over $E$. A lift over $F$ with all volumes zero maps to zero over $E$, hence is zero by injectivity of the extension map on the model.
2. **Exclude a rational representative.** If the regulator at $s$ were zero in $\mathbb C/\mathbb Q$, a Betti subspace built from path periods would be defined over $\mathbb Q$. OpenAI's comparison theorem transports it to the detecting embedding, where the subspace is stable under complex conjugation. Averaging a vector with constant coordinate $1$ with its conjugate gives a real vector with that same coordinate. The period identity then makes the regulator representative at the detecting embedding real, contradicting the nonzero volume.
3. **Exclude an algebraic irrational representative.** Write $T=(2\pi i)^2$. A two-dimensional quotient has period matrix with rows $(T,Tq)$ and $(0,1)$. If $q$ were algebraic, the comparison theorem would force the relation $X_{12}=qX_{11}$ to hold throughout the comparison orbit. An automorphism moving $q$ would give an element of this orbit violating the relation. Thus algebraicity would imply rationality, already excluded in step 2.

Injectivity follows by applying this to the kernel. For the assertion about linear combinations, use linearity and the fact that the representatives of zero are precisely the rational numbers.

## Files

| Path | Content |
| --- | --- |
| [Challenge.lean](Challenge.lean) | Definitions and the four statements. Imports only Mathlib. |
| [Solution.lean](Solution.lean) | The same statements with proofs. |
| [DegreeThree](DegreeThree) | The proof. |
| [OAI](OAI) | The part of OpenAI's library that the proof uses. |
| [comparator.json](comparator.json) | The theorems and axioms for the comparison of the two files. |
| [formalization.yaml](formalization.yaml) | Sources, authorship and scope. |

## Build and check

Install [elan](https://github.com/leanprover/elan), which reads the Lean version from `lean-toolchain`. From the root of the repository, run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The first command downloads compiled Mathlib files. The second builds the statement and proof. The third checks in a sandbox that `Solution.lean` proves the statements of `Challenge.lean` with the permitted axioms. On Linux it needs [bubblewrap](https://github.com/containers/bubblewrap) and permission to create the required namespaces.

### Local verification

The test used a fresh project clone with 16 CPUs and `LEAN_NUM_THREADS=16`. The nine
dependency revisions came from local Git objects. Mathlib's cache unpacked 8,723
files from a local cache. The build started without project build artifacts.

| Phase | Wall time | Peak memory |
| --- | ---: | ---: |
| Mathlib cache | 64 s | 0.80 GiB |
| Build Challenge and Solution | 1,407 s | 11.97 GiB |
| Compile and export the separate Challenge | 10 s | 2.43 GiB |
| Export Solution | 127 s | 9.78 GiB |
| Comparator, including Lean kernel replay | 2,511 s | 11.57 GiB |
| con-ron, verified mode with two workers | 185 s | 2.95 GiB |

The comparator matched all four theorems. Within that run, `leanchecker --from-export`
took about 2,419 seconds and reached 8.19 GiB of resident memory.
The [pinned con-ron checker](https://github.com/PalomarRegistry/PalomarSubmission/blob/371b10270cd842146ac1d535cfa756092da526ff/checker-revisions.json) accepted 243,357 declarations.
A separate advisory NanoDa run reached the local 19.2 GiB memory cap and gave no verdict.

The memory column estimates the peak sum of proportional set sizes across the processes
in each phase, sampled every 0.6–0.8 seconds. The checker runs overlapped locally.
The [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/371b10270cd842146ac1d535cfa756092da526ff#readme) runs them in sequence.
These figures depend on the machine, load and cache. The test used a shared host without
a dedicated 32 GiB memory limit.

This container denied bubblewrap permission to mount `/proc`. The local test compiled
the Challenge separately against Lean and the pinned Mathlib dependencies and ran
Comparator with `--inadvisably-no-sandbox` on precomputed exports. Both exports
matched the clean build byte for byte. The [full sandboxed preflight](https://submit.palomar-registry.org/llms.txt)
remains a separate check before submission.

## Reproducing the paper

[Hexagon v1](https://hexagonmath.org/pdf/2612.03158v1#page=3) describes the Lean 4.34.1 proof in [`ShortStatements.lean`](https://github.com/maresb/degree-three-ramakrishnan/blob/0aa9699cf794b2b5ecb3573c9a27b971af00ac7c/ShortStatements.lean). Commit [`0aa9699`](https://github.com/maresb/degree-three-ramakrishnan/tree/0aa9699cf794b2b5ecb3573c9a27b971af00ac7c) preserves that file, the pinned Mathlib version, the four-file OpenAI patch and the [verification log](https://github.com/maresb/degree-three-ramakrishnan/blob/0aa9699cf794b2b5ecb3573c9a27b971af00ac7c/verification.txt).

You can [check the paper's four proofs against the current build](PORTING.md#checking-the-four-proofs) by updating just two import paths. To reproduce the original build itself, run the following from a full clone. This keeps the two Lean versions in separate directories.

```sh
git worktree add --detach ../degree-three-hexagon-v1 0aa9699cf794b2b5ecb3573c9a27b971af00ac7c
cd ../degree-three-hexagon-v1
```

Follow the [original build and check instructions](https://github.com/maresb/degree-three-ramakrishnan/blob/0aa9699cf794b2b5ecb3573c9a27b971af00ac7c/README.md#build-with-lake) there. One module in that build used about 56 GB of memory. For the current build, the [porting notes](PORTING.md) explain the changes that reduce memory use and allow full kernel replay.

## Production and review

Ben Mares directed the research. GPT-6.3 Astra in OpenAI Codex, Gemini 4 Carbon in Google Antigravity and Claude in Claude Code adapted the argument and wrote the Lean application code. Claude prepared the initial port to Lean 4.35.0-rc2. GPT-6 in Codex revised the upstream proofs for kernel replay and tested the port. OpenAI records that an agent produced its library. AI systems compared the statements with the sources and the paper. No person has read the Lean proofs line by line.

## License

This repository is released under the [Apache License 2.0](LICENSE). The files in `OAI`, and parts of `DegreeThree/Q23Imports.lean` and `DegreeThree/Q23Paths.lean`, come from [openai/math](https://github.com/openai/math), which uses [the same license](OAI/LICENSE).
