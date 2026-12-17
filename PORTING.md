# Port to Lean 4.35.0-rc2

The [paper version](https://github.com/maresb/degree-three-ramakrishnan/tree/0aa9699cf794b2b5ecb3573c9a27b971af00ac7c)
uses Lean 4.34.1 and [Mathlib at `d13f23b`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
See [Reproducing the paper](README.md#reproducing-the-paper) for that build.
The port pins Lean 4.35.0-rc2 and
[Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55).
The nine resolved Git dependencies are in [lake-manifest.json](lake-manifest.json).

## Statement and proof

[Challenge.lean](Challenge.lean) imports only Mathlib. Its four theorem bodies are deliberate
placeholders for the comparator. The definitions also appear in
[DegreeThree/RamakrishnanStatement.lean](DegreeThree/RamakrishnanStatement.lean).
Keep them in sync, including the terms used to discharge side conditions. A locally generated
helper can acquire a different private name in each module and prevent a literal match.

[Solution.lean](Solution.lean) imports the proofs in [DegreeThree](DegreeThree). It removes
`instCommCStarAlgebraComplex` from instance search before stating the results so that addition
on the complex numbers elaborates along the same path in both modules. The four results
apply the proofs in [ShortStatements.lean](DegreeThree/ShortStatements.lean).
The [proof guide](PROOF.md) locates the mathematical steps.

### Checking the four proofs

The [`ShortPaper` section](DegreeThree/ShortStatements.lean#L20) of `ShortStatements.lean`
is unchanged, including the proofs. After building `Solution` in a full clone, you can
check the original file against the port by adjusting just its two import paths.

```sh
git show 0aa9699cf794b2b5ecb3573c9a27b971af00ac7c:ShortStatements.lean |
  sed 's/^import /import DegreeThree./' |
  lake env lean --stdin
```

Lean prints the axioms for Theorem 1, Corollary 2, Lemma 3 and equation (2).
Each uses only `propext`, `Classical.choice` and `Quot.sound`.

## Upstream sources

[OAI](OAI) contains the 3,276 Lean modules reached from the solution in
[openai/math at `d8a83e95f2784780115951f4e26343f0de305676`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI).
The upstream directory was `lean/OAI`. Its [Apache 2.0 licence](OAI/LICENSE) is copied
from the repository root. Each of the 24 modified files carries a change notice.
The other 3,252 files are byte-for-byte copies. Two modules outside this directory,
[Q23Imports](DegreeThree/Q23Imports.lean) and [Q23Paths](DegreeThree/Q23Paths.lean),
identify the parts of the upstream arguments that they adapt.

To check the sources, run one of these commands from the repository root.

```sh
python3 scripts/check-openai.py
python3 scripts/check-openai.py /path/to/local/openai-math
```

The first command fetches the pinned commit and trees. The second uses an existing Git
repository containing that commit and works offline. The [script](scripts/check-openai.py)
checks the module list, reverses [the patch](patches/openai-math.patch) in a temporary
copy and compares the Git object ID of every reconstructed file and the licence against
the pinned tree. The working directories of both repositories stay untouched.
The patch paths start at the upstream repository root. To inspect the changes in a
fresh checkout of that revision, use `git apply --check /path/to/openai-math.patch`
followed by `git apply /path/to/openai-math.patch`.

The earlier changes to `Deep/Absolute/PPOmegaAction.lean`,
`Deep/Absolute/PPProjective.lean` and `Deep/Frob/RelayEval.lean` in the paper version
are unnecessary here. All three are upstream copies. The use of `Piece.view_hpre` in
`Deep/Relative/Reflect.lean` is also restored.

## Changes to OpenAI modules

All paths below are relative to [OAI/NumberTheory/Transcendence](OAI/NumberTheory/Transcendence).

### Lean and Mathlib compatibility

| File | Change |
| --- | --- |
| `Arith/Place/Defs.lean` | Infer `AddMonoid.FG` for the ring of integers in both proofs. |
| `Arith/Place/Value.lean` | Rewrite the logarithm of an exponential with `WithZero.log_exp`. |
| `Curves/RCost/Height.lean` | Give instance synthesis a local budget of 200,000 heartbeats in three declarations. |
| `Deep/PBC/Stone.lean` | Pass the equality to the updated `ULift.ext`. |
| `Groups/Torus/Split.lean` | Use `Subgroup.fg_iff` with the finite generating set and its closure. |
| `MixedTate/KTheory/ConstructionMonoid.lean` | Supply the finite-set witness to `Subgroup.fg_iff` when constructing the group instance. |
| `MumfordTate/Refine/Sign.lean` | Specify the subtype in `Finset.map_erase`, identify the erased sets by extensionality and use `congr!` for the map comparison. |

### Cost of elaboration and kernel replay

An imported module can hide a definition during elaboration. The kernel replay of the
export checks the reachable bodies together. Comparing two presentations of the same
map or two choices of an instance can then expand a large underlying construction.
The changes below make the smaller equalities explicit or keep the construction behind
its proved interface. In particular, the opaque declarations for cohomology have bodies.
Lean checks the quotient construction and the proofs of its properties.

| File | Change |
| --- | --- |
| `Geo/Cx/Basic.lean` | Package cycles modulo boundaries with the projection, surjectivity and kernel formula. Lift homomorphisms through the projection and prove the equations on classes. This keeps the quotient out of later comparisons of nested complexes. |
| `Geo/Log/Space.lean` | Make `Theory.obj`, `Theory.map` and `TheoryMap.obj` abbreviations so the kernel unfolds the alias first. Restore their previous transparency for elaboration. |
| `Deep/Artin/Cross.lean` | Give `BETOp.isoZ` the mapping cone explicitly in `BETIsoZ_δB`. This keeps the ambient category of the cone the same on both sides of the comparison. |
| `Deep/Et/Adic.lean` | Give `etTowerX` the kernel unfolding behavior of a definition while keeping it reducible for elaboration. This lets the kernel compare the tower arguments before expanding its terms. |
| `Deep/Et/IntegralBC.lean` | Cancel a bijection on arbitrary complexes and deduce a quasi-isomorphism from a general base change map before specializing to stalks. |
| `Deep/Et/LocalBC.lean` | Prove compatibility of a fiber presentation for a transformation satisfying the lifted-point formula. Substitute the geometric transformation afterwards to avoid expanding its casts. |
| `Deep/Lisse/CellMatrices.lean` | Transport an integral class and its reduction along a lifted path in a single lemma for arbitrary endpoints. State the basis and its integrality on the fiber used by `BaseTransport`. |
| `Deep/Absolute/PPBatch.lean` | Separate the equality of the two forgetful functors on the second factor from the equality of pure tensors. |
| `Deep/Absolute/WeaveEt.lean` | Apply `tensorUp_baseChange` directly to the shift field of `pay_morph`. |
| `Deep/Relative/Reflect.lean` | Split the period comparison into equalities of linear maps, base changes and evaluations, then compose them in `period_toPiece`. |
| `Deep/Tray/PDFil.lean` | Isolate closure of the filtration under multiplication on the right in `F_mul_mem_right`. |
| `Deep/TraySh/SchemeUProof.lean` | Prove finiteness and base change of cell cohomology separately before assembling the instance. |
| `Arith/Local/KW.lean` | Bundle both generator conditions in one proposition so that the chosen inertia element and its specification use identical instances. |
| `MumfordTate/F/Boundary.lean` | Use `zhatFact` in the private cofinite-primes lemma, matching the witness in the boundary argument. |
| `MumfordTate/G/Concrete.lean` | Prove the filtration lemma for an arbitrary prime, then specialize to 2. This avoids comparing the generic and numerical proofs of primality inside the de Rham period ring. |
| `MumfordTate/M/MarkMarkerSpread.lean` | Establish agreement after spreading for an arbitrary cell before specializing to the stage. |
| `MumfordTate/Realization/Basic.lean` | Import `Arith.Local.Defs` and reuse its scoped primality instance in the Mumford–Tate namespace. This avoids comparing two witnesses inside p-adic fields and their modules. |

The local uses of `allowUnsafeReducibility` change the elaborator's transparency settings
for the indicated aliases. They add no axioms. The [comparator configuration](comparator.json)
allows only `propext`, `Classical.choice` and `Quot.sound`.
