# Guide to the proof

The [Hexagon paper](https://hexagonmath.org/pdf/2612.03158v1) links directly to the headings on this page. Each section points to the current Lean proof. For the Lean 4.34.1 version described on page 3, see the [original proof guide](https://github.com/maresb/degree-three-ramakrishnan/blob/0aa9699cf794b2b5ecb3573c9a27b971af00ac7c/PROOF.md) and [build instructions](README.md#reproducing-the-paper).

<!-- Keep the headings fixed for the links in Hexagon 2612.03158v1. Update source line numbers when declarations move. -->

Throughout, $K$ is an algebraic extension of $\mathbb Q$, $F$ is a number field and $\mathcal B$ is the rational Bloch group.

## Statements

### Definitions

The proof defines the [dilogarithms](DegreeThree/RamakrishnanStatement.lean#L32), the [rational Bloch group](DegreeThree/RamakrishnanStatement.lean#L112) and the [normalization of the regulator and volume maps](DegreeThree/RamakrishnanStatement.lean#L165) using only Mathlib. [`Challenge.lean`](Challenge.lean#L50) repeats these definitions for the comparator.

### Theorem statements

The [volume detection statement](DegreeThree/RamakrishnanUnconditionalStatement.lean#L26) and the [combined theorem](DegreeThree/RamakrishnanUnconditionalStatement.lean#L46) depend only on Mathlib and the definitions above. The [four statements for comparison](Challenge.lean#L204) have placeholder proofs in `Challenge.lean`. The [comparator](comparator.json) checks them against the proofs in [`Solution.lean`](Solution.lean#L20).

### Main results

The paper's [`ShortStatements.lean`](https://github.com/maresb/degree-three-ramakrishnan/blob/0aa9699cf794b2b5ecb3573c9a27b971af00ac7c/ShortStatements.lean) is now [`DegreeThree/ShortStatements.lean`](DegreeThree/ShortStatements.lean). The four proofs use only `propext`, `Classical.choice` and `Quot.sound`. Each declaration in `Solution.lean` applies the corresponding proof directly.

### Injectivity and transcendence

**Theorem 1.** At any one embedding the regulator is injective on $\mathcal B(K)$, and every complex representative of the regulator of a nonzero class is transcendental. [`short_theorem1`](DegreeThree/ShortStatements.lean#L28) proves [`regulator_injective_transcendental`](Solution.lean#L20).

### Rational relations

**Corollary 2.** A rational combination of representatives is algebraic exactly when the same combination of classes vanishes, and exactly when it is rational. [`short_corollary2`](DegreeThree/ShortStatements.lean#L41) proves [`algebraic_combination_iff`](Solution.lean#L29).

### Volume detection

**Lemma 3.** A class in $\mathcal B(F)$ whose Bloch–Wigner volume vanishes at every embedding is zero. [`short_lemma_borel`](DegreeThree/ShortStatements.lean#L52) proves [`borel_volume_detection`](Solution.lean#L38).

## The regulator

### Five-term identities

[`fiveTermElem_mem_blochCycle`](DegreeThree/RamakrishnanWedge.lean#L192) shows that the five-term relations used in the quotient are cycles.

[`nyWedgeGen_fiveTerm`](DegreeThree/RamakrishnanAnalytic.lean#L2750) proves the five-term identity for the wedge $\nu$ that specifies the regulator, with principal logarithms everywhere on $`\mathbb C\setminus\{0,1\}`$. [`blochWigner_fiveTerm`](DegreeThree/RamakrishnanAnalytic.lean#L2824) deduces the identity for the Bloch–Wigner function. [`nyWedgeGen_orbit3`](DegreeThree/RamakrishnanAnalytic.lean#L1783) proves that $\nu$ does not change under $z\mapsto 1-1/z$.

### Construction of the regulator

[`canonicalRegulatorData`](DegreeThree/RamakrishnanMain.lean#L116) constructs the regulator and volume maps for any field with an embedding in $\mathbb C$. [`regulatorData_unique`](DegreeThree/RamakrishnanMain.lean#L164) shows that the specification determines them.

### Volume identity

**Equation (2).** Given the maps in `RegulatorData`, every representative $q$ of the regulator of $\beta$ at $s$ satisfies $D_s(\beta)=-4\pi^2\operatorname{Im}q$. [`short_equation2`](DegreeThree/ShortStatements.lean#L58) proves [`volume_eq`](Solution.lean#L44).

### Logarithmic correction

[`exists_log_matrix_decomp`](DegreeThree/RamakrishnanWedge.lean#L445) writes the logarithms of a cycle as a vector in the isotropic space plus a rational multiple of $2\pi i$. Any basis of the span of the symbols may be used. [`nyWedge_eq_oneWedgeNegTwo`](DegreeThree/RamakrishnanWedge.lean#L607) shows that [`regulatorVal`](DegreeThree/RamakrishnanWedge.lean#L552) represents the regulator.

## Assembly of the main theorem

### Assembly

[`ramakrishnan_degree3_unconditional`](DegreeThree/RamakrishnanBorel.lean#L81) combines the next three steps.

### Transcendence criterion

[`ramakrishnan_degree3`](DegreeThree/RamakrishnanMain.lean#L274). If some conjugate volume of a class is nonzero, every representative of its regulator is transcendental.

### Finite descent

[`finite_descent`](DegreeThree/RamakrishnanDescent.lean#L113) reduces volume detection over $K$ to number fields.

### Volume detection over number fields

[`numberFieldVolumeDetection`](DegreeThree/RamakrishnanBorel.lean#L37) combines the steps of the next section.

## Volume detection over number fields, step by step

### Homology map

[`gtzLimit`](DegreeThree/BorelGTZCocycle.lean#L4945) maps the third homology of OpenAI's telescope for the general linear groups to the rational Bloch group by a sum of flag cross-ratios. The telescope keeps only the part of the homology additive under block sums.

### Surjectivity

[`gtzMap_one_surjective`](DegreeThree/BorelGL2Surj.lean#L4657) proves that the map is already surjective on the homology of $\mathrm{GL}_2$.

### Rank bound

[`upstreamBorelPackage`](DegreeThree/BorelUpstream.lean#L77) bounds the dimension of the source by the number of complex places for a totally complex field. It also shows that field extensions induce injective maps on the source. OpenAI proves both facts for another model of rational $K$-theory, and `tau_bijective` identifies the two models in this degree.

### Volume span

[`totallyComplexBlochSpan`](DegreeThree/BorelSpan.lean#L799) shows that the volume vectors of a totally complex field span the whole space over $\mathbb C$. It applies OpenAI's [arithmetic interpolation theorem](DegreeThree/BorelUpstream.lean#L110) to the Bloch–Wigner function and the logarithms, which are algebraically independent as functions.

### Vanishing of the lift

[`numberFieldVolumeDetection_of_surjection`](DegreeThree/BorelPinch.lean#L227) compares dimensions over $F(i)$ and descends to $F$.

## Transport and transcendence

### Key identity

[`last_image_on_U_bet`](DegreeThree/RamakrishnanBlocks.lean#L606) expresses the last de Rham coordinate by rational Betti data and the regulator.

### Path conjugacy

[`path_conjugate`](DegreeThree/Q23Paths.lean#L104) compares the path period systems at two conjugate endpoints.

### Transport

[`transport_pre`](DegreeThree/Q23Transport.lean#L53) carries a rational Betti subspace to the conjugate system.

### Rational Betti subspace

[`target_rational_gen`](DegreeThree/RamakrishnanBlocks.lean#L734) applies transport to the subspace attached to a Bloch cycle.

### Rational values

[`not_rational_general`](DegreeThree/RamakrishnanBlocks.lean#L977) shows that the regulator is not rational if a conjugate volume is nonzero. A rational regulator representative would make the transported Betti subspace stable under complex conjugation. [`real_section_gen`](DegreeThree/RamakrishnanBlocks.lean#L841) finds a real vector in it, and [`zero_volume_gen`](DegreeThree/RamakrishnanBlocks.lean#L891) takes imaginary parts.

### Two-dimensional quotient

[`step1_hGeometric_of_blocks`](DegreeThree/RamakrishnanBlocks.lean#L1101) shows that the two-dimensional period matrix of the regulator is a geometric subquotient.

### Algebraic irrational values

[`step1_rat_of_alg`](DegreeThree/RamakrishnanTranscendence.lean#L42) shows that an algebraic value is rational for such a matrix.

## Upstream library

### OpenAI patch

The [four-file patch](https://github.com/maresb/degree-three-ramakrishnan/blob/0aa9699cf794b2b5ecb3573c9a27b971af00ac7c/patches/openai-math-memory.patch) mentioned on page 3 reduced memory use in the [Lean 4.34.1 build](README.md#reproducing-the-paper).

The Lean 4.35.0-rc2 port uses the same [OpenAI revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) with a [new patch](patches/openai-math.patch) to 24 files. [PORTING.md](PORTING.md) explains the changes for compatibility and kernel replay. The [verification script](scripts/check-openai.py) checks the source files against that revision and patch.
