# Guide to the proof

This page lists the declarations behind each step of the proof. External pages can link to its headings, which stay fixed when the Lean files change. After an edit that moves a declaration, update the line number here.

Throughout, $K$ is an algebraic extension of $\mathbb Q$, $F$ is a number field and $\mathcal B$ is the rational Bloch group.

## Statements

### Definitions

[`RamakrishnanStatement.lean`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanStatement.lean#L29) defines the dilogarithms, the rational Bloch group and the normalized regulator. It imports only Mathlib.

### Theorem statements

[`RamakrishnanUnconditionalStatement.lean`](RamakrishnanUnconditionalStatement.lean#L22) states volume detection and the main theorem. It imports only Mathlib and the definitions.

### Main results

[`ShortStatements.lean`](ShortStatements.lean) proves the three results below and prints their axioms.

### Injectivity and transcendence

[`short_theorem1`](ShortStatements.lean#L22). At any one embedding the regulator is injective on $\mathcal B(K)$, and every representative of a nonzero class is transcendental.

### Rational relations

[`short_corollary2`](ShortStatements.lean#L35). A rational combination of representatives is algebraic exactly when the same combination of classes vanishes, and exactly when it is rational.

### Volume detection

[`short_lemma_borel`](ShortStatements.lean#L46). A class in $\mathcal B(F)$ whose Bloch–Wigner volume vanishes at every embedding is zero.

## Assembly of the main theorem

### Assembly

[`ramakrishnan_degree3_unconditional`](RamakrishnanBorel.lean#L77) combines the next three steps.

### Transcendence criterion

[`ramakrishnan_degree3`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanMain.lean#L270). If some conjugate volume of a class is nonzero, every representative of its regulator is transcendental.

### Finite descent

[`finite_descent`](RamakrishnanDescent.lean#L108) reduces volume detection over $K$ to number fields.

### Volume detection over number fields

[`numberFieldVolumeDetection`](RamakrishnanBorel.lean#L33) combines the steps of the next section.

## Volume detection over number fields, step by step

### Homology map

[`gtzLimit`](BorelGTZCocycle.lean#L4943) maps the third homology of OpenAI's telescope for the general linear groups to the rational Bloch group by a sum of flag cross-ratios. The telescope keeps only the part of the homology additive under block sums.

### Surjectivity

[`gtzMap_one_surjective`](BorelGL2Surj.lean#L4677) proves that the map is already surjective on the homology of $\mathrm{GL}_2$.

### Rank bound

[`upstreamBorelPackage`](BorelUpstream.lean#L73) bounds the dimension of the source by the number of complex places for a totally complex field. It also shows that field extensions induce injective maps on the source.

### Volume span

[`totallyComplexBlochSpan`](BorelSpan.lean#L795) shows that the volume vectors of a totally complex field span the whole space over $\mathbb C$.

### Vanishing of the lift

[`numberFieldVolumeDetection_of_surjection`](BorelPinch.lean#L223) compares dimensions over $F(i)$ and descends to $F$.

## Transport and transcendence

### Path conjugacy

[`path_conjugate`](20261215-q23-lean/Q23Paths.lean#L100) compares the path period systems at two conjugate endpoints.

### Transport

[`transport_pre`](20261215-q23-lean/Q23Transport.lean#L49) carries a rational Betti subspace to the conjugate system.

### Rational Betti subspace

[`target_rational_gen`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanBlocks.lean#L730) applies transport to the subspace attached to a Bloch cycle.

### Algebraic irrational values

[`step1_rat_of_alg`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanTranscendence.lean#L38) shows that an algebraic value of the regulator is rational.

## Upstream library

### OpenAI patch

[`openai-math-memory.patch`](patches/openai-math-memory.patch) changes four files of [openai/math](https://github.com/openai/math) to reduce memory use. Lean checks the changed files like all others.
