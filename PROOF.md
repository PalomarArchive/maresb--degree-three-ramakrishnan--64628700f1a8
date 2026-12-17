# Guide to the proof

This page lists the main declarations behind each step of the proof. External pages can link to its headings, which stay fixed when the Lean files change. After an edit that moves a declaration, update the line number here.

Throughout, $K$ is an algebraic extension of $\mathbb Q$, $F$ is a number field and $\mathcal B$ is the rational Bloch group.

## Statements

### Definitions

[`RamakrishnanStatement.lean`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanStatement.lean#L29) defines the dilogarithms and the rational Bloch group, and specifies the normalized regulator and the volume maps. It imports only Mathlib.

### Theorem statements

[`RamakrishnanUnconditionalStatement.lean`](RamakrishnanUnconditionalStatement.lean#L22) states volume detection and the main theorem. It imports only Mathlib and the definitions.

### Main results

[`ShortStatements.lean`](ShortStatements.lean) proves the three results below and the [volume identity](#volume-identity), and prints their axioms.

### Injectivity and transcendence

[`short_theorem1`](ShortStatements.lean#L24). At any one embedding the regulator is injective on $\mathcal B(K)$, and every representative of a nonzero class is transcendental.

### Rational relations

[`short_corollary2`](ShortStatements.lean#L37). A rational combination of representatives is algebraic exactly when the same combination of classes vanishes, and exactly when it is rational.

### Volume detection

[`short_lemma_borel`](ShortStatements.lean#L48). A class in $\mathcal B(F)$ whose Bloch–Wigner volume vanishes at every embedding is zero.

## The regulator

### Five-term identities

[`nyWedgeGen_fiveTerm`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanAnalytic.lean#L2745) proves the five-term identity for the wedge $\nu$ that specifies the regulator, with principal logarithms everywhere on $`\mathbb C\setminus\{0,1\}`$. [`blochWigner_fiveTerm`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanAnalytic.lean#L2819) deduces the identity for the Bloch–Wigner function. [`nyWedgeGen_orbit3`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanAnalytic.lean#L1778) proves that $\nu$ does not change under $z\mapsto 1-1/z$.

### Construction of the regulator

[`canonicalRegulatorData`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanMain.lean#L112) constructs the regulator and the volume maps. [`regulatorData_unique`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanMain.lean#L160) shows that the specification determines them.

### Volume identity

[`short_equation2`](ShortStatements.lean#L54). Every representative $q$ of the regulator of $\beta$ at $s$ satisfies $(2\pi i)^2\operatorname{Im}q=D_s(\beta)$.

### Logarithmic correction

[`exists_log_matrix_decomp`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanWedge.lean#L441) writes the logarithms of a cycle as a vector in the isotropic space plus a rational multiple of $2\pi i$. Any basis of the span of the symbols may be used. [`nyWedge_eq_oneWedgeNegTwo`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanWedge.lean#L601) shows that [`regulatorVal`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanWedge.lean#L546) represents the regulator.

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

[`upstreamBorelPackage`](BorelUpstream.lean#L73) bounds the dimension of the source by the number of complex places for a totally complex field. It also shows that field extensions induce injective maps on the source. OpenAI proves both facts for another model of rational $K$-theory, and `tau_bijective` identifies the two models in this degree.

### Volume span

[`totallyComplexBlochSpan`](BorelSpan.lean#L795) shows that the volume vectors of a totally complex field span the whole space over $\mathbb C$. It applies OpenAI's [arithmetic interpolation theorem](BorelUpstream.lean#L106) to the Bloch–Wigner function and the logarithms, which are algebraically independent as functions.

### Vanishing of the lift

[`numberFieldVolumeDetection_of_surjection`](BorelPinch.lean#L223) compares dimensions over $F(i)$ and descends to $F$.

## Transport and transcendence

### Key identity

[`last_image_on_U_bet`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanBlocks.lean#L602) expresses the last de Rham coordinate by rational Betti data and the regulator.

### Path conjugacy

[`path_conjugate`](20261215-q23-lean/Q23Paths.lean#L100) compares the path period systems at two conjugate endpoints.

### Transport

[`transport_pre`](20261215-q23-lean/Q23Transport.lean#L49) carries a rational Betti subspace to the conjugate system.

### Rational Betti subspace

[`target_rational_gen`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanBlocks.lean#L730) applies transport to the subspace attached to a Bloch cycle.

### Rational values

[`not_rational_general`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanBlocks.lean#L973) shows that the regulator is not rational if a conjugate volume is nonzero. Otherwise the rational subspace at the conjugate embedding is stable under complex conjugation. [`real_section_gen`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanBlocks.lean#L837) finds a real vector in it, and [`zero_volume_gen`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanBlocks.lean#L887) takes imaginary parts.

### Two-dimensional quotient

[`step1_hGeometric_of_blocks`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanBlocks.lean#L1097) shows that the two-dimensional period matrix of the regulator is a geometric subquotient.

### Algebraic irrational values

[`step1_rat_of_alg`](20261215-ramakrishnan-degree3-lean/lean/RamakrishnanTranscendence.lean#L38) shows that an algebraic value is rational for such a matrix.

## Upstream library

### OpenAI patch

[`openai-math-memory.patch`](patches/openai-math-memory.patch) changes four files of [openai/math](https://github.com/openai/math) to reduce memory use. Lean checks the changed files like all others.
