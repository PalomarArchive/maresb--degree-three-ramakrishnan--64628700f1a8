# Guide to the proof

This page lists the main declarations behind each step of the proof. External pages can link to its headings, which stay fixed when the Lean files change. After an edit that moves a declaration, update the line number here.

Throughout, $K$ is an algebraic extension of $\mathbb Q$, $F$ is a number field and $\mathcal B$ is the rational Bloch group.

## Statements

### Definitions

[`Challenge.lean`](Challenge.lean#L50) defines the dilogarithms and the rational Bloch group, and specifies the normalized regulator and the volume maps. It imports only Mathlib.

### Theorem statements

[The four theorems](Challenge.lean#L204) appear together at the end of `Challenge.lean`. The [comparator configuration](comparator.json) selects all four.

### Main results

[`Solution.lean`](Solution.lean#L20) proves the three results below and the [volume identity](#volume-identity), using the declarations in [`DegreeThree/ShortStatements.lean`](DegreeThree/ShortStatements.lean).

### Injectivity and transcendence

[`regulator_injective_transcendental`](Solution.lean#L20). At any one embedding the regulator is injective on $\mathcal B(K)$, and every complex representative of the regulator of a nonzero class is transcendental.

### Rational relations

[`algebraic_combination_iff`](Solution.lean#L29). A rational combination of representatives is algebraic exactly when the same combination of classes vanishes, and exactly when it is rational.

### Volume detection

[`borel_volume_detection`](Solution.lean#L38). A class in $\mathcal B(F)$ whose Bloch–Wigner volume vanishes at every embedding is zero.

## The regulator

### Five-term identities

[`fiveTermElem_mem_blochCycle`](DegreeThree/RamakrishnanWedge.lean#L192) shows that the five-term relations used in the quotient are cycles.

[`nyWedgeGen_fiveTerm`](DegreeThree/RamakrishnanAnalytic.lean#L2750) proves the five-term identity for the wedge $\nu$ that specifies the regulator, with principal logarithms everywhere on $`\mathbb C\setminus\{0,1\}`$. [`blochWigner_fiveTerm`](DegreeThree/RamakrishnanAnalytic.lean#L2824) deduces the identity for the Bloch–Wigner function. [`nyWedgeGen_orbit3`](DegreeThree/RamakrishnanAnalytic.lean#L1783) proves that $\nu$ does not change under $z\mapsto 1-1/z$.

### Construction of the regulator

[`canonicalRegulatorData`](DegreeThree/RamakrishnanMain.lean#L116) constructs the regulator and volume maps for any field with an embedding in $\mathbb C$. [`regulatorData_unique`](DegreeThree/RamakrishnanMain.lean#L164) shows that the specification determines them.

### Volume identity

[`volume_eq`](Solution.lean#L44). Given the maps in `RegulatorData`, every representative $q$ of the regulator of $\beta$ at $s$ satisfies $D_s(\beta)=-4\pi^2\operatorname{Im}q$.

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

[PORTING.md](PORTING.md) explains the changes to the OpenAI library for Lean 4.35.0-rc2 and kernel replay. The [patch](patches/openai-math.patch) and [verification script](scripts/check-openai.py) relate the vendored sources to the pinned upstream commit.
