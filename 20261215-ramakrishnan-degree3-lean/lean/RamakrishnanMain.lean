import RamakrishnanStatement
import RamakrishnanWedge
import RamakrishnanAnalytic
import RamakrishnanBlocks
import RamakrishnanTranscendence

/-!
# Degree-three regulators over algebraic extensions of the rationals

This file assembles the four parallel formalization streams:
1. `RamakrishnanWedge`: wedge-to-matrix decomposition, Neumann–Yang canonical wedge `1 ∧ (-2q)`,
   and real `(0, 1)` zero-shift specialization.
2. `RamakrishnanAnalytic`: 3-cycle slit-avoidance pigeonhole, Euler reflection, and universal
   5-term identities for `blochWigner` and `nyWedgeGen`.
3. `RamakrishnanBlocks`: arbitrary-`m` tangential path period matrices, Galois transport
   (`not_rational_general`), and the `HGeometric` step-1 subquotient (`step1_hGeometric_of_blocks`).
4. `RamakrishnanTranscendence`: period-torsor transcendence upgrade (`step1_transcendental`),
   embedding extension (`extend_embeddings_to_galC`), and `Q23` specialization (`q23_of_realRogers`).

All headline theorems in `RamakrishnanStatement` are proved below using only the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

open scoped TensorProduct
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate

namespace Ramakrishnan

/-! ## Section 1: Helpers on `Transcendental ℚ` and `orbit3` -/

lemma transcendental_add_rat {q : ℂ} (hq : Transcendental ℚ q) (r : ℚ) :
    Transcendental ℚ (q + (r : ℂ)) := by
  intro halg
  apply hq
  have hsub : IsAlgebraic ℚ ((q + (r : ℂ)) - (r : ℂ)) :=
    halg.sub (isAlgebraic_algebraMap r)
  simpa using hsub

lemma transcendental_neg_iff {q : ℂ} :
    Transcendental ℚ (-q) ↔ Transcendental ℚ q := by
  constructor
  · intro h halg; exact h halg.neg
  · intro h halg; exact h (by simpa using halg.neg)

lemma map_orbit3 {K : Type*} [Field K] (s : K →+* ℂ) (z : Punc K) (c : Fin 3) :
    s (orbit3 z c).1 = orbit3C (s z.1) c := by
  fin_cases c <;> simp [orbit3, orbit3C]

lemma finsupp_to_fin {K : Type*} [Field K] (β : PreBloch K) :
    ∃ (m : ℕ) (z : Fin m → Punc K) (n : Fin m → ℚ),
      wedgeMap K β = ∑ i : Fin m, n i • wedgeTerm (z i) ∧
      (∀ s : K →+* ℂ, nyWedgePre s β = ∑ i : Fin m, n i • nyWedgeGen (s (z i).1)) ∧
      (∀ σ : K →+* ℂ, bwPre σ β = ∑ i : Fin m, (n i : ℝ) * blochWigner (σ (z i).1)) := by
  let S := β.support
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, fun i => (e i).1, fun i => β (e i).1, ?_, ?_, ?_⟩
  · rw [wedgeMap, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← Finset.sum_coe_sort S (fun x : Punc K => β x • wedgeTerm x)]
    exact (Equiv.sum_comp e (fun x : S => β x.1 • wedgeTerm x.1)).symm
  · intro s
    rw [nyWedgePre, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← Finset.sum_coe_sort S (fun x : Punc K => β x • nyWedgeGen (s x.1))]
    exact (Equiv.sum_comp e (fun x : S => β x.1 • nyWedgeGen (s x.1.1))).symm
  · intro σ
    rw [bwPre, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← Finset.sum_coe_sort S (fun x : Punc K => β x • blochWigner (σ x.1))]
    rw [← Equiv.sum_comp e (fun x : S => β x.1 • blochWigner (σ x.1.1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def]

/-! ## Section 2: Well-definedness and uniqueness of `RegulatorData K s` -/

lemma nyWedgePre_fiveTerm {K : Type*} [Field K] (s : K →+* ℂ)
    (x y : Punc K) (hxy : x.1 ≠ y.1) :
    nyWedgePre s (fiveTermElem x y hxy) = 0 := by
  have hx0 : s x.1 ≠ 0 := map_ne_zero_iff s s.injective |>.mpr x.2.1
  have hx1 : s x.1 ≠ 1 := fun h => x.2.2 (s.injective (h.trans (map_one s).symm))
  have hy0 : s y.1 ≠ 0 := map_ne_zero_iff s s.injective |>.mpr y.2.1
  have hy1 : s y.1 ≠ 1 := fun h => y.2.2 (s.injective (h.trans (map_one s).symm))
  have hsxy : s x.1 ≠ s y.1 := fun h => hxy (s.injective h)
  simp only [fiveTermElem, map_add, map_sub, nyWedgePre, Finsupp.linearCombination_single,
    one_smul, puncDiv, puncInvSubDiv, puncOneSubDiv, map_div₀, map_sub, map_one, map_inv₀]
  exact nyWedgeGen_fiveTerm hx0 hx1 hy0 hy1 hsxy

lemma bwPre_fiveTerm {K : Type*} [Field K] (σ : K →+* ℂ)
    (x y : Punc K) (hxy : x.1 ≠ y.1) :
    bwPre σ (fiveTermElem x y hxy) = 0 := by
  have hx0 : σ x.1 ≠ 0 := map_ne_zero_iff σ σ.injective |>.mpr x.2.1
  have hx1 : σ x.1 ≠ 1 := fun h => x.2.2 (σ.injective (h.trans (map_one σ).symm))
  have hy0 : σ y.1 ≠ 0 := map_ne_zero_iff σ σ.injective |>.mpr y.2.1
  have hy1 : σ y.1 ≠ 1 := fun h => y.2.2 (σ.injective (h.trans (map_one σ).symm))
  have hsxy : σ x.1 ≠ σ y.1 := fun h => hxy (σ.injective h)
  simp only [fiveTermElem, map_add, map_sub, bwPre, Finsupp.linearCombination_single,
    one_smul, puncDiv, puncInvSubDiv, puncOneSubDiv, map_div₀, map_sub, map_one, map_inv₀]
  exact blochWigner_fiveTerm hx0 hx1 hy0 hy1 hsxy

lemma nyWedgePre_mem_range_oneWedgeNegTwo {K : Type*} [Field K] (s : K →+* ℂ)
    (β : BlochCycle K) : nyWedgePre s β.1 ∈ LinearMap.range oneWedgeNegTwo := by
  obtain ⟨m, z, n, hw, hny, _⟩ := finsupp_to_fin β.1
  have hw0 : ∑ i : Fin m, n i • wedgeTerm (z i) = 0 := by
    rw [← hw]; exact β.2
  obtain ⟨dec⟩ := exists_log_matrix_decomp s z n hw0
  refine ⟨Submodule.Quotient.mk (regulatorVal dec), ?_⟩
  rw [hny s, nyWedge_eq_oneWedgeNegTwo dec]

/-- Canonical `RegulatorData K s` for any field `K` and embedding `s : K →+* ℂ`. -/
def canonicalRegulatorData (K : Type) [Field K] (s : K →+* ℂ) : RegulatorData K s :=
  let e : CQ ≃ₗ[ℚ] LinearMap.range oneWedgeNegTwo :=
    LinearEquiv.ofInjective oneWedgeNegTwo oneWedgeNegTwo_injective
  let nyCycle : BlochCycle K →ₗ[ℚ] LinearMap.range oneWedgeNegTwo :=
    LinearMap.codRestrict (LinearMap.range oneWedgeNegTwo)
      ((nyWedgePre s).comp (BlochCycle K).subtype)
      (nyWedgePre_mem_range_oneWedgeNegTwo s)
  let regCycle : BlochCycle K →ₗ[ℚ] CQ := e.symm.toLinearMap.comp nyCycle
  have hreg_spec : ∀ β : BlochCycle K, oneWedgeNegTwo (regCycle β) = nyWedgePre s β.1 := by
    intro β
    change (e (e.symm (nyCycle β))).1 = nyWedgePre s β.1
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hreg_ker : fiveTermSub K ≤ LinearMap.ker regCycle := by
    intro β hβ
    rw [LinearMap.mem_ker]
    apply oneWedgeNegTwo_injective
    rw [map_zero, hreg_spec]
    have hmem : β.1 ∈ Submodule.span ℚ
        {γ : PreBloch K | ∃ (x y : Punc K) (hxy : x.1 ≠ y.1), γ = fiveTermElem x y hxy} := hβ
    have hle : Submodule.span ℚ
        {γ : PreBloch K | ∃ (x y : Punc K) (hxy : x.1 ≠ y.1), γ = fiveTermElem x y hxy} ≤
        LinearMap.ker (nyWedgePre s) := by
      rw [Submodule.span_le]
      rintro γ ⟨x, y, hxy, rfl⟩
      exact nyWedgePre_fiveTerm s x y hxy
    exact hle hmem
  let reg : BlochGroup K →ₗ[ℚ] CQ := Submodule.liftQ (fiveTermSub K) regCycle hreg_ker
  let bwMap : (K →+* ℂ) → (BlochGroup K →ₗ[ℚ] ℝ) := fun σ =>
    Submodule.liftQ (fiveTermSub K) ((bwPre σ).comp (BlochCycle K).subtype) <| by
      intro β hβ
      rw [LinearMap.mem_ker]
      have hmem : β.1 ∈ Submodule.span ℚ
          {γ : PreBloch K | ∃ (x y : Punc K) (hxy : x.1 ≠ y.1), γ = fiveTermElem x y hxy} := hβ
      have hle : Submodule.span ℚ
          {γ : PreBloch K | ∃ (x y : Punc K) (hxy : x.1 ≠ y.1), γ = fiveTermElem x y hxy} ≤
          LinearMap.ker (bwPre σ) := by
        rw [Submodule.span_le]
        rintro γ ⟨x, y, hxy, rfl⟩
        exact bwPre_fiveTerm σ x y hxy
      exact hle hmem
  { reg := reg
    bwMap := bwMap
    reg_spec := fun β => by
      change oneWedgeNegTwo (regCycle β) = nyWedgePre s β.1
      exact hreg_spec β
    bwMap_spec := fun σ β => rfl }

lemma regulatorData_unique {K : Type} [Field K] {s : K →+* ℂ}
    (d d' : RegulatorData K s) : d'.reg = d.reg ∧ d'.bwMap = d.bwMap := by
  constructor
  · ext βc
    apply oneWedgeNegTwo_injective
    exact (d'.reg_spec βc).trans (d.reg_spec βc).symm
  · funext σ
    ext βc
    exact (d'.bwMap_spec σ βc).trans (d.bwMap_spec σ βc).symm

/-! ## Section 3: Core Transcendence Theorem on `BlochCycle K` and `BlochGroup K` -/

lemma qVal_eq_regulatorVal {K : Type*} [Field K] {m : ℕ} {s : K →+* ℂ}
    {z : Fin m → Punc K} {n : Fin m → ℚ} (dec : LogMatrixDecomp s z n) :
    qVal (fun i => s (z i).1) n dec.rSh dec.bSh = regulatorVal dec := by
  rfl

lemma cycle_transcendental_of_nonzero_volume
    {K : Type} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (s : K →+* ℂ) (d : RegulatorData K s)
    (βc : BlochCycle K) (σ : K →+* ℂ) (hne : d.bwMap σ (Submodule.Quotient.mk βc) ≠ 0) :
    d.reg (Submodule.Quotient.mk βc) ≠ 0 ∧
    ∀ q : ℂ, Submodule.Quotient.mk q = d.reg (Submodule.Quotient.mk βc) → Transcendental ℚ q := by
  obtain ⟨m, z, n, hw, hny, hbw⟩ := finsupp_to_fin βc.1
  have hw0 : ∑ i : Fin m, n i • wedgeTerm (z i) = 0 := by rw [← hw]; exact βc.2
  have hbw_ne : ∑ i : Fin m, (n i : ℝ) * blochWigner (σ (z i).1) ≠ 0 := by
    rw [← hbw σ, ← d.bwMap_spec σ βc]; exact hne
  -- Extend s, σ on {z i} to an automorphism α ∈ GalC
  obtain ⟨α, hα⟩ := extend_embeddings_to_galC s σ (fun i => (z i).1)
  -- For each i, choose c i ∈ Fin 3 so orbit3 (z i) (c i) is Good at both s and σ
  have hgood_ex : ∀ i : Fin m, ∃ c : Fin 3,
      Q23.Good (orbit3C (s (z i).1) c) ∧ Q23.Good (orbit3C (σ (z i).1) c) := by
    intro i
    exact exists_both_good
      ((map_ne_zero_iff s s.injective).mpr (z i).2.1)
      (fun h => (z i).2.2 (s.injective (h.trans (map_one s).symm)))
      ((map_ne_zero_iff σ σ.injective).mpr (z i).2.1)
      (fun h => (z i).2.2 (σ.injective (h.trans (map_one σ).symm)))
  choose c hc_s hc_σ using hgood_ex
  let z' : Fin m → Punc K := fun i => orbit3 (z i) (c i)
  have hα' : ∀ i : Fin m, α (s (z' i).1) = σ (z' i).1 := by
    intro i
    rw [map_orbit3 s, map_orbit3 σ]
    generalize c i = ci
    fin_cases ci <;> simp [orbit3C, hα i]
  have hz_good : ∀ i : Fin m, Q23.Good (s (z' i).1) := fun i => by
    rw [map_orbit3]; exact hc_s i
  have ht_good : ∀ i : Fin m, Q23.Good (α (s (z' i).1)) := fun i => by
    rw [hα' i, map_orbit3]; exact hc_σ i
  have ha_qbar : ∀ i : Fin m, s (z' i).1 ∈ qbar := fun i =>
    mem_qbar_of_isAlgebraic s (z' i).1
  -- Wedge, regulator, and volume are all preserved by orbit3
  have hw' : ∑ i : Fin m, n i • wedgeTerm (z' i) = 0 := by
    have heq : (∑ i : Fin m, n i • wedgeTerm (z' i)) = ∑ i : Fin m, n i • wedgeTerm (z i) :=
      Finset.sum_congr rfl fun i _ => by rw [wedgeTerm_orbit3]
    rw [heq, hw0]
  obtain ⟨dec⟩ := exists_log_matrix_decomp s z' n hw'
  have hreg_eq : Submodule.Quotient.mk (regulatorVal dec) = d.reg (Submodule.Quotient.mk βc) := by
    apply oneWedgeNegTwo_injective
    rw [d.reg_spec βc, hny s, ← nyWedge_eq_oneWedgeNegTwo dec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_orbit3 s, nyWedgeGen_orbit3
      ((map_ne_zero_iff s s.injective).mpr (z i).2.1)
      (fun h => (z i).2.2 (s.injective (h.trans (map_one s).symm)))]
  have hvol_ne : ∑ i : Fin m, (n i : ℝ) * Q23.bw (α (s (z' i).1)) ≠ 0 := by
    have heq : (∑ i : Fin m, (n i : ℝ) * Q23.bw (α (s (z' i).1))) =
        ∑ i : Fin m, (n i : ℝ) * blochWigner (σ (z i).1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← blochWigner_eq_bw, hα' i, map_orbit3 σ, blochWigner_orbit3
        ((map_ne_zero_iff σ σ.injective).mpr (z i).2.1)
        (fun h => (z i).2.2 (σ.injective (h.trans (map_one σ).symm)))]
    rw [heq]; exact hbw_ne
  have hn_ne : ∃ i₀ : Fin m, n i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hvol_ne
    simp [hall]
  -- Apply multi-block period transport (`not_rational_general`)
  have hnr : ∀ q₀ : ℚ, regulatorVal dec ≠ (q₀ : ℂ) := by
    rw [← qVal_eq_regulatorVal dec]
    exact not_rational_general hz_good ha_qbar α ht_good n dec.A dec.B dec.symm
      dec.P_K dec.R_W dec.proj_idem dec.proj_ker dec.proj_compl dec.L dec.rSh dec.bSh
      dec.log_z dec.log_one_sub hvol_ne
  -- Apply HGeometric of step-1 subquotient + period-torsor transcendence upgrade
  have hgeo : MumfordTate.HGeometric
      (TMatrix.step 1 (tatePeriod ^ 2 * regulatorVal dec)).toSys := by
    rw [← qVal_eq_regulatorVal dec]
    exact step1_hGeometric_of_blocks hz_good ha_qbar n dec.A dec.B dec.symm
      dec.P_K dec.R_W dec.proj_ker dec.proj_compl dec.L dec.rSh dec.bSh
      dec.log_z dec.log_one_sub hn_ne
  have htr : Transcendental ℚ (regulatorVal dec) := step1_transcendental hgeo hnr
  constructor
  · intro hzero
    rw [← hreg_eq] at hzero
    have hmem : regulatorVal dec ∈ LinearMap.range (Algebra.linearMap ℚ ℂ) :=
      (Submodule.Quotient.mk_eq_zero _).mp hzero
    obtain ⟨q₀, hq₀⟩ := hmem
    exact hnr q₀ hq₀.symm
  · intro q hq
    rw [← hreg_eq, Submodule.Quotient.eq] at hq
    obtain ⟨r, hr⟩ := hq
    have hqr : q = regulatorVal dec + (r : ℂ) := by
      have hr' : (r : ℂ) = q - regulatorVal dec := hr
      linear_combination -hr'
    rw [hqr]
    exact transcendental_add_rat htr r

/-! ## Section 4: Headline Theorems -/

/-- **Transcendence from a nonzero conjugate volume. Full injectivity uses volume detection.** -/
theorem ramakrishnan_degree3 : RamakrishnanDegree3Statement := by
  intro K _ _ _ s
  let d := canonicalRegulatorData K s
  refine ⟨d, fun d' => regulatorData_unique d d', ?_, ?_, ?_, ?_⟩
  · -- (1) Nonzero conjugate volume → reg β ≠ 0 and every representative is transcendental over ℚ
    intro β ⟨σ, hne⟩
    induction β using Submodule.Quotient.induction_on with
    | H βc => exact cycle_transcendental_of_nonzero_volume s d βc σ hne
  · -- (2) Kernel inclusion: ker(reg) ≤ ⋂ σ, ker(bwMap σ)
    intro β hreg σ
    by_contra hne
    induction β using Submodule.Quotient.induction_on with
    | H βc =>
      exact (cycle_transcendental_of_nonzero_volume s d βc σ hne).1 hreg
  · -- (3) Volume-separated linear independence & transcendence of all nontrivial ℚ-combinations
    intro r β hli
    have hvol_comb : ∀ (c : Fin r → ℚ), c ≠ 0 →
        ∃ σ : K →+* ℂ, d.bwMap σ (∑ j, c j • β j) ≠ 0 := by
      intro c hc
      have hne_fn : (∑ j : Fin r, c j • (fun σ : K →+* ℂ => d.bwMap σ (β j))) ≠ 0 := by
        intro hzero
        exact hc (funext (Fintype.linearIndependent_iff.mp hli c hzero))
      by_contra hall
      push Not at hall
      apply hne_fn
      funext σ
      have hσ := hall σ
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [map_sum] at hσ
      simpa only [map_smul, Pi.zero_apply] using hσ
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro c hc j
      by_contra hcj
      have hc_ne : c ≠ 0 := fun h => hcj (congrFun h j)
      obtain ⟨σ, hσ⟩ := hvol_comb c hc_ne
      have hreg_zero : d.reg (∑ i : Fin r, c i • β i) = 0 := by
        rw [map_sum]
        simpa only [map_smul, Function.comp_apply] using hc
      induction hsum : (∑ i : Fin r, c i • β i) using Submodule.Quotient.induction_on with
      | H βc =>
        rw [hsum] at hσ hreg_zero
        exact (cycle_transcendental_of_nonzero_volume s d βc σ hσ).1 hreg_zero
    · intro q hq c hc
      obtain ⟨σ, hσ⟩ := hvol_comb c hc
      have hmk : Submodule.Quotient.mk (∑ j : Fin r, (c j : ℂ) * q j) =
          d.reg (∑ j : Fin r, c j • β j) := by
        rw [map_sum]
        have h1 : (∑ j : Fin r, (c j : ℂ) * q j) = ∑ j : Fin r, c j • q j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Rat.smul_def]
        rw [h1]
        change (LinearMap.range (Algebra.linearMap ℚ ℂ)).mkQ (∑ j : Fin r, c j • q j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul]
        exact congrArg (c j • ·) (hq j)
      induction hsum : (∑ j : Fin r, c j • β j) using Submodule.Quotient.induction_on with
      | H βc =>
        rw [hsum] at hσ hmk
        exact (cycle_transcendental_of_nonzero_volume s d βc σ hσ).2 _ hmk
  · -- (4) Exact Borel injectivity bridge
    intro hborel
    have hinj : Function.Injective d.reg := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro β hβ
      apply hborel β
      intro σ
      by_contra hne
      induction β using Submodule.Quotient.induction_on with
      | H βc =>
        exact (cycle_transcendental_of_nonzero_volume s d βc σ hne).1 hβ
    refine ⟨hinj, fun β hβ q hq => ?_⟩
    have hex : ∃ σ : K →+* ℂ, d.bwMap σ β ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hβ (hborel β hall)
    obtain ⟨σ, hσ⟩ := hex
    induction β using Submodule.Quotient.induction_on with
    | H βc => exact (cycle_transcendental_of_nonzero_volume s d βc σ hσ).2 q hq

/-- **Concrete Real-Rogers Transcendence & Irrationality Theorem on `(0, 1)`.** -/
theorem real_rogers_transcendence : RealRogersTranscendenceStatement := by
  intro K _ _ _ s m z n c₀ hz hw ⟨σ, hne⟩
  dsimp only
  let sC : K →+* ℂ := Complex.ofRealHom.comp s
  obtain ⟨d, huniq, htr_all, _, _, _⟩ := ramakrishnan_degree3 K sC
  let βpre : PreBloch K := ∑ i : Fin m, n i • Finsupp.single (z i) 1
  have hβ_mem : βpre ∈ BlochCycle K := by
    rw [BlochCycle, LinearMap.mem_ker, map_sum]
    simpa only [map_smul, wedgeMap, Finsupp.linearCombination_single, one_smul] using hw
  let βc : BlochCycle K := ⟨βpre, hβ_mem⟩
  let β : BlochGroup K := Submodule.Quotient.mk βc
  have hbw_eq : d.bwMap σ β = ∑ i : Fin m, (n i : ℝ) * blochWigner (σ (z i).1) := by
    rw [d.bwMap_spec σ βc]
    simp only [βc, βpre, map_sum, map_smul, bwPre, Finsupp.linearCombination_single, one_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def]
  have hbw_ne : d.bwMap σ β ≠ 0 := by rw [hbw_eq]; exact hne
  obtain ⟨dec, hr0, hb0⟩ := exists_real_log_matrix_decomp s z n hz hw
  have hreg_eq : Submodule.Quotient.mk (regulatorVal dec) = d.reg β := by
    apply oneWedgeNegTwo_injective
    rw [d.reg_spec βc]
    have hny : nyWedgePre sC βpre = ∑ i : Fin m, n i • nyWedgeGen (sC (z i).1) := by
      simp only [βpre, map_sum, map_smul, nyWedgePre, Finsupp.linearCombination_single, one_smul]
    rw [hny, nyWedge_eq_oneWedgeNegTwo dec]
  have htr_reg : Transcendental ℚ (regulatorVal dec) :=
    (htr_all β ⟨σ, hbw_ne⟩).2 (regulatorVal dec) hreg_eq
  have hval_eq :
      (((c₀ : ℝ) + (∑ i : Fin m, (n i : ℝ) * realRogers (s (z i).1)) / (4 * Real.pi ^ 2) : ℝ) : ℂ) =
        -regulatorVal dec + (c₀ : ℂ) := by
    rw [regulatorVal_real_eq hz dec hr0 hb0]
    push_cast
    ring
  have htrC : Transcendental ℚ
      (((c₀ : ℝ) + (∑ i : Fin m, (n i : ℝ) * realRogers (s (z i).1)) / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
    rw [hval_eq]
    exact transcendental_add_rat (transcendental_neg_iff.mpr htr_reg) c₀
  have htrR : Transcendental ℚ
      ((c₀ : ℝ) + (∑ i : Fin m, (n i : ℝ) * realRogers (s (z i).1)) / (4 * Real.pi ^ 2)) :=
    (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp htrC
  exact ⟨htrR, htrR.irrational⟩

/-- **Unconditional Transcendence of the Half-Surgery Rogers Value (`Q23TranscendenceStatement`).** -/
theorem q23_transcendence : Q23TranscendenceStatement :=
  (q23_of_realRogers real_rogers_transcendence).1

/-- **Exact `Q23Statement` Recovered from General Degree-Three Ramakrishnan.** -/
theorem q23_statement_exact : Q23StatementExact :=
  (q23_of_realRogers real_rogers_transcendence).2

#print axioms ramakrishnan_degree3
#print axioms real_rogers_transcendence
#print axioms q23_transcendence
#print axioms q23_statement_exact

end Ramakrishnan
