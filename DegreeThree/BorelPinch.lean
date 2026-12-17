module

public import DegreeThree.BorelInterface
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Dimension Count and Totally Complex Quadratic Extension

This file proves:
1. `dimension_pinch`: if `D : B →ₗ[ℚ] (S → ℝ)` has `finrank ℚ B ≤ card S` and its
   complexification spans `S → ℂ` over `ℂ`, then `D` is injective and `finrank ℚ B = card S`.
2. `exists_totallyComplex_extension`: every number field embeds into a totally complex
   number field (by adjoining a square root of `-1` if none exists).
3. `numberField_of_finiteDimensional`: bridges `[Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]`
   to `NumberField F`.
4. `numberFieldVolumeDetection_of_surjection` and `numberFieldVolumeDetection_of_injection`:
   two theorems that deduce `Ramakrishnan.NumberFieldVolumeDetection`.
-/

@[expose] public section

noncomputable section

namespace Ramakrishnan.BorelSurge

open NumberField Polynomial

/-! ## 1. Dimension pinch -/

/-- If a `ℚ`-linear map `D : B →ₗ[ℚ] (S → ℝ)` from a finite-dimensional `ℚ`-vector space `B`
with `finrank ℚ B ≤ card S` has complexification spanning `S → ℂ` over `ℂ`, then `D` is
injective and `finrank ℚ B = card S`. -/
theorem dimension_pinch {B : Type*} [AddCommGroup B] [Module ℚ B]
    {S : Type*} [Fintype S]
    (D : B →ₗ[ℚ] (S → ℝ))
    (hfin : Module.Finite ℚ B)
    (hle : Module.finrank ℚ B ≤ Fintype.card S)
    (hspan : Submodule.span ℂ (Set.range (LinearMap.pi fun s =>
      (Complex.ofRealLI.restrictScalars ℚ).comp (LinearMap.proj s ∘ₗ D))) = ⊤) :
    Function.Injective D ∧ Module.finrank ℚ B = Fintype.card S := by
  let DC : B →ₗ[ℚ] (S → ℂ) := LinearMap.pi fun s =>
    (Complex.ofRealLI.restrictScalars ℚ).comp (LinearMap.proj s ∘ₗ D)
  have hspan' : Submodule.span ℂ (Set.range DC) = ⊤ := hspan
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℂ (Set.range DC)
  have hs_top : Submodule.span ℂ s = ⊤ := hs_span.trans hspan'
  let bC : Module.Basis s ℂ (S → ℂ) :=
    Module.Basis.mk hs_li (by simpa [Subtype.range_coe_subtype] using hs_top.ge)
  have : Finite s := Module.Finite.finite_basis bC
  let : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = Fintype.card S := by
    have h1 : Module.finrank ℂ (S → ℂ) = Fintype.card s := by
      rw [Module.finrank_eq_nat_card_basis bC, Nat.card_eq_fintype_card]
    have h2 : Module.finrank ℂ (S → ℂ) = Fintype.card S := Module.finrank_pi ℂ
    omega
  have hg_ex : ∀ x : s, ∃ b : B, DC b = x.1 := fun x => hs_sub x.2
  let g : s → B := fun x => (hg_ex x).choose
  have hg_spec : ∀ x : s, DC (g x) = x.1 := fun x => (hg_ex x).choose_spec
  have hDCg_liC : LinearIndependent ℂ (DC ∘ g) := by
    convert hs_li using 1
    funext x
    exact hg_spec x
  have hDCg_liQ : LinearIndependent ℚ (DC ∘ g) := by
    rw [Fintype.linearIndependent_iff] at hDCg_liC ⊢
    intro q hq i
    have hqC : ∑ j : s, (q j : ℂ) • (DC ∘ g) j = 0 := by
      convert hq using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact algebraMap_smul ℂ (q j) ((DC ∘ g) j)
    exact Rat.cast_eq_zero.mp (hDCg_liC (fun j => (q j : ℂ)) hqC i)
  have hg_liQ : LinearIndependent ℚ g := LinearIndependent.of_comp DC hDCg_liQ
  have hcard_le : Fintype.card s ≤ Module.finrank ℚ B := hg_liQ.fintype_card_le_finrank
  have hfr_eq : Module.finrank ℚ B = Fintype.card S := by omega
  have hcard_eq : Fintype.card s = Module.finrank ℚ B := by omega
  refine ⟨?_, hfr_eq⟩
  by_cases hs_ne : Nonempty s
  · let bB : Module.Basis s ℚ B := basisOfLinearIndependentOfCardEqFinrank hg_liQ hcard_eq
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hDx : D x = 0 := LinearMap.mem_ker.mp hx
    have hDCx : DC x = 0 := by
      ext t
      change (D x t : ℂ) = 0
      rw [hDx, Pi.zero_apply, Complex.ofReal_zero]
    have hsum : ∑ i : s, bB.repr x i • (DC ∘ g) i = 0 := by
      have hx_eq : ∑ i : s, bB.repr x i • g i = x := by
        simpa [bB] using bB.sum_repr x
      calc ∑ i : s, bB.repr x i • (DC ∘ g) i
          = DC (∑ i : s, bB.repr x i • g i) := by simp [map_sum, map_smul]
        _ = DC x := by rw [hx_eq]
        _ = 0 := hDCx
    have hcoeff : ∀ i : s, bB.repr x i = 0 :=
      Fintype.linearIndependent_iff.mp hDCg_liQ (fun i => bB.repr x i) hsum
    have hx_eq : ∑ i : s, bB.repr x i • g i = x := by
      simpa [bB] using bB.sum_repr x
    rw [← hx_eq]
    simp [hcoeff]
  · have hcard0 : Fintype.card s = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hs_ne)
    have : Subsingleton B := (Module.finrank_zero_iff (R := ℚ) (M := B)).mp (by omega)
    exact Function.injective_of_subsingleton D

/-! ## 2. Totally complex quadratic extension -/

private lemma isTotallyComplex_of_sq_eq_neg_one (E : Type) [Field E]
    (a : E) (ha : a ^ 2 = -1) : IsTotallyComplex E := by
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hreal
  have hreal' : ComplexEmbedding.IsReal v.embedding := InfinitePlace.isReal_iff.mp hreal
  have him : (v.embedding a).im = 0 := by
    have hconj : starRingEnd ℂ (v.embedding a) = v.embedding a := by
      simpa [ComplexEmbedding.conjugate_coe_eq] using RingHom.congr_fun hreal' a
    exact Complex.conj_eq_iff_im.mp hconj
  have hsq : (v.embedding a) ^ 2 = -1 := by
    rw [← map_pow, ha, map_neg, map_one]
  have hre : (v.embedding a).re ^ 2 = -1 := by
    have := congrArg Complex.re hsq
    simp [sq, him] at this
    linarith
  nlinarith [sq_nonneg (v.embedding a).re]

private lemma irreducible_X_sq_add_one {F : Type} [Field F]
    (hno : ¬ ∃ a : F, a ^ 2 = -1) : Irreducible (Polynomial.X ^ 2 + 1 : F[X]) := by
  set p : F[X] := Polynomial.X ^ 2 + 1
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro q r hqr
    have hq_ne : q ≠ 0 := fun h0 => hp_ne (by rw [hqr, h0, zero_mul])
    have hr_ne : r ≠ 0 := fun h0 => hp_ne (by rw [hqr, h0, mul_zero])
    have hsum : q.natDegree + r.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hq_ne hr_ne, ← hqr, hdeg]
    by_cases hq0 : q.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro h0
        apply hq_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, h0, map_zero]))
    · by_cases hr0 : r.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hr0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h0
          apply hr_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hr0, h0, map_zero]))
      · exfalso
        have hq1 : q.natDegree = 1 := by omega
        have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
        have hlc : q.coeff 1 ≠ 0 := by
          rw [← hq1]
          exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
        let a : F := -q.coeff 0 / q.coeff 1
        have hqa : q.eval a = 0 := by
          rw [hq_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, a]
          field_simp
          ring
        have hpa : p.eval a = 0 := by
          rw [hqr, Polynomial.eval_mul, hqa, zero_mul]
        have hsq : a ^ 2 + 1 = 0 := by
          simpa [p] using hpa
        exact hno ⟨a, by linear_combination hsq⟩

/-- Every number field embeds into a totally complex number field. -/
theorem exists_totallyComplex_extension (F : Type) [Field F] [NumberField F] :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsTotallyComplex E),
      Nonempty (F →+* E) := by
  by_cases h : ∃ a : F, a ^ 2 = -1
  · obtain ⟨a, ha⟩ := h
    exact ⟨F, inferInstance, inferInstance, isTotallyComplex_of_sq_eq_neg_one F a ha,
      ⟨RingHom.id F⟩⟩
  · have hirr : Irreducible (Polynomial.X ^ 2 + 1 : F[X]) := irreducible_X_sq_add_one h
    have : Fact (Irreducible (Polynomial.X ^ 2 + 1 : F[X])) := ⟨hirr⟩
    let E : Type := AdjoinRoot (Polynomial.X ^ 2 + 1 : F[X])
    let ι : F →+* E := AdjoinRoot.of (Polynomial.X ^ 2 + 1 : F[X])
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
    have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun q => by
      have hcomp : (algebraMap F E).comp (algebraMap ℚ F) = algebraMap ℚ E :=
        Subsingleton.elim _ _
      exact (RingHom.congr_fun hcomp q).symm
    have hne : (Polynomial.X ^ 2 + 1 : F[X]) ≠ 0 := hirr.ne_zero
    have : FiniteDimensional F E := (AdjoinRoot.powerBasis hne).finite
    have : FiniteDimensional ℚ E := Module.Finite.trans F E
    have : NumberField E := NumberField.mk
    have hroot : (AdjoinRoot.root (Polynomial.X ^ 2 + 1 : F[X])) ^ 2 = -1 := by
      have heval := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : F[X])
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one] at heval
      linear_combination heval
    exact ⟨E, inferInstance, inferInstance,
      isTotallyComplex_of_sq_eq_neg_one E _ hroot, ⟨ι⟩⟩

/-! ## 3. Bridge from `[Algebra ℚ F] [FiniteDimensional ℚ F]` to `NumberField F` -/

/-- Construct `NumberField F` from `[Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]`,
handling the `Algebra ℚ F` typeclass diamond via `Subsingleton.elim`. -/
theorem numberField_of_finiteDimensional (F : Type) [Field F]
    [alg : Algebra ℚ F] [hfin : FiniteDimensional ℚ F] : NumberField F := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have halg : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : @FiniteDimensional ℚ F _ _ DivisionRing.toRatAlgebra.toModule := by
    rwa [← halg]
  exact @NumberField.mk F _ inferInstance ‹_›

/-! ## 4. Volume detection -/

private lemma bwVecC_eq_complexify (E : Type) [Field E] [NumberField E] :
    bwVecC E = LinearMap.pi fun s =>
      (Complex.ofRealLI.restrictScalars ℚ).comp (LinearMap.proj s ∘ₗ bwVec E) := by
  ext β s
  rfl

/-- Volume detection from a natural surjection `Limit3 K ↠ BlochGroup K`. -/
theorem numberFieldVolumeDetection_of_surjection
    (hU : UpstreamBorelPackage)
    (hS : TotallyComplexBlochSpan)
    (hSurj : NaturalBlochSurjection) :
    NumberFieldVolumeDetection := by
  intro F _ _ _ c hc
  let β : BlochGroup F := Submodule.Quotient.mk c
  have : NumberField F := numberField_of_finiteDimensional F
  obtain ⟨E, _, _, _, ⟨ι⟩⟩ := exists_totallyComplex_extension F
  obtain ⟨Ψ, hΨ_surj, hΨ_nat⟩ := hSurj.exists_family
  obtain ⟨hfin_L, hle_L⟩ := hU.finrank_le E
  have hfin_B : Module.Finite ℚ (BlochGroup E) :=
    Module.Finite.of_surjective (Ψ E) (hΨ_surj E)
  have hle_B : Module.finrank ℚ (BlochGroup E) ≤ Module.finrank ℚ (Limit3 E) :=
    LinearMap.finrank_le_finrank_of_surjective (hΨ_surj E)
  have hspan_E : Submodule.span ℂ (Set.range (LinearMap.pi fun s =>
      (Complex.ofRealLI.restrictScalars ℚ).comp (LinearMap.proj s ∘ₗ bwVec E))) = ⊤ := by
    rw [← bwVecC_eq_complexify E]
    exact hS E
  obtain ⟨hinj_bw, hfr_B⟩ :=
    dimension_pinch (bwVec E) hfin_B (hle_B.trans hle_L) hspan_E
  have hfr_eq : Module.finrank ℚ (Limit3 E) = Module.finrank ℚ (BlochGroup E) := by omega
  have hΨ_inj : Function.Injective (Ψ E) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mpr (hΨ_surj E)
  have hbw_zero : bwVec E (sendBloch ι β) = 0 := by
    rw [bwVec_eq_zero_iff_forall_emb]
    intro τ
    rw [bwBloch_sendBloch]
    exact hc (τ.comp ι)
  have hsend_zero : sendBloch ι β = 0 := hinj_bw (hbw_zero.trans (map_zero (bwVec E)).symm)
  obtain ⟨x, hx⟩ := hΨ_surj F β
  have hΨ_lim : Ψ E (limit3Map ι x) = 0 := by
    rw [← hΨ_nat ι x, hx, hsend_zero]
  have hlim_zero : limit3Map ι x = 0 := hΨ_inj (hΨ_lim.trans (map_zero (Ψ E)).symm)
  have hx_zero : x = 0 := hU.field_injective ι (hlim_zero.trans (map_zero (limit3Map ι)).symm)
  change β = 0
  rw [← hx, hx_zero, map_zero]

/-- Volume detection from a natural injection `BlochGroup K ↪ Limit3 K`. -/
theorem numberFieldVolumeDetection_of_injection
    (hU : UpstreamBorelPackage)
    (hS : TotallyComplexBlochSpan)
    (hInj : NaturalBlochInjection) :
    NumberFieldVolumeDetection := by
  intro F _ _ _ c hc
  let β : BlochGroup F := Submodule.Quotient.mk c
  have : NumberField F := numberField_of_finiteDimensional F
  obtain ⟨E, _, _, _, ⟨ι⟩⟩ := exists_totallyComplex_extension F
  obtain ⟨Φ, hΦ_inj, hΦ_nat⟩ := hInj.exists_family
  obtain ⟨hfin_L, hle_L⟩ := hU.finrank_le E
  have hfin_B : Module.Finite ℚ (BlochGroup E) :=
    Module.Finite.of_injective (Φ E) (hΦ_inj E)
  have hle_B : Module.finrank ℚ (BlochGroup E) ≤ Module.finrank ℚ (Limit3 E) :=
    LinearMap.finrank_le_finrank_of_injective (hΦ_inj E)
  have hspan_E : Submodule.span ℂ (Set.range (LinearMap.pi fun s =>
      (Complex.ofRealLI.restrictScalars ℚ).comp (LinearMap.proj s ∘ₗ bwVec E))) = ⊤ := by
    rw [← bwVecC_eq_complexify E]
    exact hS E
  obtain ⟨hinj_bw, _⟩ :=
    dimension_pinch (bwVec E) hfin_B (hle_B.trans hle_L) hspan_E
  have hbw_zero : bwVec E (sendBloch ι β) = 0 := by
    rw [bwVec_eq_zero_iff_forall_emb]
    intro τ
    rw [bwBloch_sendBloch]
    exact hc (τ.comp ι)
  have hsend_zero : sendBloch ι β = 0 := hinj_bw (hbw_zero.trans (map_zero (bwVec E)).symm)
  have hlim_zero : limit3Map ι (Φ F β) = 0 := by
    rw [hΦ_nat ι β, hsend_zero, map_zero]
  have hΦ_zero : Φ F β = 0 :=
    hU.field_injective ι (hlim_zero.trans (map_zero (limit3Map ι)).symm)
  exact hΦ_inj F (hΦ_zero.trans (map_zero (Φ F)).symm)

end Ramakrishnan.BorelSurge
