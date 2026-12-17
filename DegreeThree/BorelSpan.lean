module

public import DegreeThree.BorelInterface
public import DegreeThree.BorelUpstream
public import DegreeThree.Q23Rogers
public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Degree
public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Independence
public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Span
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Pole
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Arithmetic Interpolation Volume Spanner

Proves `Ramakrishnan.BorelSurge.TotallyComplexBlochSpan`:
for every totally complex number field `E`, the complexified Bloch–Wigner volume vectors
`bwVecC E : BlochGroup E →ₗ[ℚ] (InfinitePlace E → ℂ)` span `InfinitePlace E → ℂ` over `ℂ`.
-/

@[expose] public section

noncomputable section

namespace Ramakrishnan.BorelSurge

open scoped TensorProduct ComplexConjugate
open NumberField
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.NumberTheory.Transcendence.MixedTate.PathSpan

attribute [local instance] FreeLine.assembled

/-! ## Section 1: Rationalized Kummer log map -/

section KummerLog

/-- Given a field `E` with an embedding `s : E →+* ℂ`, construct a type `I` and an additive
homomorphism `xRat : Additive Eˣ →+ (I →₀ ℚ)` whose complexification `x : Additive Eˣ →+ (I →₀ ℂ)`
spans `I →₀ ℂ` over `ℂ` and whose kernel consists precisely of torsion units. -/
private lemma kummerLog_exists {E : Type} [Field E] (s : E →+* ℂ) :
    ∃ (I : Type) (xRat : Additive Eˣ →+ (I →₀ ℚ)),
      (∀ u : Eˣ, xRat (.ofMul u) = 0 → IsOfFinOrder u) ∧
      Submodule.span ℂ
        (Set.range (fun u : Additive Eˣ =>
          Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero (xRat u))) = ⊤ := by
  let T : Submodule ℚ ℂ := ℚ ∙ tatePeriod
  have hlog_mul (u v : Eˣ) :
      T.mkQ (Complex.log (s (u * v : Eˣ))) =
        T.mkQ (Complex.log (s u)) + T.mkQ (Complex.log (s v)) := by
    rw [← map_add]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    have hsu : s u ≠ 0 := (map_ne_zero s).mpr u.ne_zero
    have hsv : s v ≠ 0 := (map_ne_zero s).mpr v.ne_zero
    have hexp :
        Complex.exp (Complex.log (s (u * v : Eˣ)) -
          (Complex.log (s u) + Complex.log (s v))) = 1 := by
      rw [Complex.exp_sub, Complex.exp_add,
        Complex.exp_log ((map_ne_zero s).mpr (u * v).ne_zero),
        Complex.exp_log hsu, Complex.exp_log hsv]
      have hmul : s (u * v : Eˣ) = s u * s v := by
        rw [Units.val_mul, map_mul]
      rw [hmul, div_self (mul_ne_zero hsu hsv)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    rw [hn]
    change (n : ℂ) * tatePeriod ∈ T
    rw [show (n : ℂ) * tatePeriod = ((n : ℚ) : ℚ) • tatePeriod by
      rw [Rat.smul_def]; push_cast; rfl]
    exact Submodule.smul_mem T _ (Submodule.mem_span_singleton_self _)
  have hlog_one : T.mkQ (Complex.log (s (1 : Eˣ))) = 0 := by
    simp [Units.val_one, map_one, Complex.log_one]
  let lHom : Additive Eˣ →+ (ℂ ⧸ T) :=
    { toFun := fun u => T.mkQ (Complex.log (s u.toMul))
      map_zero' := hlog_one
      map_add' := fun u v => hlog_mul u.toMul v.toMul }
  let L : Submodule ℚ (ℂ ⧸ T) := Submodule.span ℚ (Set.range lHom)
  let I : Type := Module.Free.ChooseBasisIndex ℚ L
  let b : Module.Basis I ℚ L := Module.Free.chooseBasis ℚ L
  obtain ⟨g, hg⟩ := b.repr.toLinearMap.exists_extend
  have hv (y : L) : g y.1 = b.repr y := LinearMap.congr_fun hg y
  let xRat : Additive Eˣ →+ (I →₀ ℚ) := g.toAddMonoidHom.comp lHom
  let p : (ℂ ⧸ T) →ₗ[ℚ] (I →₀ ℂ) :=
    (Finsupp.mapRange.linearMap (Algebra.linearMap ℚ ℂ)).comp g
  refine ⟨I, xRat, ?_, ?_⟩
  · intro u hu
    let y : L := ⟨lHom (.ofMul u), Submodule.subset_span ⟨.ofMul u, rfl⟩⟩
    have hy : y = 0 := by
      apply b.repr.injective
      rw [map_zero, ← hv]
      exact hu
    have hmem : Complex.log (s u) ∈ T := by
      rw [← Submodule.ker_mkQ T]
      exact congrArg Subtype.val hy
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.den, q.den_pos, Units.ext (s.injective ?_)⟩
    rw [Units.val_pow_eq_pow_val, Units.val_one, map_one, map_pow,
      ← Complex.exp_log ((map_ne_zero s).mpr u.ne_zero), ← Complex.exp_nat_mul, ← hq,
      Rat.smul_def, ← mul_assoc,
      show (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) by exact_mod_cast q.den_mul_eq_num,
      Complex.exp_int_mul, tatePeriod, Complex.exp_two_pi_mul_I, one_zpow]
  · let xC : Additive Eˣ → (I →₀ ℂ) := fun u =>
      Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero (xRat u)
    let W : Submodule ℂ (I →₀ ℂ) := Submodule.span ℂ (Set.range xC)
    have hL : L ≤ (W.restrictScalars ℚ).comap p := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, rfl⟩
      exact Submodule.subset_span ⟨u, rfl⟩
    change W = ⊤
    rw [eq_top_iff, ← (Finsupp.basisSingleOne (ι := I) (R := ℂ)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hm : p (b i).1 ∈ W := hL (b i).2
    have heq : Finsupp.basisSingleOne i = p (b i).1 := by
      simp [p, hv]
    exact heq ▸ hm

end KummerLog

/-! ## Section 2: Bilinear factorization from vanishing on Bloch cycles -/

section BilinearFactorization

/-- Extend an additive homomorphism `Additive Eˣ →+ M` (into a `ℚ`-vector space `M`)
to a `ℚ`-linear map `(ℚ ⊗[ℤ] Additive Eˣ) →ₗ[ℚ] M`. -/
private def liftRatUnits {E M : Type} [Field E] [AddCommGroup M] [Module ℚ M]
    (f : Additive Eˣ →+ M) : TensorProduct ℤ ℚ (Additive Eˣ) →ₗ[ℚ] M :=
  (TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun (q : ℚ) (u : Additive Eˣ) => q • f u)
      (fun q₁ q₂ u => add_smul q₁ q₂ (f u))
      (fun n q u => by rw [zsmul_eq_mul, mul_smul, ← Int.cast_smul_eq_zsmul ℚ n])
      (fun q u₁ u₂ => by rw [map_add, smul_add])
      (fun n q u => by rw [map_zsmul, smul_comm]))).toAddMonoidHom.toRatLinearMap

@[simp] private lemma liftRatUnits_tmul {E M : Type} [Field E] [AddCommGroup M] [Module ℚ M]
    (f : Additive Eˣ →+ M) (q : ℚ) (u : Additive Eˣ) :
    liftRatUnits f (q ⊗ₜ[ℤ] u) = q • f u := rfl

private lemma liftRatUnits_injective {E M : Type} [Field E] [AddCommGroup M] [Module ℚ M]
    (f : Additive Eˣ →+ M) (hf : ∀ u : Eˣ, f (.ofMul u) = 0 → IsOfFinOrder u) :
    Function.Injective (liftRatUnits f) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have hex : ∀ η : TensorProduct ℤ ℚ (Additive Eˣ),
      ∃ (n : ℕ) (v : Additive Eˣ), 0 < n ∧ (n : ℚ) • η = (1 : ℚ) ⊗ₜ[ℤ] v := by
    intro η
    refine TensorProduct.inductionOn (motive := fun η =>
        ∃ (n : ℕ) (v : Additive Eˣ), 0 < n ∧ (n : ℚ) • η = (1 : ℚ) ⊗ₜ[ℤ] v) η ?_ ?_
    · intro q u
      refine ⟨q.den, q.num • u, q.den_pos, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul,
        show (q.den : ℚ) * q = (q.num : ℚ) by exact_mod_cast q.den_mul_eq_num,
        show (q.num : ℚ) = q.num • (1 : ℚ) by simp [zsmul_eq_mul],
        TensorProduct.smul_tmul]
    · intro x y ihx ihy
      obtain ⟨n₁, v₁, hn₁, h₁⟩ := ihx
      obtain ⟨n₂, v₂, hn₂, h₂⟩ := ihy
      refine ⟨n₁ * n₂, (n₂ : ℤ) • v₁ + (n₁ : ℤ) • v₂, Nat.mul_pos hn₁ hn₂, ?_⟩
      rw [TensorProduct.tmul_add, smul_add, Nat.cast_mul,
        mul_comm (n₁ : ℚ) (n₂ : ℚ), mul_smul, h₁,
        mul_comm (n₂ : ℚ) (n₁ : ℚ), mul_smul, h₂,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      congr 1
      · rw [show (n₂ : ℚ) = (n₂ : ℤ) • (1 : ℚ) by simp [zsmul_eq_mul], TensorProduct.smul_tmul]
      · rw [show (n₁ : ℚ) = (n₁ : ℤ) • (1 : ℚ) by simp [zsmul_eq_mul], TensorProduct.smul_tmul]
  obtain ⟨n, v, hn, hnv⟩ := hex ξ
  have hfv : f v = 0 := by
    have h1 : liftRatUnits f ((n : ℚ) • ξ) = 0 := by rw [map_smul, hξ, smul_zero]
    rw [hnv, liftRatUnits_tmul, one_smul] at h1
    exact h1
  have hfin : IsOfFinOrder v.toMul := hf v.toMul (by simpa using hfv)
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hmv : m • v = 0 := by
    apply Additive.toMul.injective
    simpa [toMul_nsmul] using hpow
  have hmn : ((m : ℚ) * (n : ℚ)) • ξ = 0 := by
    rw [mul_smul, hnv, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      show (m : ℚ) = ((m : ℤ) : ℚ) * (1 : ℚ) by simp,
      ← zsmul_eq_mul, TensorProduct.smul_tmul, natCast_zsmul, hmv, TensorProduct.tmul_zero]
  have hmn_ne : (m : ℚ) * (n : ℚ) ≠ 0 := by positivity
  exact (smul_eq_zero.mp hmn).resolve_left hmn_ne

/-- If a linear combination `c : InfinitePlace E → ℂ` of Bloch–Wigner volumes vanishes on
every Bloch cycle of `E`, then it factors through a `ℂ`-bilinear form `B` on `V := I →₀ ℂ`
via the Kummer log map `x : Additive Eˣ →+ V`. -/
private lemma exists_bilinear_of_vanish_blochCycle
    {E : Type} [Field E] [NumberField E]
    (I : Type) (xRat : Additive Eˣ →+ (I →₀ ℚ))
    (hxDet : ∀ u : Eˣ, xRat (.ofMul u) = 0 → IsOfFinOrder u)
    (c : InfinitePlace E → ℂ)
    (hc : ∀ b : BlochCycle E, ∑ w : InfinitePlace E, c w * (bwPre w.embedding b.1 : ℂ) = 0) :
    ∃ B : (I →₀ ℂ) →ₗ[ℂ] (I →₀ ℂ) →ₗ[ℂ] ℂ,
      ∀ (a b : Eˣ), (a : E) + (b : E) = 1 →
        B (Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero (xRat (.ofMul a)))
          (Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero (xRat (.ofMul b))) =
          ∑ w : InfinitePlace E, c w * (blochWigner (w.embedding (a : E)) : ℂ) := by
  let xQ : TensorProduct ℤ ℚ (Additive Eˣ) →ₗ[ℚ] (I →₀ ℚ) := liftRatUnits xRat
  have hxQ_inj : Function.Injective xQ := liftRatUnits_injective xRat hxDet
  let Φ : TensorProduct ℚ (TensorProduct ℤ ℚ (Additive Eˣ)) (TensorProduct ℤ ℚ (Additive Eˣ)) →ₗ[ℚ]
      TensorProduct ℚ (I →₀ ℚ) (I →₀ ℚ) := TensorProduct.map xQ xQ
  have hΦ_inj : Function.Injective Φ := TensorProduct.map_injective_of_flat_flat xQ xQ hxQ_inj hxQ_inj
  let f : PreBloch E →ₗ[ℚ] TensorProduct ℚ (I →₀ ℚ) (I →₀ ℚ) := Φ.comp (wedgeMap E)
  let ψ : PreBloch E →ₗ[ℚ] ℂ :=
    ∑ w : InfinitePlace E,
      ((c w • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℚ).comp
        ((Complex.ofRealLI.restrictScalars ℚ).comp (bwPre w.embedding))
  have hψ_apply (b : PreBloch E) :
      ψ b = ∑ w : InfinitePlace E, c w * (bwPre w.embedding b : ℂ) := by
    simp [ψ, LinearMap.sum_apply, smul_eq_mul]
  have hker : LinearMap.ker f ≤ LinearMap.ker ψ := by
    intro b hb
    rw [LinearMap.mem_ker] at hb ⊢
    rw [hψ_apply]
    have hwb : wedgeMap E b = 0 := hΦ_inj (by simpa [f] using hb)
    exact hc ⟨b, LinearMap.mem_ker.mpr hwb⟩
  let ψ_range : LinearMap.range f →ₗ[ℚ] ℂ :=
    (Submodule.liftQ (LinearMap.ker f) ψ hker).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨Λ, hΛ⟩ := ψ_range.exists_extend
  have hΛ_f (b : PreBloch E) : Λ (f b) = ψ b := by
    have h1 : Λ ((LinearMap.range f).subtype ⟨f b, ⟨b, rfl⟩⟩) = ψ_range ⟨f b, ⟨b, rfl⟩⟩ :=
      LinearMap.congr_fun hΛ ⟨f b, ⟨b, rfl⟩⟩
    rw [Submodule.coe_subtype] at h1
    rw [h1]
    simp only [ψ_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have h2 : f.quotKerEquivRange.symm ⟨f b, ⟨b, rfl⟩⟩ = Submodule.Quotient.mk b := by
      apply f.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [h2, Submodule.liftQ_apply]
  let B₀ : (I →₀ ℂ) →ₗ[ℂ] (I →₀ ℂ) →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ fun i =>
      Finsupp.linearCombination ℂ fun j =>
        Λ (Finsupp.single i (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single j (1 : ℚ))
  have hB₀_rat (u v : I →₀ ℚ) :
      B₀ (Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero u)
         (Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero v) =
        Λ (u ⊗ₜ[ℚ] v) := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ =>
      rw [Finsupp.mapRange_add (fun _ _ => Rat.cast_add _ _), map_add, LinearMap.add_apply,
        ih₁, ih₂, TensorProduct.add_tmul, map_add]
    | single i r =>
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ =>
        rw [Finsupp.mapRange_add (fun _ _ => Rat.cast_add _ _), map_add,
          ih₁, ih₂, TensorProduct.tmul_add, map_add]
      | single j s =>
        rw [Finsupp.mapRange_single, Finsupp.mapRange_single]
        simp only [B₀, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
        have hr : Finsupp.single i r = r • Finsupp.single i (1 : ℚ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        have hs : Finsupp.single j s = s • Finsupp.single j (1 : ℚ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hr, hs, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
          Rat.smul_def, Rat.smul_def]
  let B : (I →₀ ℂ) →ₗ[ℂ] (I →₀ ℂ) →ₗ[ℂ] ℂ := B₀ - B₀.flip
  refine ⟨B, fun a b hab => ?_⟩
  have ha1 : (a : E) ≠ 1 := by
    intro h1
    have hb0 : (b : E) = 0 := by linear_combination hab - h1
    exact b.ne_zero hb0
  let z : Punc E := ⟨(a : E), a.ne_zero, ha1⟩
  have hzb : Units.mk0 (1 - z.1) (sub_ne_zero.mpr z.2.2.symm) = b := by
    apply Units.ext
    change 1 - (a : E) = (b : E)
    linear_combination -hab
  have hza : Units.mk0 z.1 z.2.1 = a := Units.ext rfl
  have hB : B (Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero (xRat (.ofMul a)))
      (Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero (xRat (.ofMul b))) =
      Λ (xRat (.ofMul a) ⊗ₜ[ℚ] xRat (.ofMul b) - xRat (.ofMul b) ⊗ₜ[ℚ] xRat (.ofMul a)) := by
    simp only [B, LinearMap.sub_apply, LinearMap.flip_apply, map_sub, hB₀_rat]
  rw [hB]
  have hf_single : f (Finsupp.single z 1) =
      xRat (.ofMul a) ⊗ₜ[ℚ] xRat (.ofMul b) - xRat (.ofMul b) ⊗ₜ[ℚ] xRat (.ofMul a) := by
    simp only [f, LinearMap.comp_apply, wedgeMap, Finsupp.linearCombination_single, one_smul,
      wedgeTerm, hza, hzb, Φ, map_sub, TensorProduct.map_tmul, unitTensor, xQ,
      liftRatUnits_tmul, one_smul]
  rw [← hf_single, hΛ_f, hψ_apply]
  simp [bwPre, z]

end BilinearFactorization

/-! ## Section 3: Analytic continuity and algebraic independence of Bloch–Wigner -/

section BlochWignerIndependence

open Topology Filter Set Analytic

local instance : LocallyPathConnectedSpace Mono.plane := IsAnalyticCurve.locally

private lemma good_of_mem_halfDisk {z : ℂ} (hz : z ∈ halfDisk) : Q23.Good z := by
  have hdist : ‖z - (2⁻¹ : ℂ)‖ < 1 / 4 := by
    simpa [halfDisk, Metric.mem_ball, dist_eq_norm] using hz
  have hre_sub : |(z - (2⁻¹ : ℂ)).re| < 1 / 4 :=
    (Complex.abs_re_le_norm _).trans_lt hdist
  have hre : 1 / 4 < z.re ∧ z.re < 3 / 4 := by
    rw [Complex.sub_re, abs_lt] at hre_sub
    norm_num at hre_sub
    constructor <;> linarith
  refine ⟨(half_norm hz).1, Or.inl ?_⟩
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma blochWigner_continuousOn_halfDisk :
    ContinuousOn (fun z : ℂ => (blochWigner z : ℂ)) halfDisk := by
  have hgood : ∀ z ∈ halfDisk, Q23.Good z := fun _ hz => good_of_mem_halfDisk hz
  have hg_cont : ContinuousOn Q23.g halfDisk :=
    (Tangent.analytic_gauge Q23.pole 0 [false, true]).continuousOn.mono
      (fun z hz => Q23.slit (hgood z hz))
  have hli_eq : EqOn complexLi2 (fun z => -Q23.g z) halfDisk := by
    intro z hz
    have h1 := Q23.gauge_integral (hgood z hz)
    rw [← complexLi2_eq_li] at h1
    dsimp only
    rw [h1, neg_neg]
  have hli_cont : ContinuousOn complexLi2 halfDisk := hg_cont.neg.congr hli_eq
  have hlog_norm : ContinuousOn (fun z : ℂ => Real.log ‖z‖) halfDisk :=
    fun z hz => (continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr (half_norm hz).1)).continuousWithinAt
  have harg : ContinuousOn (fun z : ℂ => Complex.arg (1 - z)) halfDisk := by
    have hlog1 : ContinuousOn (fun z : ℂ => Complex.log (1 - z)) halfDisk := by
      intro z hz
      exact ((continuousAt_const.sub continuousAt_id).clog (hgood z hz).2).continuousWithinAt
    exact (Complex.continuous_im.comp_continuousOn hlog1).congr fun z _ => (Complex.log_im _).symm
  have hbw_real : ContinuousOn blochWigner halfDisk :=
    (Complex.continuous_im.comp_continuousOn hli_cont).add (hlog_norm.mul harg)
  exact Complex.continuous_ofReal.comp_continuousOn hbw_real

private abbrev BWIdx : Type := (Bool × Bool) ⊕ Unit

private def bwRecord (z : ℂ) : BWIdx → ℂ
  | .inl (b, c) => recordLogs z b c
  | .inr () => (blochWigner z : ℂ)

private def bwRank : BWIdx → ℕ
  | .inl _ => 1
  | .inr () => 2

private lemma h12 : 1 ≤ 2 := by decide

private def s0 : Mono.Slot 2 := Mono.one h12 false
private def s1 : Mono.Slot 2 := Mono.one h12 true
private def s01 : Mono.Slot 2 := ⟨[false, true], by simp⟩

private def bwC0 : ℂ := Q23.g (Mono.base : ℂ)

/-- Complexified polynomial model of `(blochWigner z : ℂ)` in length-2 holonomy coordinates. -/
private def bwModel (x : Mono.Vec 2 × Mono.Vec 2) : ℂ :=
  (-(x.1 s01 + x.1 s0 * Mono.logHalf + bwC0)
    + (x.2 s01 + x.2 s0 * conj Mono.logHalf + conj bwC0)
    + ((x.1 s0 + Mono.logHalf + (x.2 s0 + conj Mono.logHalf)) / 2)
      * ((x.1 s1 + Mono.logHalf) - (x.2 s1 + conj Mono.logHalf))) / (2 * Complex.I)

private lemma bwModel_diff : Differentiable ℂ bwModel := by
  unfold bwModel
  fun_prop

private def bwPoint (x : Mono.Vec 2 × Mono.Vec 2) : BWIdx → ℂ
  | .inl (b, c) => Mono.atLog h12 x b c
  | .inr () => bwModel x

private lemma bwPoint_diff : Differentiable ℂ bwPoint := by
  apply differentiable_pi.mpr
  rintro (⟨b, c⟩ | ⟨⟩)
  · cases c <;> simp [bwPoint, Mono.atLog] <;> fun_prop
  · exact bwModel_diff

private lemma exp_log_std {y : Mono.plane} (γ : πpath Mono.base y) (b : Bool) :
    Complex.exp (Mono.input 2 γ (Mono.one h12 b) + Mono.logHalf) =
      if b then 1 - (y : ℂ) else (y : ℂ) := by
  have nb : (Mono.base : ℂ) ≠ 0 := (domain_std _).mp Mono.base.property |>.1
  rw [Complex.exp_add, Mono.logHalf, Complex.exp_log nb, Mono.input_val, Mono.one]
  change Complex.exp (iteratedIntegral γ [poleForm standard b]) * (Mono.base : ℂ) = _
  rw [exp_single_pole standard b γ]
  cases b <;> simp [Mono.base]
  ring

private lemma bw_indep_halfDisk :
    ∀ p : MvPolynomial BWIdx ℂ,
      (∀ z ∈ halfDisk, MvPolynomial.aeval (bwRecord z) p = 0) →
      ∀ t : BWIdx → ℂ, MvPolynomial.aeval t p = 0 := by
  classical
  intro p hp
  let sample : Mono.Loop × Mono.Loop → BWIdx → ℂ :=
    fun x => bwPoint (Mono.input 2 x.1, star (Mono.input 2 x.2))
  -- Step 1: Polarization and continuation from a neighborhood of `base = 1/2` to all loop pairs.
  have hvanish : ∀ x : Mono.Loop × Mono.Loop, MvPolynomial.aeval (sample x) p = 0 := by
    intro x
    have hPdiff : Differentiable ℂ (fun v : Mono.Vec 2 × Mono.Vec 2 =>
        MvPolynomial.aeval (bwPoint v) p) := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C => simp
      | add _ _ a b => simp only [map_add]; exact a.add b
      | mul_X _ i a =>
        simp only [map_mul, MvPolynomial.aeval_X]
        exact a.mul (differentiable_pi.mp bwPoint_diff i)
    refine Mono.continue_pair (Mono.branches_input 2) hPdiff ?_ x.1 x.2
    obtain ⟨g, hg, hd⟩ := Mono.branches_input 2 (γ := .refl Mono.base)
    refine (hg.comp (fun v => MvPolynomial.aeval (bwPoint (v, star v)) p)).congr ?_
    rw [← Mono.map_plane]
    apply eventually_map.mpr
    have ev := continuous_subtype_val.tendsto Mono.base
    -- On a small ball around `base = 1/2`, `g z` computes the logs and `Q23.g z = -complexLi2 z`.
    have hlog_ev : ∀ᶠ w : Mono.plane in 𝓝 Mono.base,
        ∀ b : Bool, g w (Mono.one h12 b) + Mono.logHalf =
          Complex.log (if b then 1 - (w : ℂ) else (w : ℂ)) := by
      filter_upwards [hg.realizable,
        ev.eventually (Mono.small h12 hg hd.self_of_nhds.continuousAt)] with w hw hs b
      obtain ⟨δ, hδ⟩ := hw
      rw [← hδ] at hs ⊢
      have he := Complex.log_exp (hs b).1 (hs b).2.le
      rw [exp_log_std δ b] at he
      exact he.symm
    have hlog_ev_C : ∀ᶠ z : ℂ in 𝓝 (Mono.base : ℂ),
        ∀ b : Bool, g z (Mono.one h12 b) + Mono.logHalf =
          Complex.log (if b then 1 - z else z) := by
      rwa [← Mono.map_plane, eventually_map]
    -- Show `g z s01 + g z s0 * logHalf + bwC0 = Q23.g z` on a small ball around `base`.
    have hli_ev_C : ∀ᶠ z : ℂ in 𝓝 (Mono.base : ℂ),
        g z s01 + g z s0 * Mono.logHalf + bwC0 = Q23.g z := by
      have hderiv_s01 : ∀ᶠ z : ℂ in 𝓝 (Mono.base : ℂ),
          HasDerivAt (fun t => g t s01) (z⁻¹ * g z s1) z := by
        rw [← Mono.map_plane, eventually_map]
        filter_upwards [hg.exists_eventually] with w hw
        obtain ⟨δ, hδ⟩ := hw
        rw [Path.Homotopic.Quotient.refl_trans] at hδ
        let q (z : ℂ) : Mono.plane :=
          if h : z ∈ Mono.plane then ⟨z, h⟩ else Mono.base
        have hq_eq : ∀ z : Mono.plane, q z = z := fun z => by simp [q]
        have hq_hol : HolAt q w := by
          apply regAt_subtype.mpr
          apply regAt_id.congr
          filter_upwards [(poleDomain_open standard).mem_nhds w.property] with z hz
          simp [q, show z ∈ Mono.plane from hz]
        have hcont_s01 : Continues
            (fun _ δ => iteratedIntegral δ [poleForm standard false, poleForm standard true])
            δ (fun z : Mono.plane => g (z : ℂ) s01) := by
          have hfn : (fun (y : Mono.plane) (δ : πpath Mono.base y) => Mono.input 2 δ s01) =
              (fun (y : Mono.plane) (δ : πpath Mono.base y) =>
                iteratedIntegral δ [poleForm standard false, poleForm standard true]) := by
            funext y δ
            exact Mono.input_val 2 δ s01
          rw [← hfn]
          exact hδ.comp (fun v : Mono.Vec 2 => v s01)
        have hd_iter := (iteratedIntegral_deriv_cons δ (poleForm standard false)
          [poleForm standard true]).deriv hcont_s01 hq_hol (hq_eq w)
        have heval : (poleForm standard false).eval q (w : ℂ) = (w : ℂ)⁻¹ := by
          rw [poleForm_eval standard false hq_hol]
          have hcomp : (fun t => (q t : ℂ)) =ᶠ[𝓝 (w : ℂ)] id := by
            filter_upwards [(poleDomain_open standard).mem_nhds w.property] with z hz
            simp [q, show z ∈ Mono.plane from hz]
          rw [hcomp.deriv_eq, deriv_id, hq_eq w, std_zero, sub_zero, one_div]
        have hs1_eq : iteratedIntegral δ [poleForm standard true] = g w s1 := by
          have := congrFun hδ.self s1
          rw [Mono.input_val] at this
          exact this.symm
        have hfun_eq : (fun t => g (q t : ℂ) s01) =ᶠ[𝓝 (w : ℂ)] (fun t => g t s01) := by
          filter_upwards [(poleDomain_open standard).mem_nhds w.property] with z hz
          simp [q, show z ∈ Mono.plane from hz]
        have hd_clean : HasDerivAt (fun t => g (q t : ℂ) s01) ((w : ℂ)⁻¹ * g w s1) (w : ℂ) := by
          simpa only [Function.comp_def, heval, hs1_eq] using hd_iter
        exact hd_clean.congr_of_eventuallyEq hfun_eq.symm
      have hderiv_s0 : ∀ᶠ z : ℂ in 𝓝 (Mono.base : ℂ),
          HasDerivAt (fun t => g t s0) (z⁻¹) z := by
        rw [← Mono.map_plane, eventually_map]
        filter_upwards [hg.exists_eventually] with w hw
        obtain ⟨δ, hδ⟩ := hw
        rw [Path.Homotopic.Quotient.refl_trans] at hδ
        let q (z : ℂ) : Mono.plane :=
          if h : z ∈ Mono.plane then ⟨z, h⟩ else Mono.base
        have hq_eq : ∀ z : Mono.plane, q z = z := fun z => by simp [q]
        have hq_hol : HolAt q w := by
          apply regAt_subtype.mpr
          apply regAt_id.congr
          filter_upwards [(poleDomain_open standard).mem_nhds w.property] with z hz
          simp [q, show z ∈ Mono.plane from hz]
        have hcont_s0 : Continues
            (fun _ δ => iteratedIntegral δ [poleForm standard false])
            δ (fun z : Mono.plane => g (z : ℂ) s0) := by
          have hfn : (fun (y : Mono.plane) (δ : πpath Mono.base y) => Mono.input 2 δ s0) =
              (fun (y : Mono.plane) (δ : πpath Mono.base y) =>
                iteratedIntegral δ [poleForm standard false]) := by
            funext y δ
            exact Mono.input_val 2 δ s0
          rw [← hfn]
          exact hδ.comp (fun v : Mono.Vec 2 => v s0)
        have hd_iter := (iteratedIntegral_deriv_cons δ (poleForm standard false) []).deriv
          hcont_s0 hq_hol (hq_eq w)
        have heval : (poleForm standard false).eval q (w : ℂ) = (w : ℂ)⁻¹ := by
          rw [poleForm_eval standard false hq_hol]
          have hcomp : (fun t => (q t : ℂ)) =ᶠ[𝓝 (w : ℂ)] id := by
            filter_upwards [(poleDomain_open standard).mem_nhds w.property] with z hz
            simp [q, show z ∈ Mono.plane from hz]
          rw [hcomp.deriv_eq, deriv_id, hq_eq w, std_zero, sub_zero, one_div]
        have hfun_eq : (fun t => g (q t : ℂ) s0) =ᶠ[𝓝 (w : ℂ)] (fun t => g t s0) := by
          filter_upwards [(poleDomain_open standard).mem_nhds w.property] with z hz
          simp [q, show z ∈ Mono.plane from hz]
        have hd_clean : HasDerivAt (fun t => g (q t : ℂ) s0) (w : ℂ)⁻¹ (w : ℂ) := by
          simpa only [Function.comp_def, heval, iteratedIntegral_nil, mul_one] using hd_iter
        exact hd_clean.congr_of_eventuallyEq hfun_eq.symm
      have hhd_ev : ∀ᶠ z : ℂ in 𝓝 (Mono.base : ℂ), z ∈ halfDisk :=
        Metric.isOpen_ball.mem_nhds half_center
      have hall : ∀ᶠ z : ℂ in 𝓝 (Mono.base : ℂ),
          z ∈ halfDisk ∧
          (∀ b : Bool, g z (Mono.one h12 b) + Mono.logHalf =
            Complex.log (if b then 1 - z else z)) ∧
          HasDerivAt (fun t => g t s01) (z⁻¹ * g z s1) z ∧
          HasDerivAt (fun t => g t s0) z⁻¹ z := by
        filter_upwards [hhd_ev, hlog_ev_C, hderiv_s01, hderiv_s0] with z h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hall
      filter_upwards [Metric.ball_mem_nhds (Mono.base : ℂ) hr_pos] with z hz
      let F : ℂ → ℂ := fun t => g t s01 + g t s0 * Mono.logHalf + bwC0 - Q23.g t
      have hF_deriv : ∀ t ∈ Metric.ball (Mono.base : ℂ) r, HasDerivAt F 0 t := by
        intro t ht
        obtain ⟨ht_hd, ht_log, ht_s01, ht_s0⟩ := hr_sub (Metric.mem_ball.mp ht)
        have hgood_t : Q23.Good t := good_of_mem_halfDisk ht_hd
        have hdg_t : HasDerivAt Q23.g (t⁻¹ * Complex.log (1 - t)) t := by
          have han := (Tangent.analytic_gauge Q23.pole 0 [false, true] t (Q23.slit hgood_t)).differentiableAt
          rw [← Q23.dg t (Q23.slit hgood_t) hgood_t.1]
          exact han.hasDerivAt
        have hF_d := ((ht_s01.add (ht_s0.mul_const Mono.logHalf)).add (hasDerivAt_const t bwC0)).sub hdg_t
        have hlog1 : g t s1 + Mono.logHalf = Complex.log (1 - t) := by
          simpa [s1] using ht_log true
        have hval : t⁻¹ * g t s1 + t⁻¹ * Mono.logHalf + 0 - t⁻¹ * Complex.log (1 - t) = 0 := by
          linear_combination t⁻¹ * hlog1
        rwa [hval] at hF_d
      have hF_eq : F z = F (Mono.base : ℂ) := by
        have hconv : Convex ℝ (Metric.ball (Mono.base : ℂ) r) := convex_ball (Mono.base : ℂ) r
        refine hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) ?_ ?_ hz (Metric.mem_ball_self hr_pos)
        · intro t ht
          exact ((hF_deriv t ht).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [fderivWithin_of_isOpen Metric.isOpen_ball ht,
            ((hF_deriv t ht).hasFDerivAt.restrictScalars ℝ).fderiv]
          simp
      have hF_base : F (Mono.base : ℂ) = 0 := by
        have hgs01 : g (Mono.base : ℂ) s01 = 0 := by
          have := congrFun hg.self s01
          rw [Mono.input_val] at this
          simpa [s01] using this
        have hgs0 : g (Mono.base : ℂ) s0 = 0 := by
          have := congrFun hg.self s0
          rw [Mono.input_val] at this
          simpa [s0, Mono.one] using this
        simp [F, hgs01, hgs0, bwC0]
      exact sub_eq_zero.mp (hF_eq.trans hF_base)
    filter_upwards [hlog_ev, ev.eventually hli_ev_C,
      ev (Metric.isOpen_ball.mem_nhds half_center)] with w hlog hli hhd
    have hpt : bwPoint (g w, star (g w)) = bwRecord w := by
      funext i
      rcases i with ⟨b, c⟩ | ⟨⟩
      · cases c
        · simp [bwPoint, Mono.atLog, bwRecord, recordLogs, hlog b]
        · simp only [bwPoint, Mono.atLog, bwRecord, recordLogs, ↓reduceIte, Pi.star_apply,
            RCLike.star_def, ← map_add, hlog b]
      · simp only [bwPoint, bwRecord, bwModel]
        have hgood_w : Q23.Good w := good_of_mem_halfDisk hhd
        have hli_w : g w s01 + g w s0 * Mono.logHalf + bwC0 = -complexLi2 w := by
          rw [hli, complexLi2_eq_li]
          exact Q23.gauge_integral hgood_w
        have hli_conj : (star (g w)) s01 + (star (g w)) s0 * conj Mono.logHalf + conj bwC0 =
            -conj (complexLi2 w) := by
          have := congrArg conj hli_w
          simpa [Pi.star_apply, map_add, map_mul, map_neg] using this
        have hlog0 : g w s0 + Mono.logHalf = Complex.log w := by
          simpa [s0] using hlog false
        have hlog0_conj : (star (g w)) s0 + conj Mono.logHalf = conj (Complex.log w) := by
          have := congrArg conj hlog0
          simpa [Pi.star_apply, map_add] using this
        have hlog1 : g w s1 + Mono.logHalf = Complex.log (1 - w) := by
          simpa [s1] using hlog true
        have hlog1_conj : (star (g w)) s1 + conj Mono.logHalf = conj (Complex.log (1 - w)) := by
          have := congrArg conj hlog1
          simpa [Pi.star_apply, map_add] using this
        rw [hli_w, hli_conj, hlog0, hlog0_conj, hlog1, hlog1_conj]
        have him_li : (complexLi2 w - conj (complexLi2 w)) = 2 * Complex.I * ((complexLi2 w).im : ℂ) := by
          rw [Complex.sub_conj]; push_cast; ring
        have hre_log : (Complex.log (w : ℂ) + conj (Complex.log (w : ℂ))) / 2 = (Real.log ‖(w : ℂ)‖ : ℂ) := by
          rw [Complex.add_conj, Complex.log_re]; push_cast; ring
        have him_log1 : Complex.log (1 - (w : ℂ)) - conj (Complex.log (1 - (w : ℂ))) =
            2 * Complex.I * (Complex.arg (1 - (w : ℂ)) : ℂ) := by
          rw [Complex.sub_conj, Complex.log_im]; push_cast; ring
        have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        rw [hre_log, him_log1]
        have hnum : - -complexLi2 w + -conj (complexLi2 w) +
            (Real.log ‖(w : ℂ)‖ : ℂ) * (2 * Complex.I * (Complex.arg (1 - (w : ℂ)) : ℂ)) =
            2 * Complex.I * ((blochWigner w : ℂ)) := by
          rw [blochWigner, Complex.ofReal_add, Complex.ofReal_mul]
          linear_combination him_li
        rw [hnum, mul_div_cancel_left₀ _ h2I]
    change MvPolynomial.aeval (bwPoint (g w, star (g w))) p = 0
    rw [hpt]
    exact hp w hhd
  -- Step 2: Triangular loop-translation induction.
  refine Mono.triangular bwRank sample (.refl Mono.base, .refl Mono.base) ?_ p hvanish
  rintro (⟨b, c⟩ | ⟨⟩)
  · -- Log coordinates: rank 1, translated by `Mono.around`.
    obtain ⟨ε, hε⟩ := Mono.around h12 b
    refine ⟨Mono.bar c tatePeriod, by cases c <;> simp [Mono.bar, tatePeriod_ne_zero], fun x =>
      ⟨Mono.post c x ε, ?_, ?_⟩⟩
    · have hdiff : ∀ (a d : Bool),
          sample (Mono.post c x ε) (.inl (a, d)) - sample x (.inl (a, d)) =
            if d = c then Mono.bar c ((Mono.hol 2 ε - 1 : Mono.Book 2) [a]) else 0 := by
        intro a d
        cases c <;> cases d <;>
          simp [sample, Mono.post, bwPoint, Mono.atLog, Mono.bar, Mono.single_diff]
        rw [← map_sub, Mono.single_diff]
        simp
      rw [add_comm, ← sub_eq_iff_eq_add, hdiff, hε, ite_eq_left rfl, ite_eq_left rfl]
    · rintro (⟨a, d⟩ | ⟨⟩) hne hle
      · have hdiff : sample (Mono.post c x ε) (.inl (a, d)) - sample x (.inl (a, d)) =
            if d = c then Mono.bar c ((Mono.hol 2 ε - 1 : Mono.Book 2) [a]) else 0 := by
          cases c <;> cases d <;>
            simp [sample, Mono.post, bwPoint, Mono.atLog, Mono.bar, Mono.single_diff]
          rw [← map_sub, Mono.single_diff]
          simp
        rw [← sub_eq_zero, hdiff, hε]
        by_cases hd : d = c
        · subst d
          have hab : a ≠ b := by rintro rfl; exact hne rfl
          cases c <;> simp [hab, Mono.bar]
        · rw [ite_eq_right hd]
      · simp [bwRank] at hle
  · -- Bloch–Wigner coordinate: rank 2, translated by the commutator loop `Mono.nested 1`.
    obtain ⟨ε, hε_ord, hε_ne⟩ := Mono.nested (L := 2) 1 (by decide)
    have hε_one (a : Bool) : (Mono.hol 2 ε - 1 : Mono.Book 2) [a] = 0 :=
      hε_ord [a] (by simp)
    have hε_hol_one (a : Bool) : (Mono.hol 2 ε : Mono.Book 2) [a] = 0 := by
      have h1 := hε_one a
      rw [Series.sub_apply, Series.one_apply] at h1
      simpa using h1
    have hε_ft_ne : (Mono.hol 2 ε : Mono.Book 2) [false, true] ≠ 0 := by
      have hsh := holonomy_shuffle (poleForm standard) ε
      have hsum := hsh.shuffle [false] [true]
      simp only [shuffleSum_cons_cons, shuffleSum_nil_left, shuffleSum_nil_right] at hsum
      have hfin (l : List Bool) (hl : l.length ≤ 2) :
          (Mono.hol 2 ε : Mono.Book 2) l = poleHolonomy standard .top ε l :=
        Atlas.pole_finite standard ε hl
      rw [← hfin [false] (by simp), ← hfin [true] (by simp),
        ← hfin [false, true] (by simp), ← hfin [true, false] (by simp)] at hsum
      rw [hε_hol_one false, hε_hol_one true, mul_zero] at hsum
      have htf : (Mono.hol 2 ε : Mono.Book 2) [true, false] ≠ 0 := by
        intro h0
        apply hε_ne
        rw [List.replicate_one, Series.sub_apply, Series.one_apply, h0]
        simp
      intro h0
      rw [h0, zero_add] at hsum
      exact htf hsum
    let cMove : ℂ := -((Mono.hol 2 ε : Mono.Book 2) [false, true]) / (2 * Complex.I)
    have hcMove : cMove ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hε_ft_ne) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    refine ⟨cMove, hcMove, fun x => ⟨Mono.post false x ε, ?_, ?_⟩⟩
    · have hs_one (a : Bool) :
          Mono.input 2 (x.1.trans ε) (Mono.one h12 a) = Mono.input 2 x.1 (Mono.one h12 a) :=
        sub_eq_zero.mp ((Mono.single_diff h12 x.1 ε a).trans (hε_one a))
      have hs01 : Mono.input 2 (x.1.trans ε) s01 =
          Mono.input 2 x.1 s01 + (Mono.hol 2 ε : Mono.Book 2) [false, true] := by
        change (Mono.hol 2 (x.1.trans ε) : Mono.Book 2) [false, true] =
          (Mono.hol 2 x.1 : Mono.Book 2) [false, true] + (Mono.hol 2 ε : Mono.Book 2) [false, true]
        rw [Mono.hol_trans, Series.mul_apply _ _ (by simp), Series.sum_splits_cons,
          Series.sum_splits_cons]
        have haug1 : (Mono.hol 2 ε : Mono.Book 2) [] = 1 := by
          rw [← Series.aug_apply]; exact Mono.aug_hol (L := 2) ε
        have haug2 : (Mono.hol 2 x.1 : Mono.Book 2) [] = 1 := by
          rw [← Series.aug_apply]; exact Mono.aug_hol (L := 2) x.1
        simp [haug1, haug2, hε_hol_one false, add_comm]
      simp only [sample, Mono.post, Bool.false_eq_true, ↓reduceIte, bwPoint, bwModel,
        hs_one, s0, s1, hs01, cMove]
      ring
    · rintro (⟨a, d⟩ | ⟨⟩) hne _
      · have hs_one : Mono.input 2 (x.1.trans ε) (Mono.one h12 a) =
            Mono.input 2 x.1 (Mono.one h12 a) :=
          sub_eq_zero.mp ((Mono.single_diff h12 x.1 ε a).trans (hε_one a))
        cases d <;> simp [sample, Mono.post, bwPoint, Mono.atLog, hs_one]
      · exact (hne rfl).elim

/-- The Bloch–Wigner function evaluated at each infinite place on `disk E`. -/
private def archBW (E : Type) [Field E] (z : Arch E) (w : InfinitePlace E) : ℂ :=
  (blochWigner (z w) : ℂ)

private lemma archBW_continuousOn (E : Type) [Field E] [NumberField E] :
    ContinuousOn (archBW E) (disk E) := by
  rw [continuousOn_pi]
  intro w
  exact blochWigner_continuousOn_halfDisk.comp (continuous_apply w).continuousOn (fun _ hz => hz w)

private def bwGridIndex (E : Type) [Field E] :
    GridIdx E (InfinitePlace E) → InfinitePlace E × BWIdx
  | .inl (b, c, w) => (w, .inl (b, c))
  | .inr w => (w, .inr ())

private lemma archBW_grid_indep (E : Type) [Field E] [NumberField E] :
    AlgebraicIndependent ℂ (fun i (z : disk E) => grid (archBW E) z.val i) := by
  rw [algebraicIndependent_iff]
  intro p hp
  apply MvPolynomial.funext
  intro y
  let x (w : InfinitePlace E) (i : BWIdx) : ℂ :=
    match i with
    | .inl (b, c) => y (.inl (b, c, w))
    | .inr () => y (.inr w)
  have he : y = fun i => x (bwGridIndex E i).1 (bwGridIndex E i).2 := by
    funext i
    cases i <;> rfl
  rw [map_zero, ← MvPolynomial.aeval_eq_eval, he]
  apply product_grid halfDisk bwRecord bw_indep_halfDisk
  intro z hz
  let B := MvPolynomial.aeval (R := ℂ) (fun i (t : disk E) => grid (archBW E) t.val i)
  let f : (disk E → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom _ _ ⟨z, hz⟩
  convert show (f.comp B) p = 0 by rw [AlgHom.comp_apply, show B p = 0 from hp, map_zero] using 2
  ext i
  rw [AlgHom.comp_apply]
  simp only [B, MvPolynomial.aeval_X]
  cases i <;> rfl

end BlochWignerIndependence

/-! ## Section 4: Assembly of `TotallyComplexBlochSpan` from `ArithmeticInterpolation` -/

theorem totallyComplexBlochSpan_of_arith (arith : ArithmeticInterpolation) :
    TotallyComplexBlochSpan := by
  classical
  intro E _ _ _
  -- Reduce to showing every `ℂ`-linear functional vanishing on `Set.range (bwVecC E)` is zero.
  rw [eq_top_iff]
  intro v _
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
    (Submodule.span ℂ (Set.range (bwVecC E))) v).mp ?_
  intro φ hφ
  let c : InfinitePlace E → ℂ := fun w => φ (Pi.single w 1)
  have hφ_eq (r : InfinitePlace E → ℂ) : φ r = ∑ w : InfinitePlace E, c w * r w := by
    conv_lhs => rw [← Finset.univ_sum_single r]
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsing : Pi.single w (r w) = r w • Pi.single w (1 : ℂ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hsing, map_smul, smul_eq_mul, mul_comm]
  have hc_vanish (b : BlochCycle E) :
      ∑ w : InfinitePlace E, c w * (bwPre w.embedding b.1 : ℂ) = 0 := by
    have hmem : bwVecC E (Submodule.Quotient.mk b) ∈ Submodule.span ℂ (Set.range (bwVecC E)) :=
      Submodule.subset_span ⟨Submodule.Quotient.mk b, rfl⟩
    have h0 := (Submodule.mem_dualAnnihilator _).mp hφ _ hmem
    rw [hφ_eq] at h0
    simpa [bwVecC] using h0
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace E))
  obtain ⟨I, xRat, hxDet, hxSpan⟩ := kummerLog_exists w₀.embedding
  let x : Additive Eˣ →+ (I →₀ ℂ) :=
    (Finsupp.mapRange.addMonoidHom (Rat.castHom ℂ)).comp xRat
  have hx_apply (u : Additive Eˣ) :
      x u = Finsupp.mapRange (Rat.cast : ℚ → ℂ) Rat.cast_zero (xRat u) := rfl
  have hx_span : Submodule.span ℂ (Set.range x) = ⊤ := hxSpan
  obtain ⟨B, hB⟩ := exists_bilinear_of_vanish_blochCycle I xRat hxDet c hc_vanish
  let p : ((I →₀ ℂ) × (I →₀ ℂ)) × (InfinitePlace E → ℂ) → ℂ :=
    fun t => B t.1.1 t.1.2 - ∑ w : InfinitePlace E, c w * t.2 w
  have hp_deg : DegreeLE 2 p := by
    let V := I →₀ ℂ
    have h1 : DegreeLE (1 + 1) (fun t : (V × V) × (InfinitePlace E → ℂ) => B t.1.1 t.1.2) :=
      DegreeLE.bilinear B
        ((DegreeLE.fst (V := V) (W := V)).pre (DegreeLE.fst (V := V × V) (W := InfinitePlace E → ℂ)))
        ((DegreeLE.snd (V := V) (W := V)).pre (DegreeLE.fst (V := V × V) (W := InfinitePlace E → ℂ)))
    have h2 : DegreeLE 2 (fun t : (V × V) × (InfinitePlace E → ℂ) =>
        ∑ w : InfinitePlace E, c w * t.2 w) :=
      (DegreeLE.sum fun w _ =>
        ((DegreeLE.proj (M := fun _ : InfinitePlace E => ℂ) w).pre
          (DegreeLE.snd (V := V × V) (W := InfinitePlace E → ℂ))).const_smul (c w)).mono (by decide)
    exact h1.sub h2
  have hp_deg1 (a : I →₀ ℂ) (r : InfinitePlace E → ℂ) :
      DegreeLE 1 (fun b : I →₀ ℂ => p ((a, b), r)) :=
    (DegreeLE.linear (B a)).sub (DegreeLE.const (∑ w : InfinitePlace E, c w * r w))
  have hp_zero : ∀ t, p t = 0 := by
    refine arith x hx_span (disk E) disk_open ?_ (archBW E)
      (archBW_continuousOn E) (archBW_grid_indep E) 2 p hp_deg hp_deg1 ?_
    · intro z hz w
      obtain ⟨hne, hlt⟩ := half_norm (hz w)
      exact ⟨hne, fun h1 => by simp [h1] at hlt⟩
    · intro a b hab _
      dsimp only [p]
      rw [hx_apply, hx_apply, hB a b hab, sub_eq_zero]
      rfl
  have hc_zero (w : InfinitePlace E) : c w = 0 := by
    have h0 := hp_zero ((0, 0), Pi.single w 1)
    simp only [p, map_zero, zero_sub, neg_eq_zero] at h0
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)] at h0
    · simpa using h0
    · intro w' _ hne
      simp [Pi.single_eq_of_ne hne]
  rw [hφ_eq]
  simp [hc_zero]

/-- Main theorem of this file: Bloch–Wigner volume vectors span `InfinitePlace E → ℂ` over `ℂ`
for every totally complex number field `E`. -/
theorem totallyComplexBlochSpan : Ramakrishnan.BorelSurge.TotallyComplexBlochSpan :=
  totallyComplexBlochSpan_of_arith upstream_arith_interp


end Ramakrishnan.BorelSurge
