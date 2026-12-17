module

public import DegreeThree.RamakrishnanStatement
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Wedge Algebra, Five-Term Relations, and Logarithm Matrix Decomposition

Pure Mathlib + `RamakrishnanStatement` development proving:
1. `oneWedgeNegTwo_injective`
2. `orbit3` and `wedgeTerm_orbit3`
3. `fiveTermElem_mem_blochCycle`
4. `LogMatrixDecomp` and `exists_log_matrix_decomp`
5. `regulatorVal` and `nyWedge_eq_oneWedgeNegTwo`
6. `exists_real_log_matrix_decomp` and `regulatorVal_real_eq`
-/

@[expose] public section

noncomputable section

open scoped TensorProduct Matrix BigOperators

namespace Ramakrishnan

/-! ## Section 1: Injectivity of `oneWedgeNegTwo` -/

theorem oneWedgeNegTwo_injective : Function.Injective oneWedgeNegTwo := by
  have hinj : Function.Injective (Algebra.linearMap ℚ ℂ) := RingHom.injective (algebraMap ℚ ℂ)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr hinj)
  have hπ_rat : ∀ r : ℚ, π (r : ℂ) = r := fun r => by
    have := LinearMap.congr_fun hπ r
    simpa using this
  have hπ1 : π (1 : ℂ) = 1 := by
    simpa using hπ_rat 1
  -- Bilinear map `(a, b) ↦ (π a : ℂ) * b - (π b : ℂ) * a`
  let Φ : ℂ →ₗ[ℚ] ℂ →ₗ[ℚ] ℂ :=
    { toFun := fun a =>
        { toFun := fun b => (π a : ℂ) * b - (π b : ℂ) * a
          map_add' := fun b₁ b₂ => by
            simp only [map_add, Rat.cast_add]
            ring
          map_smul' := fun r b => by
            simp only [RingHom.id_apply]
            rw [map_smul, smul_eq_mul, Rat.smul_def, Rat.smul_def, Rat.cast_mul]
            ring }
      map_add' := fun a₁ a₂ => by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Rat.cast_add]
        ring
      map_smul' := fun r a => by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [map_smul, smul_eq_mul, Rat.smul_def, Rat.smul_def, Rat.cast_mul]
        ring }
  let ψ : TensorProduct ℚ ℂ ℂ →ₗ[ℚ] ℂ := TensorProduct.lift Φ
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h0 : ψ (oneWedgeNegTwo (Submodule.Quotient.mk q)) = 0 := by
    rw [LinearMap.mem_ker.mp hx, map_zero]
  have hval : ψ (oneWedgeNegTwo (Submodule.Quotient.mk q)) = -4 * (q - (π q : ℂ)) := by
    change ψ (wedgeQ 1 (-2 * q)) = _
    simp only [wedgeQ, map_sub, ψ, TensorProduct.lift.tmul, Φ, LinearMap.coe_mk, AddHom.coe_mk,
      hπ1, Rat.cast_one, one_mul, mul_one]
    have hπneg2 : π (-2 * q) = -2 * π q := by
      have hq : (-2 : ℂ) * q = (-2 : ℚ) • q := by
        rw [Rat.smul_def]
        norm_num
      rw [hq, map_smul, smul_eq_mul]
    rw [hπneg2]
    push_cast
    ring
  rw [hval] at h0
  have hqeq : q = (π q : ℂ) := by
    have : q - (π q : ℂ) = 0 := by
      apply (mul_eq_zero.mp h0).resolve_left
      norm_num
    exact sub_eq_zero.mp this
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨π q, hqeq.symm⟩

/-! ## Section 2: `unitTensor` algebra, `orbit3`, and `wedgeTerm_orbit3` -/

lemma unitTensor_one {K : Type*} [Field K] : unitTensor (1 : Kˣ) = 0 := by
  simp [unitTensor]

lemma unitTensor_mul {K : Type*} [Field K] (u v : Kˣ) :
    unitTensor (u * v) = unitTensor u + unitTensor v := by
  simp only [unitTensor, ofMul_mul, TensorProduct.tmul_add]

lemma unitTensor_inv {K : Type*} [Field K] (u : Kˣ) :
    unitTensor u⁻¹ = -unitTensor u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← unitTensor_mul, inv_mul_cancel, unitTensor_one]

lemma unitTensor_div {K : Type*} [Field K] (u v : Kˣ) :
    unitTensor (u / v) = unitTensor u - unitTensor v := by
  rw [div_eq_mul_inv, unitTensor_mul, unitTensor_inv, sub_eq_add_neg]

lemma unitTensor_neg_one {K : Type*} [Field K] : unitTensor (-1 : Kˣ) = 0 := by
  have h2 : (2 : ℚ) • unitTensor (-1 : Kˣ) = 0 := by
    rw [two_smul, ← unitTensor_mul]
    have : (-1 : Kˣ) * (-1 : Kˣ) = 1 := by ext; simp
    rw [this, unitTensor_one]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma unitTensor_neg {K : Type*} [Field K] (u : Kˣ) : unitTensor (-u) = unitTensor u := by
  have h : -u = (-1 : Kˣ) * u := by ext; simp
  rw [h, unitTensor_mul, unitTensor_neg_one, zero_add]

lemma unitTensor_mk0_congr {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a = b) : unitTensor (Units.mk0 a ha) = unitTensor (Units.mk0 b hb) := by
  subst hab; rfl

lemma unitTensor_mk0_mul {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    unitTensor (Units.mk0 (a * b) (mul_ne_zero ha hb)) =
      unitTensor (Units.mk0 a ha) + unitTensor (Units.mk0 b hb) := by
  rw [← unitTensor_mul]
  congr 1
  ext
  simp

lemma unitTensor_mk0_div {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    unitTensor (Units.mk0 (a / b) (div_ne_zero ha hb)) =
      unitTensor (Units.mk0 a ha) - unitTensor (Units.mk0 b hb) := by
  rw [← unitTensor_div]
  congr 1
  ext
  simp

lemma unitTensor_mk0_inv {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    unitTensor (Units.mk0 a⁻¹ (inv_ne_zero ha)) = -unitTensor (Units.mk0 a ha) := by
  rw [← unitTensor_inv]
  congr 1
  ext
  simp

lemma unitTensor_mk0_neg {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    unitTensor (Units.mk0 (-a) (neg_ne_zero.mpr ha)) = unitTensor (Units.mk0 a ha) := by
  rw [← unitTensor_neg]
  congr 1
  ext
  simp

/-- The 3-cycle orbit of `z ∈ K \ {0, 1}` under `z ↦ 1 - z⁻¹ ↦ (1 - z)⁻¹`. -/
def orbit3 {K : Type*} [Field K] (z : Punc K) : Fin 3 → Punc K
  | ⟨0, _⟩ => z
  | ⟨1, _⟩ =>
    ⟨1 - z.1⁻¹,
      sub_ne_zero.mpr fun h => z.2.2 (inv_eq_one.mp h.symm),
      fun h => z.2.1 (inv_eq_zero.mp (sub_eq_self.mp h))⟩
  | ⟨2, _⟩ =>
    ⟨(1 - z.1)⁻¹,
      inv_ne_zero (sub_ne_zero.mpr z.2.2.symm),
      fun h => z.2.1 (sub_eq_self.mp (inv_eq_one.mp h))⟩

theorem wedgeTerm_orbit3 {K : Type*} [Field K] (z : Punc K) (c : Fin 3) :
    wedgeTerm (orbit3 z c) = wedgeTerm z := by
  have hz0 : z.1 ≠ 0 := z.2.1
  have hz1 : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  fin_cases c
  · rfl
  · -- c = 1: w = 1 - z⁻¹, 1 - w = z⁻¹
    simp only [orbit3, wedgeTerm]
    have hw : (1 - z.1⁻¹ : K) = -(1 - z.1) / z.1 := by field_simp; ring
    have h1w : (1 - (1 - z.1⁻¹) : K) = z.1⁻¹ := by ring
    rw [unitTensor_mk0_congr _ (div_ne_zero (neg_ne_zero.mpr hz1) hz0) hw,
        unitTensor_mk0_div (neg_ne_zero.mpr hz1) hz0, unitTensor_mk0_neg hz1,
        unitTensor_mk0_congr _ (inv_ne_zero hz0) h1w, unitTensor_mk0_inv hz0]
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_neg, TensorProduct.neg_tmul,
      TensorProduct.tmul_sub]
    abel
  · -- c = 2: w = (1 - z)⁻¹, 1 - w = -z / (1 - z)
    simp only [orbit3, wedgeTerm]
    have h1w : (1 - (1 - z.1)⁻¹ : K) = -z.1 / (1 - z.1) := by field_simp; ring
    rw [unitTensor_mk0_inv hz1,
        unitTensor_mk0_congr _ (div_ne_zero (neg_ne_zero.mpr hz0) hz1) h1w,
        unitTensor_mk0_div (neg_ne_zero.mpr hz0) hz1, unitTensor_mk0_neg hz0]
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_neg, TensorProduct.neg_tmul,
      TensorProduct.tmul_sub]
    abel

/-! ## Section 3: Five-term relation lies in `BlochCycle K` -/

theorem fiveTermElem_mem_blochCycle {K : Type*} [Field K] (x y : Punc K) (hxy : x.1 ≠ y.1) :
    fiveTermElem x y hxy ∈ BlochCycle K := by
  rw [BlochCycle, LinearMap.mem_ker]
  simp only [fiveTermElem, wedgeMap, map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  have hx0 : x.1 ≠ 0 := x.2.1
  have hy0 : y.1 ≠ 0 := y.2.1
  have h1x : 1 - x.1 ≠ 0 := sub_ne_zero.mpr x.2.2.symm
  have h1y : 1 - y.1 ≠ 0 := sub_ne_zero.mpr y.2.2.symm
  have hxy0 : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr hxy
  -- Rewrite each of the 5 terms in the 5 generators x, y, 1-x, 1-y, x-y
  have h_div : wedgeTerm (puncDiv hxy) =
      let a := unitTensor (Units.mk0 x.1 hx0)
      let b := unitTensor (Units.mk0 y.1 hy0)
      let e := unitTensor (Units.mk0 (x.1 - y.1) hxy0)
      (b - a) ⊗ₜ[ℚ] (e - a) - (e - a) ⊗ₜ[ℚ] (b - a) := by
    simp only [wedgeTerm, puncDiv]
    have h1 : (1 - y.1 / x.1 : K) = (x.1 - y.1) / x.1 := by field_simp
    rw [unitTensor_mk0_div hy0 hx0,
        unitTensor_mk0_congr _ (div_ne_zero hxy0 hx0) h1,
        unitTensor_mk0_div hxy0 hx0]
  have h_inv : wedgeTerm (puncInvSubDiv hxy) =
      let a := unitTensor (Units.mk0 x.1 hx0)
      let b := unitTensor (Units.mk0 y.1 hy0)
      let c := unitTensor (Units.mk0 (1 - x.1) h1x)
      let d := unitTensor (Units.mk0 (1 - y.1) h1y)
      let e := unitTensor (Units.mk0 (x.1 - y.1) hxy0)
      (c + b - (d + a)) ⊗ₜ[ℚ] (e - (a + d)) - (e - (a + d)) ⊗ₜ[ℚ] (c + b - (d + a)) := by
    simp only [wedgeTerm, puncInvSubDiv]
    have hy1 : y.1 - 1 ≠ 0 := sub_ne_zero.mpr y.2.2
    have h1yi : (1 - y.1⁻¹ : K) ≠ 0 := sub_ne_zero.mpr fun h => y.2.2 (inv_eq_one.mp h.symm)
    have hu : ((1 - x.1⁻¹) / (1 - y.1⁻¹) : K) = ((1 - x.1) * y.1) / ((1 - y.1) * x.1) := by
      field_simp
      ring
    have hv : (1 - (1 - x.1⁻¹) / (1 - y.1⁻¹) : K) = (x.1 - y.1) / (x.1 * (1 - y.1)) := by
      field_simp
      ring
    rw [unitTensor_mk0_congr _ (div_ne_zero (mul_ne_zero h1x hy0) (mul_ne_zero h1y hx0)) hu,
        unitTensor_mk0_div (mul_ne_zero h1x hy0) (mul_ne_zero h1y hx0),
        unitTensor_mk0_mul h1x hy0, unitTensor_mk0_mul h1y hx0,
        unitTensor_mk0_congr _ (div_ne_zero hxy0 (mul_ne_zero hx0 h1y)) hv,
        unitTensor_mk0_div hxy0 (mul_ne_zero hx0 h1y), unitTensor_mk0_mul hx0 h1y]
  have h_oneSub : wedgeTerm (puncOneSubDiv hxy) =
      let c := unitTensor (Units.mk0 (1 - x.1) h1x)
      let d := unitTensor (Units.mk0 (1 - y.1) h1y)
      let e := unitTensor (Units.mk0 (x.1 - y.1) hxy0)
      (c - d) ⊗ₜ[ℚ] (e - d) - (e - d) ⊗ₜ[ℚ] (c - d) := by
    simp only [wedgeTerm, puncOneSubDiv]
    have h1 : (1 - (1 - x.1) / (1 - y.1) : K) = (x.1 - y.1) / (1 - y.1) := by field_simp; ring
    rw [unitTensor_mk0_div h1x h1y,
        unitTensor_mk0_congr _ (div_ne_zero hxy0 h1y) h1,
        unitTensor_mk0_div hxy0 h1y]
  rw [h_div, h_inv, h_oneSub]
  simp only [wedgeTerm, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-! ## Section 4: `LogMatrixDecomp` and `exists_log_matrix_decomp` -/

/-- Matrix decomposition of the logarithms `log s(z_i)` and `log(1 - s(z_i))`
of a zero-wedge cycle into a `ℚ`-basis of the multiplicative span. -/
structure LogMatrixDecomp {K : Type*} [Field K] {m : ℕ} (s : K →+* ℂ) (z : Fin m → Punc K)
    (n : Fin m → ℚ) where
  r : ℕ
  A : Matrix (Fin m) (Fin r) ℚ
  B : Matrix (Fin m) (Fin r) ℚ
  L : Fin r → ℂ
  rSh : Fin m → ℚ
  bSh : Fin m → ℚ
  P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ
  R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ
  symm : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A
  proj_idem : P_K * P_K = P_K
  proj_ker : P_K * Matrix.fromRows A B = 0
  proj_compl : (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) - P_K = Matrix.fromRows A B * R_W
  log_z : ∀ i, Complex.log (s (z i).1) =
    (A.map (algebraMap ℚ ℂ) *ᵥ L) i + (2 * Real.pi * Complex.I) * (rSh i : ℂ)
  log_one_sub : ∀ i, Complex.log (1 - s (z i).1) =
    (B.map (algebraMap ℚ ℂ) *ᵥ L) i + (2 * Real.pi * Complex.I) * (bSh i : ℂ)

/-- Lift an `AddMonoidHom` from `Additive Kˣ` into a `ℚ`-vector space `M`
to a `ℚ`-linear map from `ℚ ⊗[ℤ] Additive Kˣ` into `M`. -/
private def liftUnitTensor {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Additive Kˣ →+ M) : TensorProduct ℤ ℚ (Additive Kˣ) →ₗ[ℚ] M :=
  let bil : ℚ →ₗ[ℤ] Additive Kˣ →ₗ[ℤ] M :=
    { toFun := fun q =>
        { toFun := fun w => q • f w
          map_add' := fun w₁ w₂ => by rw [map_add, smul_add]
          map_smul' := fun k w => by
            simp only [RingHom.id_apply, map_zsmul]
            rw [smul_comm] }
      map_add' := fun q₁ q₂ => by
        ext w
        simp [add_smul]
      map_smul' := fun k q => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          zsmul_eq_mul, mul_smul]
        exact Int.cast_smul_eq_zsmul ℚ k (q • f w) }
  let g : TensorProduct ℤ ℚ (Additive Kˣ) →ₗ[ℤ] M := TensorProduct.lift bil
  { toFun := g
    map_add' := g.map_add
    map_smul' := fun r x => by
      simp only [RingHom.id_apply]
      refine TensorProduct.inductionOn x ?_ ?_
      · intro q w
        change TensorProduct.lift bil ((r * q) ⊗ₜ[ℤ] w) = r • TensorProduct.lift bil (q ⊗ₜ[ℤ] w)
        rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        change (r * q) • f w = r • (q • f w)
        rw [mul_smul]
      · intro x y hx hy
        rw [smul_add, map_add, map_add, smul_add, hx, hy] }

private lemma liftUnitTensor_unitTensor {K : Type*} [Field K] {M : Type*}
    [AddCommGroup M] [Module ℚ M] (f : Additive Kˣ →+ M) (u : Kˣ) :
    liftUnitTensor f (unitTensor u) = f (Additive.ofMul u) := by
  change (1 : ℚ) • f (Additive.ofMul u) = _
  rw [one_smul]

/-- Common combinatorial core: given `z` and `n` with zero wedge, produce `r`, `W`, basis `e`,
matrices `A`, `B`, `P_K`, `R_W`, and the structural identities independent of the log map. -/
private theorem exists_matrix_core {K : Type*} [Field K] {m : ℕ}
    (z : Fin m → Punc K) (n : Fin m → ℚ)
    (hw : ∑ i, n i • wedgeTerm (z i) = 0) :
    ∃ (r : ℕ)
      (e : Fin r → TensorProduct ℤ ℚ (Additive Kˣ))
      (A B : Matrix (Fin m) (Fin r) ℚ)
      (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
      (R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ),
      (∀ i, unitTensor (Units.mk0 (z i).1 (z i).2.1) = ∑ j, A i j • e j) ∧
      (∀ i, unitTensor (Units.mk0 (1 - (z i).1) (sub_ne_zero.mpr (z i).2.2.symm)) =
        ∑ j, B i j • e j) ∧
      Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A ∧
      P_K * P_K = P_K ∧
      P_K * Matrix.fromRows A B = 0 ∧
      (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) - P_K = Matrix.fromRows A B * R_W := by
  let V := TensorProduct ℤ ℚ (Additive Kˣ)
  let u : Fin m → V := fun i => unitTensor (Units.mk0 (z i).1 (z i).2.1)
  let v : Fin m → V := fun i =>
    unitTensor (Units.mk0 (1 - (z i).1) (sub_ne_zero.mpr (z i).2.2.symm))
  let uv : Fin m ⊕ Fin m → V := Sum.elim u v
  let W : Submodule ℚ V := Submodule.span ℚ (Set.range uv)
  have : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range uv)
  let r : ℕ := Module.finrank ℚ W
  let bW : Module.Basis (Fin r) ℚ W := Module.finBasis ℚ W
  have huW : ∀ i, u i ∈ W := fun i => Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hvW : ∀ i, v i ∈ W := fun i => Submodule.subset_span ⟨Sum.inr i, rfl⟩
  let A : Matrix (Fin m) (Fin r) ℚ := fun i j => bW.repr ⟨u i, huW i⟩ j
  let B : Matrix (Fin m) (Fin r) ℚ := fun i j => bW.repr ⟨v i, hvW i⟩ j
  have hu_eq : ∀ i, u i = ∑ j, A i j • (bW j : V) := fun i => by
    have hval := congr_arg Subtype.val (bW.sum_repr ⟨u i, huW i⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    exact hval.symm
  have hv_eq : ∀ i, v i = ∑ j, B i j • (bW j : V) := fun i => by
    have hval := congr_arg Subtype.val (bW.sum_repr ⟨v i, hvW i⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    exact hval.symm
  -- Extend `bW.repr : W →ₗ[ℚ] (Fin r →₀ ℚ)` to `φ : V →ₗ[ℚ] (Fin r →₀ ℚ)`
  obtain ⟨πW, hπW⟩ := LinearMap.exists_leftInverse_of_injective W.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let φ : V →ₗ[ℚ] (Fin r →₀ ℚ) := bW.repr.toLinearMap.comp πW
  have hφW : ∀ w : W, φ (w : V) = bW.repr w := fun w => by
    change bW.repr (πW (W.subtype w)) = bW.repr w
    have := LinearMap.congr_fun hπW w
    simpa using congr_arg bW.repr this
  have hφu : ∀ i j, φ (u i) j = A i j := fun i j => by
    exact congr_arg (fun f => f j) (hφW ⟨u i, huW i⟩)
  have hφv : ∀ i j, φ (v i) j = B i j := fun i j => by
    exact congr_arg (fun f => f j) (hφW ⟨v i, hvW i⟩)
  -- Prove symmetry `Aᵀ * diagonal n * B = Bᵀ * diagonal n * A`
  have hsymm : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A := by
    ext j k
    let bil : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
      { toFun := fun x =>
          { toFun := fun y => φ x j * φ y k
            map_add' := fun y₁ y₂ => by
              rw [map_add, Finsupp.coe_add, Pi.add_apply, mul_add]
            map_smul' := fun c y => by
              rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
                smul_eq_mul]
              ring }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext
          intro y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [map_add, Finsupp.coe_add, Pi.add_apply, add_mul]
        map_smul' := fun c x => by
          apply LinearMap.ext
          intro y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          ring }
    have h0 : TensorProduct.lift bil (∑ i, n i • wedgeTerm (z i)) = 0 := by
      rw [hw, map_zero]
    rw [map_sum] at h0
    have hterm : ∀ i, TensorProduct.lift bil (n i • wedgeTerm (z i)) =
        A i j * n i * B i k - B i j * n i * A i k := fun i => by
      simp only [wedgeTerm, map_smul, map_sub, TensorProduct.lift.tmul, bil,
        LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      change n i * (φ (u i) j * φ (v i) k - φ (v i) j * φ (u i) k) = _
      simp only [hφu, hφv]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib] at h0
    have heq := sub_eq_zero.mp h0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc] using heq
  -- Construct `R_W` with `R_W * fromRows A B = 1`
  let C : Matrix (Fin m ⊕ Fin m) (Fin r) ℚ := Matrix.fromRows A B
  have hCT_surj : Function.Surjective Cᵀ.mulVecLin := by
    intro y
    let w : W := bW.repr.symm (Finsupp.equivFunOnFinite.symm y)
    have hw_mem : (w : V) ∈ Submodule.span ℚ (Set.range uv) := w.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_mem
    obtain ⟨c, hc⟩ := hw_mem
    refine ⟨fun a => c a, ?_⟩
    ext j
    have hsum : w = ∑ a : Fin m ⊕ Fin m, c a • (⟨uv a, Submodule.subset_span ⟨a, rfl⟩⟩ : W) := by
      apply Subtype.ext
      rw [← hc, Finsupp.sum_fintype _ _ (by intro; simp)]
      simp
    have hrepr := congr_arg (fun t => bW.repr t j) hsum
    simp only [w, LinearEquiv.apply_symm_apply, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
    change y j = _ at hrepr
    rw [hrepr]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases a with
    | inl i => exact mul_comm _ _
    | inr i => exact mul_comm _ _
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective Cᵀ.mulVecLin
    (LinearMap.range_eq_top.mpr hCT_surj)
  let R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ := (LinearMap.toMatrix' S)ᵀ
  have hRC : R_W * C = 1 := by
    have h1 : Cᵀ * LinearMap.toMatrix' S = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      exact hS
    have h2 := congr_arg Matrix.transpose h1
    simpa [R_W, Matrix.transpose_mul, Matrix.transpose_transpose] using h2
  let P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ := 1 - C * R_W
  refine ⟨r, fun j => (bW j : V), A, B, P_K, R_W, hu_eq, hv_eq, hsymm, ?_, ?_, ?_⟩
  · -- proj_idem
    change (1 - C * R_W) * (1 - C * R_W) = 1 - C * R_W
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc C R_W (C * R_W), ← Matrix.mul_assoc R_W C R_W, hRC, Matrix.one_mul R_W,
      sub_self, sub_zero, Matrix.one_mul]
  · -- proj_ker
    change (1 - C * R_W) * C = 0
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hRC, Matrix.mul_one, sub_self]
  · -- proj_compl
    change 1 - (1 - C * R_W) = C * R_W
    abel

theorem exists_log_matrix_decomp {K : Type*} [Field K] {m : ℕ}
    (s : K →+* ℂ) (z : Fin m → Punc K) (n : Fin m → ℚ)
    (hw : ∑ i, n i • wedgeTerm (z i) = 0) :
    Nonempty (LogMatrixDecomp s z n) := by
  obtain ⟨r, e, A, B, P_K, R_W, hu_eq, hv_eq, hsymm, hidem, hker, hcompl⟩ :=
    exists_matrix_core z n hw
  let τ : ℂ := 2 * Real.pi * Complex.I
  let Sτ : Submodule ℚ ℂ := Submodule.span ℚ {τ}
  let logQ : Additive Kˣ →+ (ℂ ⧸ Sτ) :=
    { toFun := fun w => Submodule.Quotient.mk (Complex.log (s (Additive.toMul w : Kˣ).1))
      map_zero' := by
        simp [Complex.log_one]
      map_add' := fun w₁ w₂ => by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        have hu1 : s (Additive.toMul w₁ : Kˣ).1 ≠ 0 :=
          (Units.map s.toMonoidHom (Additive.toMul w₁)).ne_zero
        have hu2 : s (Additive.toMul w₂ : Kˣ).1 ≠ 0 :=
          (Units.map s.toMonoidHom (Additive.toMul w₂)).ne_zero
        have hexp : Complex.exp (Complex.log (s ((Additive.toMul w₁ : Kˣ) * (Additive.toMul w₂ : Kˣ)).1)) =
            Complex.exp (Complex.log (s (Additive.toMul w₁ : Kˣ).1) +
              Complex.log (s (Additive.toMul w₂ : Kˣ).1)) := by
          rw [Units.val_mul, map_mul, Complex.exp_add, Complex.exp_log (mul_ne_zero hu1 hu2),
            Complex.exp_log hu1, Complex.exp_log hu2]
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have hdiff :
            Complex.log (s ((Additive.toMul w₁ : Kˣ) * (Additive.toMul w₂ : Kˣ)).1) -
              (Complex.log (s (Additive.toMul w₁ : Kˣ).1) +
                Complex.log (s (Additive.toMul w₂ : Kˣ).1)) = (k : ℚ) • τ := by
          rw [hk, Rat.smul_def, Rat.cast_intCast]
          dsimp [τ]
          ring
        change Complex.log (s ((Additive.toMul w₁ : Kˣ) * (Additive.toMul w₂ : Kˣ)).1) -
          (Complex.log (s (Additive.toMul w₁ : Kˣ).1) +
            Complex.log (s (Additive.toMul w₂ : Kˣ).1)) ∈ Sτ
        rw [hdiff]
        exact Submodule.smul_mem Sτ (k : ℚ) (Submodule.subset_span (Set.mem_singleton τ)) }
  let Λ : TensorProduct ℤ ℚ (Additive Kˣ) →ₗ[ℚ] (ℂ ⧸ Sτ) := liftUnitTensor logQ
  let L : Fin r → ℂ := fun j => Quotient.out (Λ (e j))
  have hL : ∀ j, Submodule.Quotient.mk (L j) = Λ (e j) := fun j => Quotient.out_eq (Λ (e j))
  have hlog_z_ex : ∀ i, ∃ q : ℚ, Complex.log (s (z i).1) =
      (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (q : ℂ) := fun i => by
    have hq : Submodule.mkQ Sτ (Complex.log (s (z i).1)) =
        Submodule.mkQ Sτ ((A.map (algebraMap ℚ ℂ) *ᵥ L) i) := by
      have h1 : Submodule.mkQ Sτ (Complex.log (s (z i).1)) =
          Λ (unitTensor (Units.mk0 (z i).1 (z i).2.1)) := by
        rw [liftUnitTensor_unitTensor]
        rfl
      rw [h1, hu_eq i, map_sum]
      simp_rw [map_smul, ← hL]
      change ∑ j, A i j • Submodule.mkQ Sτ (L j) = Submodule.mkQ Sτ ((A.map (algebraMap ℚ ℂ) *ᵥ L) i)
      simp_rw [← map_smul, ← map_sum]
      congr 1
      simp [Matrix.mulVec, dotProduct, Algebra.smul_def]
    have hmem : Complex.log (s (z i).1) - (A.map (algebraMap ℚ ℂ) *ᵥ L) i ∈ Sτ :=
      (Submodule.Quotient.eq Sτ).mp hq
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨q, hqeq⟩ := hmem
    refine ⟨q, ?_⟩
    have hqeq' : (q : ℂ) * τ = Complex.log (s (z i).1) - (A.map (algebraMap ℚ ℂ) *ᵥ L) i := by
      simpa [Rat.smul_def] using hqeq
    linear_combination -hqeq'
  have hlog_1z_ex : ∀ i, ∃ q : ℚ, Complex.log (1 - s (z i).1) =
      (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (q : ℂ) := fun i => by
    have h1s : 1 - s (z i).1 = s (1 - (z i).1) := by rw [map_sub, map_one]
    have hq : Submodule.mkQ Sτ (Complex.log (1 - s (z i).1)) =
        Submodule.mkQ Sτ ((B.map (algebraMap ℚ ℂ) *ᵥ L) i) := by
      rw [h1s]
      have h1 : Submodule.mkQ Sτ (Complex.log (s (1 - (z i).1))) =
          Λ (unitTensor (Units.mk0 (1 - (z i).1) (sub_ne_zero.mpr (z i).2.2.symm))) := by
        rw [liftUnitTensor_unitTensor]
        rfl
      rw [h1, hv_eq i, map_sum]
      simp_rw [map_smul, ← hL]
      change ∑ j, B i j • Submodule.mkQ Sτ (L j) = Submodule.mkQ Sτ ((B.map (algebraMap ℚ ℂ) *ᵥ L) i)
      simp_rw [← map_smul, ← map_sum]
      congr 1
      simp [Matrix.mulVec, dotProduct, Algebra.smul_def]
    have hmem : Complex.log (1 - s (z i).1) - (B.map (algebraMap ℚ ℂ) *ᵥ L) i ∈ Sτ :=
      (Submodule.Quotient.eq Sτ).mp hq
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨q, hqeq⟩ := hmem
    refine ⟨q, ?_⟩
    have hqeq' : (q : ℂ) * τ = Complex.log (1 - s (z i).1) - (B.map (algebraMap ℚ ℂ) *ᵥ L) i := by
      simpa [Rat.smul_def] using hqeq
    linear_combination -hqeq'
  choose rSh hrSh using hlog_z_ex
  choose bSh hbSh using hlog_1z_ex
  exact ⟨{
    r := r
    A := A
    B := B
    L := L
    rSh := rSh
    bSh := bSh
    P_K := P_K
    R_W := R_W
    symm := hsymm
    proj_idem := hidem
    proj_ker := hker
    proj_compl := hcompl
    log_z := hrSh
    log_one_sub := hbSh
  }⟩

/-! ## Section 5: `regulatorVal` and `nyWedge_eq_oneWedgeNegTwo` -/

/-- Complex regulator representative associated with a `LogMatrixDecomp`. -/
def regulatorVal {K : Type*} [Field K] {m : ℕ} {s : K →+* ℂ} {z : Fin m → Punc K}
    {n : Fin m → ℚ} (d : LogMatrixDecomp s z n) : ℂ :=
  let τ : ℂ := 2 * Real.pi * Complex.I
  (∑ i, (n i : ℂ) * (complexRogers (s (z i).1) +
    (τ / 2) * ((d.bSh i : ℂ) * Complex.log (s (z i).1) -
               (d.rSh i : ℂ) * Complex.log (1 - s (z i).1)))) / τ ^ 2

private lemma wedgeQ_self_w (a : ℂ) : wedgeQ a a = 0 := sub_self _

private lemma wedgeQ_symm (a b : ℂ) : wedgeQ b a = -wedgeQ a b := by
  simp [wedgeQ]

private lemma wedgeQ_add_left_w (a₁ a₂ b : ℂ) :
    wedgeQ (a₁ + a₂) b = wedgeQ a₁ b + wedgeQ a₂ b := by
  simp only [wedgeQ, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

private lemma wedgeQ_add_right_w (a b₁ b₂ : ℂ) :
    wedgeQ a (b₁ + b₂) = wedgeQ a b₁ + wedgeQ a b₂ := by
  simp only [wedgeQ, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

private lemma wedgeQ_smul_left (q : ℚ) (a b : ℂ) :
    wedgeQ ((q : ℂ) * a) b = q • wedgeQ a b := by
  have h : (q : ℂ) * a = q • a := (Rat.smul_def q a).symm
  rw [h]
  simp [wedgeQ, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]

private lemma wedgeQ_smul_right (q : ℚ) (a b : ℂ) :
    wedgeQ a ((q : ℂ) * b) = q • wedgeQ a b := by
  have h : (q : ℂ) * b = q • b := (Rat.smul_def q b).symm
  rw [h]
  simp [wedgeQ, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]

private lemma wedgeQ_rat_rat (q₁ q₂ : ℚ) : wedgeQ (q₁ : ℂ) (q₂ : ℂ) = 0 := by
  have h1 : (q₁ : ℂ) = (q₁ : ℂ) * 1 := (mul_one _).symm
  have h2 : (q₂ : ℂ) = (q₂ : ℂ) * 1 := (mul_one _).symm
  rw [h1, h2, wedgeQ_smul_left, wedgeQ_smul_right, wedgeQ_self_w, smul_zero, smul_zero]

private lemma wedgeQ_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℂ) (b : ℂ) :
    wedgeQ (∑ i ∈ s, f i) b = ∑ i ∈ s, wedgeQ (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedgeQ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, wedgeQ_add_left_w, ih, Finset.sum_insert ha]

private lemma wedgeQ_sum_right {ι : Type*} (s : Finset ι) (a : ℂ) (g : ι → ℂ) :
    wedgeQ a (∑ i ∈ s, g i) = ∑ i ∈ s, wedgeQ a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedgeQ]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, wedgeQ_add_right_w, ih, Finset.sum_insert hx]

theorem nyWedge_eq_oneWedgeNegTwo {K : Type*} [Field K] {m : ℕ} {s : K →+* ℂ}
    {z : Fin m → Punc K} {n : Fin m → ℚ} (d : LogMatrixDecomp s z n) :
    (∑ i, n i • nyWedgeGen (s (z i).1)) =
      oneWedgeNegTwo (Submodule.Quotient.mk (regulatorVal d)) := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  have hτ : τ ≠ 0 := by
    dsimp [τ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hτ2 : τ ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
    dsimp [τ]
    ring_nf
    rw [Complex.I_sq]
    ring
  let x : Fin m → ℂ := fun i => (d.A.map (algebraMap ℚ ℂ) *ᵥ d.L) i / τ
  let y : Fin m → ℂ := fun i => (d.B.map (algebraMap ℚ ℂ) *ᵥ d.L) i / τ
  -- Step 1: The pure `x ∧ y` sum vanishes by `d.symm` and skew-symmetry of `wedgeQ`
  have hxy_zero : ∑ i, n i • wedgeQ (x i) (y i) = 0 := by
    let M : Matrix (Fin d.r) (Fin d.r) ℚ := d.Aᵀ * Matrix.diagonal n * d.B
    have hM_symm : ∀ j k, M j k = M k j := fun j k => by
      have hT : Mᵀ = M := by
        dsimp [M]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, ← Matrix.mul_assoc]
        exact d.symm.symm
      exact congr_fun (congr_fun hT k) j
    have hexpand : ∑ i, n i • wedgeQ (x i) (y i) =
        ∑ j, ∑ k, M j k • wedgeQ (d.L j / τ) (d.L k / τ) := by
      have hx_eq : ∀ i, x i = ∑ j, (d.A i j : ℂ) * (d.L j / τ) := fun i => by
        simp only [x, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_ratCast,
          Finset.sum_div, mul_div_assoc]
      have hy_eq : ∀ i, y i = ∑ k, (d.B i k : ℂ) * (d.L k / τ) := fun i => by
        simp only [y, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_ratCast,
          Finset.sum_div, mul_div_assoc]
      simp_rw [hx_eq, hy_eq, wedgeQ_sum_left, wedgeQ_sum_right, wedgeQ_smul_left,
        wedgeQ_smul_right, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hexpand]
    set S := ∑ j, ∑ k, M j k • wedgeQ (d.L j / τ) (d.L k / τ)
    have hneg : S = -S := by
      calc S = ∑ k, ∑ j, M j k • wedgeQ (d.L j / τ) (d.L k / τ) := Finset.sum_comm
        _ = ∑ k, ∑ j, M k j • (-wedgeQ (d.L k / τ) (d.L j / τ)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hM_symm j k, wedgeQ_symm]
        _ = -S := by
            simp only [smul_neg, Finset.sum_neg_distrib]
            rfl
    have h2S : (2 : ℚ) • S = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hneg]
      exact add_neg_cancel S
    exact (smul_eq_zero.mp h2S).resolve_left (by norm_num)
  -- Step 2: Expand each `nyWedgeGen (s (z i).1)` using `d.log_z` and `d.log_one_sub`
  have hterm : ∀ i, nyWedgeGen (s (z i).1) =
      wedgeQ (x i) (y i) +
      wedgeQ 1 (-2 * ((complexRogers (s (z i).1) +
        (τ / 2) * ((d.bSh i : ℂ) * Complex.log (s (z i).1) -
                   (d.rSh i : ℂ) * Complex.log (1 - s (z i).1))) / τ ^ 2)) := fun i => by
    have hlogz : Complex.log (s (z i).1) / τ = x i + (d.rSh i : ℂ) := by
      rw [d.log_z i, add_div, mul_div_cancel_left₀ _ hτ]
    have hlog1z : Complex.log (1 - s (z i).1) / τ = y i + (d.bSh i : ℂ) := by
      rw [d.log_one_sub i, add_div, mul_div_cancel_left₀ _ hτ]
    have hwedge_split :
        wedgeQ (Complex.log (s (z i).1) / τ) (Complex.log (1 - s (z i).1) / τ) =
          wedgeQ (x i) (y i) +
          wedgeQ 1 (-((d.bSh i : ℂ) * Complex.log (s (z i).1) -
                      (d.rSh i : ℂ) * Complex.log (1 - s (z i).1)) / τ) := by
      rw [hlogz, hlog1z, wedgeQ_add_left_w, wedgeQ_add_right_w, wedgeQ_add_right_w,
        wedgeQ_rat_rat, add_zero]
      have h1 : wedgeQ (x i) (d.bSh i : ℂ) = wedgeQ 1 (-(d.bSh i : ℂ) * x i) := by
        rw [← Rat.cast_neg (d.bSh i), wedgeQ_smul_right, neg_smul, ← smul_neg,
          ← wedgeQ_symm, ← wedgeQ_smul_right, mul_one]
      have h2 : wedgeQ (d.rSh i : ℂ) (y i) = wedgeQ 1 ((d.rSh i : ℂ) * y i) := by
        rw [wedgeQ_smul_right, ← wedgeQ_smul_left, mul_one]
      rw [h1, h2, add_assoc, ← wedgeQ_add_right_w]
      congr 2
      have hx_sub : x i = Complex.log (s (z i).1) / τ - (d.rSh i : ℂ) := eq_sub_of_add_eq hlogz.symm
      have hy_sub : y i = Complex.log (1 - s (z i).1) / τ - (d.bSh i : ℂ) :=
        eq_sub_of_add_eq hlog1z.symm
      rw [hx_sub, hy_sub]
      ring
    unfold nyWedgeGen
    change wedgeQ (Complex.log (s (z i).1) / τ) (Complex.log (1 - s (z i).1) / τ) +
      wedgeQ 1 (complexRogers (s (z i).1) / (2 * (Real.pi : ℂ) ^ 2)) = _
    rw [hwedge_split, add_assoc, ← wedgeQ_add_right_w]
    congr 2
    rw [hτ2]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hτ, hpi]
    dsimp [τ]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hterm, smul_add, Finset.sum_add_distrib, hxy_zero, zero_add]
  change (∑ i, n i • wedgeQ 1 _) = wedgeQ 1 (-2 * regulatorVal d)
  simp_rw [← wedgeQ_smul_right, ← wedgeQ_sum_right]
  congr 1
  simp only [regulatorVal, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ## Section 6: Zero-shift real `(0, 1)` specialization -/

theorem exists_real_log_matrix_decomp {K : Type*} [Field K] {m : ℕ}
    (s : K →+* ℝ) (z : Fin m → Punc K) (n : Fin m → ℚ)
    (hz : ∀ i, s (z i).1 ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∑ i, n i • wedgeTerm (z i) = 0) :
    ∃ d : LogMatrixDecomp (Complex.ofRealHom.comp s) z n, d.rSh = 0 ∧ d.bSh = 0 := by
  obtain ⟨r, e, A, B, P_K, R_W, hu_eq, hv_eq, hsymm, hidem, hker, hcompl⟩ :=
    exists_matrix_core z n hw
  let logR : Additive Kˣ →+ ℝ :=
    { toFun := fun w => Real.log |s (Additive.toMul w : Kˣ).1|
      map_zero' := by simp
      map_add' := fun w₁ w₂ => by
        have hu1 : s (Additive.toMul w₁ : Kˣ).1 ≠ 0 :=
          (Units.map s.toMonoidHom (Additive.toMul w₁)).ne_zero
        have hu2 : s (Additive.toMul w₂ : Kˣ).1 ≠ 0 :=
          (Units.map s.toMonoidHom (Additive.toMul w₂)).ne_zero
        change Real.log |s ((Additive.toMul w₁ : Kˣ) * (Additive.toMul w₂ : Kˣ)).1| = _
        rw [Units.val_mul, map_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr hu1) (abs_ne_zero.mpr hu2)] }
  let Λ : TensorProduct ℤ ℚ (Additive Kˣ) →ₗ[ℚ] ℝ := liftUnitTensor logR
  let L : Fin r → ℂ := fun j => (Λ (e j) : ℂ)
  have hlog_z : ∀ i, Complex.log ((Complex.ofRealHom.comp s) (z i).1) =
      (A.map (algebraMap ℚ ℂ) *ᵥ L) i + (2 * Real.pi * Complex.I) * ((0 : Fin m → ℚ) i : ℂ) := fun i => by
    simp only [Pi.zero_apply, Rat.cast_zero, mul_zero, add_zero, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe]
    have hpos : 0 < s (z i).1 := (hz i).1
    rw [← Complex.ofReal_log hpos.le]
    have h1 : Real.log (s (z i).1) = Λ (unitTensor (Units.mk0 (z i).1 (z i).2.1)) := by
      rw [liftUnitTensor_unitTensor]
      change Real.log (s (z i).1) = Real.log |s (z i).1|
      rw [abs_of_pos hpos]
    rw [h1, hu_eq i, map_sum]
    simp_rw [map_smul, Rat.smul_def]
    push_cast
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_ratCast, L]
  have hlog_1z : ∀ i, Complex.log (1 - (Complex.ofRealHom.comp s) (z i).1) =
      (B.map (algebraMap ℚ ℂ) *ᵥ L) i + (2 * Real.pi * Complex.I) * ((0 : Fin m → ℚ) i : ℂ) := fun i => by
    simp only [Pi.zero_apply, Rat.cast_zero, mul_zero, add_zero, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe]
    have hpos : 0 < 1 - s (z i).1 := sub_pos.mpr (hz i).2
    have hcast : (1 : ℂ) - (s (z i).1 : ℂ) = ((1 - s (z i).1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_log hpos.le]
    have h1s : 1 - s (z i).1 = s (1 - (z i).1) := by rw [map_sub, map_one]
    have h1 : Real.log (1 - s (z i).1) =
        Λ (unitTensor (Units.mk0 (1 - (z i).1) (sub_ne_zero.mpr (z i).2.2.symm))) := by
      rw [liftUnitTensor_unitTensor]
      change Real.log (1 - s (z i).1) = Real.log |s (1 - (z i).1)|
      rw [← h1s, abs_of_pos hpos]
    rw [h1, hv_eq i, map_sum]
    simp_rw [map_smul, Rat.smul_def]
    push_cast
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_ratCast, L]
  exact ⟨{
    r := r
    A := A
    B := B
    L := L
    rSh := 0
    bSh := 0
    P_K := P_K
    R_W := R_W
    symm := hsymm
    proj_idem := hidem
    proj_ker := hker
    proj_compl := hcompl
    log_z := hlog_z
    log_one_sub := hlog_1z
  }, rfl, rfl⟩

lemma complexRogers_ofReal {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    complexRogers (x : ℂ) = (realRogers x : ℂ) := by
  unfold complexRogers complexLi2 realRogers
  have hlogx : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.1.le).symm
  have hlog1x : Complex.log (1 - (x : ℂ)) = (Real.log (1 - x) : ℂ) := by
    have h : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    rw [h, ← Complex.ofReal_log (sub_pos.mpr hx.2).le]
  have hint : (∫ t : ℝ in (0 : ℝ)..1, Complex.log (1 - (t : ℂ) * (x : ℂ)) / (t : ℂ)) =
      ((∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * x) / t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have htx : 0 ≤ 1 - t * x := by nlinarith [ht.1, ht.2, hx.1, hx.2]
    have h : (1 : ℂ) - (t : ℂ) * (x : ℂ) = ((1 - t * x : ℝ) : ℂ) := by push_cast; rfl
    rw [h, ← Complex.ofReal_log htx]
    push_cast
    rfl
  rw [hint, hlogx, hlog1x]
  push_cast
  rfl

theorem regulatorVal_real_eq {K : Type*} [Field K] {m : ℕ} {s : K →+* ℝ}
    {z : Fin m → Punc K} {n : Fin m → ℚ}
    (hz : ∀ i, s (z i).1 ∈ Set.Ioo (0 : ℝ) 1)
    (d : LogMatrixDecomp (Complex.ofRealHom.comp s) z n)
    (hr : d.rSh = 0) (hb : d.bSh = 0) :
    regulatorVal d = -(((∑ i, (n i : ℝ) * realRogers (s (z i).1)) / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
  simp only [regulatorVal, hr, hb, Pi.zero_apply, Rat.cast_zero, zero_mul, sub_self, mul_zero,
    add_zero, RingHom.comp_apply, Complex.ofRealHom_eq_coe]
  have hsum : (∑ i, (n i : ℂ) * complexRogers (s (z i).1 : ℂ)) =
      ((∑ i, (n i : ℝ) * realRogers (s (z i).1) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [complexRogers_ofReal (hz i)]
  rw [hsum]
  have hτ2 : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hτ2, div_neg]
  push_cast
  rfl

end Ramakrishnan
