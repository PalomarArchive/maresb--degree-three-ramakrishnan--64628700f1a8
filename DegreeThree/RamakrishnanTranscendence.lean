module

public import DegreeThree.RamakrishnanStatement
public import DegreeThree.Q23Main
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
public import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys

/-!
# Transcendence from the period torsor, extension of embeddings, and the sextic example

This file proves:
1. `step1_rat_of_alg` and `step1_transcendental`: the 20-line period-torsor transcendence upgrade.
2. `mem_qbar_of_isAlgebraic` and `extend_embeddings_to_galC`: extending algebraic field embeddings
   to `Groups.GalC`.
3. `q23_wedge_zero` and `q23_of_realRogers`: concrete Q23 specialization showing that
   `RealRogersTranscendenceStatement` immediately implies both `Q23TranscendenceStatement`
   and `Q23StatementExact`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate

namespace Ramakrishnan

/-! ## Part 1: Period-Torsor Transcendence Upgrade -/

section TranscendenceUpgrade

attribute [local instance] MumfordTate.HComparisonTheorem.assembled

/-- If the step-1 Tate period matrix with parameter `tatePeriod ^ 2 * q` is geometric
and `q ∈ qbar`, then `q` must be rational. -/
theorem step1_rat_of_alg {q : ℂ}
    (hg : MumfordTate.HGeometric (MixedTate.TMatrix.step 1 (tatePeriod ^ 2 * q)).toSys)
    (hq : q ∈ qbar) : ∃ q₀ : ℚ, q = (q₀ : ℂ) := by
  suffices hrat : Groups.IsRationalPoint ℚ q by
    obtain ⟨q₀, hq₀⟩ := Groups.isRationalPoint_iff.mp hrat
    exact ⟨q₀, hq₀.symm⟩
  by_contra hnr
  unfold Groups.IsRationalPoint at hnr
  push Not at hnr
  obtain ⟨α, hαfix, hαq⟩ := hnr
  have hαne : α q ≠ q := hαq
  let S := MixedTate.TMatrix.step 1 (tatePeriod ^ 2 * q)
  let t₀ : Groups.HT := ⟨Units.mk0 (2 : ℂ) (by norm_num), 1⟩
  let g₁ : GL (Fin 2) ℂ := S.toSys.T t₀
  have hg₁_mem : g₁ ∈ S.toSys.group := S.toSys.T_mem_group t₀
  have hT2 : tatePeriod ^ 2 ≠ 0 := pow_ne_zero 2 tatePeriod_ne_zero
  have hSP : S.P.val = !![tatePeriod ^ 2, tatePeriod ^ 2 * q; 0, 1] :=
    MixedTate.TMatrix.step_P 1 (tatePeriod ^ 2 * q)
  have hSP_inv : (S.P⁻¹).val = !![(tatePeriod ^ 2)⁻¹, -q; 0, 1] := by
    have hmul : S.P.val * !![(tatePeriod ^ 2)⁻¹, -q; 0, 1] = 1 := by
      rw [hSP]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hT2]
    have h1 := congrArg ((S.P⁻¹).val * ·) hmul
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  have hgrade : (gradeUnit S.deg ((t₀.1 * t₀.2)⁻¹)).val = !![(1 / 4 : ℂ), 0; 0, 1] := by
    rw [gradeUnit_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [S, MixedTate.TMatrix.step_deg, t₀]; try norm_num)
  have hg₁_val : g₁.val = !![(1 / 4 : ℂ), -(3 / 4 : ℂ) * q; 0, 1] := by
    change ((S.P⁻¹ * gradeUnit S.deg ((t₀.1 * t₀.2)⁻¹) * S.P : GL (Fin 2) ℂ)).val = _
    simp only [Units.val_mul, hSP_inv, hgrade, hSP]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply]; try field_simp [hT2]; try ring)
  let g₂ : GL (Fin 2) ℂ := Groups.twist α g₁
  have hg₂_mem : g₂ ∈ S.toSys.group := S.toSys.definedOver_group α hαfix hg₁_mem
  have hg₂_val : g₂.val = !![(1 / 4 : ℂ), -(3 / 4 : ℂ) * α q; 0, 1] := by
    have htw : g₂.val = g₁.val.map α.toRingHom := rfl
    rw [htw, hg₁_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_ofNat]
  have hg₂_inv : (g₂⁻¹).val = !![(4 : ℂ), 3 * α q; 0, 1] := by
    have hmul : g₂.val * !![(4 : ℂ), 3 * α q; 0, 1] = 1 := by
      rw [hg₂_val]
      ext i j
      fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply]; try ring)
    have h1 := congrArg ((g₂⁻¹).val * ·) hmul
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  let u : GL (Fin 2) ℂ := g₁ * g₂⁻¹
  have hu_mem : u ∈ S.toSys.group := S.toSys.group.mul_mem hg₁_mem (S.toSys.group.inv_mem hg₂_mem)
  have hu_val : u.val = !![(1 : ℂ), (3 / 4 : ℂ) * (α q - q); 0, 1] := by
    change g₁.val * (g₂⁻¹).val = _
    rw [hg₁_val, hg₂_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply]; try ring)
  let M : GL (Fin 2) ℂ := S.P * u
  have hM_mem : M ∈ S.toSys.torsor := (S.toSys.P_mul_mem_torsor u).mpr hu_mem
  have hM_00 : M.val 0 0 = tatePeriod ^ 2 := by
    change (S.P.val * u.val) 0 0 = _
    rw [hSP, hu_val]
    simp [Matrix.mul_apply]
  have hM_01 : M.val 0 1 = tatePeriod ^ 2 * (q + (3 / 4 : ℂ) * (α q - q)) := by
    change (S.P.val * u.val) 0 1 = _
    rw [hSP, hu_val]
    simp [Matrix.mul_apply]
    ring
  let V : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
    { carrier := {A | A 0 1 - q * A 0 0 = 0}
      add_mem' := fun {A B} hA hB => by
        simp only [Set.mem_ofPred_eq, Matrix.add_apply] at hA hB ⊢
        linear_combination hA + hB
      zero_mem' := by simp
      smul_mem' := fun c {A} hA => by
        simp only [Set.mem_ofPred_eq, Matrix.smul_apply, smul_eq_mul] at hA ⊢
        linear_combination c * hA }
  let Z : Set (GL (Fin 2) ℂ) := Units.val ⁻¹' (SetLike.coe V)
  have hSP_Z : S.P ∈ Z := by
    change S.P.val 0 1 - q * S.P.val 0 0 = 0
    rw [hSP]
    simp
    ring
  have hZ_closed : Groups.ZClosed Z :=
    (Groups.zClosed_mat_subspace V).preimage Groups.regular_units_val
  have hZ_def : Groups.DefinedOver qbar Z := by
    intro σ hσ A hA
    have hq_fix : σ q = q := hσ ⟨q, hq⟩
    change (Groups.twist σ A).val 0 1 - q * (Groups.twist σ A).val 0 0 = 0
    have hA' : A.val 0 1 - q * A.val 0 0 = 0 := hA
    have h01 : (Groups.twist σ A).val 0 1 = σ (A.val 0 1) := rfl
    have h00 : (Groups.twist σ A).val 0 0 = σ (A.val 0 0) := rfl
    rw [h01, h00, ← hq_fix, ← map_mul, ← map_sub, hA', map_zero]
  have hsub : Groups.zClosureOver qbar {S.P} ⊆ Z :=
    Groups.zClosureOver_minimal (Set.singleton_subset_iff.mpr hSP_Z) hZ_closed hZ_def
  have hgen : Groups.zClosureOver qbar {S.P} = S.toSys.torsor := (hg.hComparison).generic
  have hM_Z : M ∈ Z := hsub (hgen.symm ▸ hM_mem)
  have hEq : M.val 0 1 - q * M.val 0 0 = 0 := hM_Z
  rw [hM_00, hM_01] at hEq
  have hEq' : (3 / 4 : ℂ) * tatePeriod ^ 2 * (α q - q) = 0 := by
    linear_combination hEq
  have h34 : (3 / 4 : ℂ) ≠ 0 := by norm_num
  have hdiff : α q - q = 0 := by
    rcases mul_eq_zero.mp hEq' with h | h
    · exact absurd h (mul_ne_zero h34 hT2)
    · exact h
  exact hαne (sub_eq_zero.mp hdiff)

/-- Transcendence upgrade: if the step-1 Tate period matrix with parameter `tatePeriod ^ 2 * q`
is geometric and `q ∉ ℚ`, then `q` is transcendental over `ℚ`. -/
theorem step1_transcendental {q : ℂ}
    (hg : MumfordTate.HGeometric (MixedTate.TMatrix.step 1 (tatePeriod ^ 2 * q)).toSys)
    (hnr : ∀ q₀ : ℚ, q ≠ (q₀ : ℂ)) : Transcendental ℚ q := by
  intro halg
  have hq : q ∈ qbar := mem_algebraicClosure_iff.mpr halg
  obtain ⟨q₀, hq₀⟩ := step1_rat_of_alg hg hq
  exact hnr q₀ hq₀

end TranscendenceUpgrade

/-! ## Part 2: Algebraic Field Embedding Extension to `GalC` -/

section EmbeddingExtension

/-- Every image of an element of an algebraic field over `ℚ` under `s : K →+* ℂ` lies in `qbar`. -/
theorem mem_qbar_of_isAlgebraic {K : Type} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (s : K →+* ℂ) (x : K) : s x ∈ qbar := by
  rw [mem_algebraicClosure_iff]
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
  refine ⟨p, hp, ?_⟩
  have h := congrArg s hpx
  rw [map_zero] at h
  have ha : Polynomial.aeval (s x) p = s (Polynomial.aeval x p) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext r
    simp
  exact ha.trans h

/-- Any pair of embeddings `s, σ : K →+* ℂ` of an algebraic field `K` over `ℚ` can be matched
on any finite tuple `z : Fin m → K` by a field automorphism `α : Groups.GalC`. -/
theorem extend_embeddings_to_galC {K : Type} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (s σ : K →+* ℂ) {m : ℕ} (z : Fin m → K) :
    ∃ α : Groups.GalC, ∀ i, α (s (z i)) = σ (z i) := by
  let _ := ‹Algebra.IsAlgebraic ℚ K›
  let sA : K →ₐ[ℚ] ℂ := s.toRatAlgHom
  let σA : K →ₐ[ℚ] ℂ := σ.toRatAlgHom
  let e : K ≃ₐ[ℚ] sA.fieldRange := AlgEquiv.ofInjectiveField sA
  let S : Set ℂ := Set.range (fun i => s (z i))
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have hle : F ≤ sA.fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨z i, rfl⟩
  let f : F →ₐ[ℚ] ℂ := σA.comp (e.symm.toAlgHom.comp (IntermediateField.inclusion hle))
  obtain ⟨α, hα⟩ := Fields.exists_extend_adjoin (Set.finite_range (fun i => s (z i))) f
  refine ⟨α.toRingEquiv, fun i => ?_⟩
  let y : F := ⟨s (z i), IntermediateField.subset_adjoin ℚ S ⟨i, rfl⟩⟩
  have hy := hα y
  change α (s (z i)) = f y at hy
  rw [show α.toRingEquiv (s (z i)) = α (s (z i)) from rfl, hy]
  change σA (e.symm ⟨sA (z i), _⟩) = σ (z i)
  have he : e.symm ⟨sA (z i), ⟨z i, rfl⟩⟩ = z i := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  rw [he]
  rfl

end EmbeddingExtension

/-! ## Part 3: Q23 Concrete Specialization Helper -/

section Q23Specialization

private lemma unitTensor_mul_t {K : Type*} [Field K] (u v : Kˣ) :
    unitTensor (u * v) = unitTensor u + unitTensor v := by
  simp only [unitTensor, ofMul_mul, TensorProduct.tmul_add]

private lemma unitTensor_inv_t {K : Type*} [Field K] (u : Kˣ) :
    unitTensor u⁻¹ = -unitTensor u := by
  simp only [unitTensor, ofMul_inv, TensorProduct.tmul_neg]

private lemma unitTensor_sq {K : Type*} [Field K] (u : Kˣ) :
    unitTensor (u * u) = (2 : ℚ) • unitTensor u := by
  rw [unitTensor_mul_t, two_smul]

private def altT {V : Type*} [AddCommGroup V] [Module ℚ V] (a b : V) :
    TensorProduct ℚ V V :=
  a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a

private lemma altT_self {V : Type*} [AddCommGroup V] [Module ℚ V] (a : V) :
    altT a a = 0 := sub_self _

private lemma altT_symm {V : Type*} [AddCommGroup V] [Module ℚ V] (a b : V) :
    altT b a = -altT a b := by
  simp only [altT, neg_sub]

private lemma altT_add_left {V : Type*} [AddCommGroup V] [Module ℚ V] (a b c : V) :
    altT (a + b) c = altT a c + altT b c := by
  simp only [altT, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

private lemma altT_add_right {V : Type*} [AddCommGroup V] [Module ℚ V] (a b c : V) :
    altT a (b + c) = altT a b + altT a c := by
  simp only [altT, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

private lemma altT_sub_right {V : Type*} [AddCommGroup V] [Module ℚ V] (a b c : V) :
    altT a (b - c) = altT a b - altT a c := by
  simp only [altT, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private lemma altT_neg_left {V : Type*} [AddCommGroup V] [Module ℚ V] (a b : V) :
    altT (-a) b = -altT a b := by
  simp only [altT, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

private lemma altT_neg_right {V : Type*} [AddCommGroup V] [Module ℚ V] (a b : V) :
    altT a (-b) = -altT a b := by
  simp only [altT, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

private lemma altT_smul_left {V : Type*} [AddCommGroup V] [Module ℚ V] (r : ℚ) (a b : V) :
    altT (r • a) b = r • altT a b := by
  simp only [altT, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]

private lemma altT_smul_right {V : Type*} [AddCommGroup V] [Module ℚ V] (r : ℚ) (a b : V) :
    altT a (r • b) = r • altT a b := by
  simp only [altT, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]

/-- Concrete Q23 specialization data for any real root `w > 3/2` of the Q23 sextic. -/
theorem q23_wedge_zero {w : ℝ} (hw : 3 / 2 < w)
    (hf : w ^ 6 - w ^ 5 - 4 * w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 - 2 * w + 1 = 0) :
    let K := IntermediateField.adjoin ℚ ({(w : ℝ)} : Set ℝ)
    ∃ (_ : Algebra.IsAlgebraic ℚ K) (z : Fin 3 → Punc K),
      (K.val (z 0).1 = 1 / w ^ 2) ∧
      (K.val (z 1).1 = 1 / (1 + w * (w ^ 2 - 2))) ∧
      (K.val (z 2).1 = 1 / (w ^ 2 - 1)) ∧
      (∀ i, K.val (z i).1 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∑ i : Fin 3, (![(-1 : ℚ), 2, 2] i) • wedgeTerm (z i)) = 0 ∧
      (∃ σ : K →+* ℂ,
        ∑ i : Fin 3, ((![(-1 : ℚ), 2, 2] i : ℚ) : ℝ) * blochWigner (σ (z i).1) ≠ 0) := by
  intro K
  have hsextic : Q23.sextic w = 0 := hf
  have hsexticC : Q23.sextic (w : ℂ) = 0 := by
    unfold Q23.sextic at *
    exact_mod_cast hf
  have hint_w : IsIntegral ℚ w := by
    refine ⟨Q23Field.poly ℚ, Q23Field.mon ℚ, ?_⟩
    simp [Q23Field.poly, Q23.sextic]
    exact hf
  have halgK : Algebra.IsAlgebraic ℚ K := by
    have hfin : FiniteDimensional ℚ K :=
      IntermediateField.adjoin.finiteDimensional hint_w
    exact Algebra.IsAlgebraic.of_finite ℚ K
  let wK : K := ⟨w, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton w)⟩
  have hwK_val : (wK : ℝ) = w := rfl
  have h2K_val : ((2 : K) : ℝ) = 2 := rfl
  have hargs : ∀ i : Fin 3, Q23.args w i ∈ Set.Ioo (0 : ℝ) 1 := Q23.args_range hw
  let mkPunc : ∀ (x : K), K.val x ∈ Set.Ioo (0 : ℝ) 1 → Punc K := fun x hx =>
    ⟨x,
      fun h0 => hx.1.ne' (by rw [← map_zero K.val, ← h0]),
      fun h1 => hx.2.ne (by rw [← map_one K.val, ← h1])⟩
  let x0 : K := 1 / wK ^ 2
  let x1 : K := 1 / (1 + wK * (wK ^ 2 - 2))
  let x2 : K := 1 / (wK ^ 2 - 1)
  have hx0_val : K.val x0 = 1 / w ^ 2 := by simp [x0, hwK_val]
  have hx1_val : K.val x1 = 1 / (1 + w * (w ^ 2 - 2)) := by simp [x1, hwK_val, h2K_val]
  have hx2_val : K.val x2 = 1 / (w ^ 2 - 1) := by simp [x2, hwK_val]
  have hx0_ioo : K.val x0 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hx0_val, one_div]; exact hargs 0
  have hx1_ioo : K.val x1 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hx1_val, one_div]; exact hargs 1
  have hx2_ioo : K.val x2 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hx2_val, one_div]; exact hargs 2
  let z : Fin 3 → Punc K := ![mkPunc x0 hx0_ioo, mkPunc x1 hx1_ioo, mkPunc x2 hx2_ioo]
  have hz_ioo : ∀ i : Fin 3, K.val (z i).1 ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i
    · exact hx0_ioo
    · exact hx1_ioo
    · exact hx2_ioo
  -- Prove the rational wedge sum vanishes using multiplicative identities in Kˣ
  have hwedge : (∑ i : Fin 3, (![(-1 : ℚ), 2, 2] i) • wedgeTerm (z i)) = 0 := by
    have hp : 0 < w := by linarith
    have h2 : 2 < w ^ 2 := by nlinarith
    have hv : 0 < w * (w ^ 2 - 2) := mul_pos hp (by linarith)
    have hu0 : wK ≠ 0 := fun h => hp.ne' (by rw [← hwK_val, h]; rfl)
    have hu1 : wK ^ 2 - 1 ≠ 0 := fun h => by
      have := congrArg (fun t : K => (t : ℝ)) h
      simp [hwK_val] at this
      linarith
    have hu2 : 1 + wK * (wK ^ 2 - 2) ≠ 0 := fun h => by
      have := congrArg (fun t : K => (t : ℝ)) h
      simp [hwK_val, h2K_val] at this
      linarith
    have hu3 : wK * (wK ^ 2 - 2) ≠ 0 := fun h => by
      have := congrArg (fun t : K => (t : ℝ)) h
      simp [hwK_val, h2K_val] at this
      rcases this with h0 | h0 <;> linarith
    let U0 : Kˣ := Units.mk0 wK hu0
    let U1 : Kˣ := Units.mk0 (wK ^ 2 - 1) hu1
    let U2 : Kˣ := Units.mk0 (1 + wK * (wK ^ 2 - 2)) hu2
    let U3 : Kˣ := Units.mk0 (wK * (wK ^ 2 - 2)) hu3
    have hrootK : (wK * (wK ^ 2 - 2)) ^ 2 = (1 + wK * (wK ^ 2 - 2)) * (wK ^ 2 - 1) := by
      apply Subtype.ext
      change (w * (w ^ 2 - 2)) ^ 2 = (1 + w * (w ^ 2 - 2)) * (w ^ 2 - 1)
      exact Q23.root_identity hsextic
    have hUroot : U3 * U3 = U2 * U1 := by
      apply Units.ext
      change (wK * (wK ^ 2 - 2)) * (wK * (wK ^ 2 - 2)) =
        (1 + wK * (wK ^ 2 - 2)) * (wK ^ 2 - 1)
      rw [← sq]; exact hrootK
    -- Express the six units in wedgeTerm (z 0), (z 1), (z 2) in terms of U0, U1, U2, U3
    have hz0u : Units.mk0 (z 0).1 (z 0).2.1 = (U0 * U0)⁻¹ := by
      apply Units.ext
      simp [z, mkPunc, x0, U0, one_div, sq]
    have hz0v : Units.mk0 (1 - (z 0).1) (sub_ne_zero.mpr (z 0).2.2.symm) = U1 * (U0 * U0)⁻¹ := by
      apply Units.ext
      simp only [Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val]
      change 1 - 1 / wK ^ 2 = (wK ^ 2 - 1) * (wK * wK)⁻¹
      have hw2 : wK ^ 2 ≠ 0 := pow_ne_zero 2 hu0
      field_simp [hw2]
    have hz1u : Units.mk0 (z 1).1 (z 1).2.1 = U2⁻¹ := by
      apply Units.ext
      change (1 : K) / (1 + wK * (wK ^ 2 - 2)) = (1 + wK * (wK ^ 2 - 2))⁻¹
      rw [one_div]
    have hz1v : Units.mk0 (1 - (z 1).1) (sub_ne_zero.mpr (z 1).2.2.symm) = U3 * U2⁻¹ := by
      apply Units.ext
      change 1 - (1 : K) / (1 + wK * (wK ^ 2 - 2)) =
        (wK * (wK ^ 2 - 2)) * (1 + wK * (wK ^ 2 - 2))⁻¹
      field_simp [hu2]; ring
    have hz2u : Units.mk0 (z 2).1 (z 2).2.1 = U1⁻¹ := by
      apply Units.ext
      change (1 : K) / (wK ^ 2 - 1) = (wK ^ 2 - 1)⁻¹
      rw [one_div]
    have hz2v : Units.mk0 (1 - (z 2).1) (sub_ne_zero.mpr (z 2).2.2.symm) =
        U3 * U0⁻¹ * U1⁻¹ := by
      apply Units.ext
      change 1 - (1 : K) / (wK ^ 2 - 1) = (wK * (wK ^ 2 - 2)) * wK⁻¹ * (wK ^ 2 - 1)⁻¹
      field_simp [hu0, hu1]; ring
    let a := unitTensor U0
    let b := unitTensor U1
    let c := unitTensor U2
    let d := unitTensor U3
    have hd : d = (1 / 2 : ℚ) • (c + b) := by
      have h2d : (2 : ℚ) • d = c + b := by
        change (2 : ℚ) • unitTensor U3 = unitTensor U2 + unitTensor U1
        rw [← unitTensor_sq, hUroot, unitTensor_mul_t]
      calc d = (1 / 2 : ℚ) • ((2 : ℚ) • d) := by rw [smul_smul]; norm_num
        _ = (1 / 2 : ℚ) • (c + b) := by rw [h2d]
    have hw0 : wedgeTerm (z 0) = (-2 : ℚ) • altT a b := by
      change altT (unitTensor (Units.mk0 (z 0).1 (z 0).2.1))
        (unitTensor (Units.mk0 (1 - (z 0).1) (sub_ne_zero.mpr (z 0).2.2.symm))) = _
      rw [hz0u, hz0v, unitTensor_mul_t, unitTensor_inv_t, unitTensor_sq]
      change altT (-((2 : ℚ) • a)) (b + -((2 : ℚ) • a)) = _
      rw [altT_add_right, altT_self, add_zero, altT_neg_left, altT_smul_left]
      module
    have hw1 : wedgeTerm (z 1) = (1 / 2 : ℚ) • altT b c := by
      change altT (unitTensor (Units.mk0 (z 1).1 (z 1).2.1))
        (unitTensor (Units.mk0 (1 - (z 1).1) (sub_ne_zero.mpr (z 1).2.2.symm))) = _
      rw [hz1u, hz1v, unitTensor_mul_t, unitTensor_inv_t]
      change altT (-c) (d + -c) = _
      rw [altT_add_right, altT_self, add_zero, altT_neg_left, hd, altT_smul_right,
        altT_add_right, altT_self, zero_add, altT_symm b c]
      module
    have hw2 : wedgeTerm (z 2) = -(1 / 2 : ℚ) • altT b c - altT a b := by
      change altT (unitTensor (Units.mk0 (z 2).1 (z 2).2.1))
        (unitTensor (Units.mk0 (1 - (z 2).1) (sub_ne_zero.mpr (z 2).2.2.symm))) = _
      rw [hz2u, hz2v, unitTensor_mul_t, unitTensor_mul_t, unitTensor_inv_t, unitTensor_inv_t]
      change altT (-b) (d + -a + -b) = _
      rw [altT_add_right, altT_self, add_zero, altT_add_right, altT_neg_left, altT_neg_left,
        hd, altT_smul_right, altT_add_right, altT_self, add_zero,
        altT_neg_right, neg_neg, altT_symm a b]
      module
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hw0, hw1, hw2]
    module
  -- Prove there exists a complex embedding σ with nonzero Bloch–Wigner sum
  have hbw : ∃ σ : K →+* ℂ,
      ∑ i : Fin 3, ((![(-1 : ℚ), 2, 2] i : ℚ) : ℝ) * blochWigner (σ (z i).1) ≠ 0 := by
    obtain ⟨y, hy, hbox⟩ := Q23Field.upper_root
    obtain ⟨α, hα⟩ := Q23Field.conjugate hsexticC hy
    let σ : K →+* ℂ := α.toRingHom.comp ((algebraMap ℝ ℂ).comp K.val.toRingHom)
    refine ⟨σ, ?_⟩
    have hσz : ∀ i : Fin 3, σ (z i).1 = Q23.args y i := by
      intro i
      have harg_w : (K.val (z i).1 : ℂ) = Q23.args (w : ℂ) i := by
        fin_cases i
        · change (K.val x0 : ℂ) = Q23.args (w : ℂ) 0
          rw [hx0_val]; simp [Q23.args, one_div]
        · change (K.val x1 : ℂ) = Q23.args (w : ℂ) 1
          rw [hx1_val]; simp [Q23.args, Q23.vArg, one_div]
        · change (K.val x2 : ℂ) = Q23.args (w : ℂ) 2
          rw [hx2_val]; simp [Q23.args, one_div]
      change α (K.val (z i).1 : ℂ) = Q23.args y i
      rw [harg_w]
      have hm := congrFun (Q23Field.args_map α (w : ℂ)) i
      exact hm.trans (by rw [hα])
    have hvol :
        ∑ i : Fin 3, ((![(-1 : ℚ), 2, 2] i : ℚ) : ℝ) * blochWigner (σ (z i).1) =
          Q23.volume (Q23.args y) := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, hσz]
      change ((-1 : ℚ) : ℝ) * Q23.bw (Q23.args y 0) + ((2 : ℚ) : ℝ) * Q23.bw (Q23.args y 1) +
        ((2 : ℚ) : ℝ) * Q23.bw (Q23.args y 2) = Q23.volume (Q23.args y)
      unfold Q23.volume
      push_cast
      ring
    rw [hvol]
    have hpos : (1 / 4 : ℝ) < Q23.volume (Q23.args y) := (Q23.box_estimate y hbox).2
    linarith
  exact ⟨halgK, z, hx0_val, hx1_val, hx2_val, hz_ioo, hwedge, hbw⟩

/-- Any proof of `RealRogersTranscendenceStatement` immediately implies both
`Q23TranscendenceStatement` and `Q23StatementExact`. -/
theorem q23_of_realRogers :
    RealRogersTranscendenceStatement → Q23TranscendenceStatement ∧ Q23StatementExact := by
  intro hRR
  have hmain : ∀ w : ℝ, 3 / 2 < w →
      w ^ 6 - w ^ 5 - 4 * w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 - 2 * w + 1 = 0 →
      Transcendental ℚ (1 / 24 -
        (2 * realRogers (1 / (1 + w * (w ^ 2 - 2))) +
         2 * realRogers (1 / (w ^ 2 - 1)) -
         realRogers (1 / w ^ 2)) / (4 * Real.pi ^ 2)) ∧
      Irrational (1 / 24 -
        (2 * realRogers (1 / (1 + w * (w ^ 2 - 2))) +
         2 * realRogers (1 / (w ^ 2 - 1)) -
         realRogers (1 / w ^ 2)) / (4 * Real.pi ^ 2)) := by
    intro w hw hf
    obtain ⟨halgK, z, hz0, hz1, hz2, hioo, hwedge, σ, hbw⟩ := q23_wedge_zero hw hf
    let K := IntermediateField.adjoin ℚ ({(w : ℝ)} : Set ℝ)
    let nNeg : Fin 3 → ℚ := ![1, -2, -2]
    have hwedge' : (∑ i : Fin 3, nNeg i • wedgeTerm (z i)) = 0 := by
      have hneg : (∑ i : Fin 3, nNeg i • wedgeTerm (z i)) =
          -(∑ i : Fin 3, (![(-1 : ℚ), 2, 2] i) • wedgeTerm (z i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        fin_cases i <;> simp [nNeg] <;> module
      rw [hneg, hwedge, neg_zero]
    have hbw' : ∃ σ : K →+* ℂ,
        ∑ i : Fin 3, (nNeg i : ℝ) * blochWigner (σ (z i).1) ≠ 0 := by
      refine ⟨σ, ?_⟩
      have hneg : (∑ i : Fin 3, (nNeg i : ℝ) * blochWigner (σ (z i).1)) =
          -(∑ i : Fin 3, ((![(-1 : ℚ), 2, 2] i : ℚ) : ℝ) * blochWigner (σ (z i).1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        fin_cases i <;> norm_num [nNeg]
      rw [hneg]
      exact neg_ne_zero.mpr hbw
    have hres := hRR K K.val.toRingHom 3 z nNeg (1 / 24) hioo hwedge' hbw'
    dsimp only at hres
    have hval : ((1 / 24 : ℚ) : ℝ) +
        (∑ i : Fin 3, (nNeg i : ℝ) * realRogers (K.val.toRingHom (z i).1)) / (4 * Real.pi ^ 2) =
        1 / 24 - (2 * realRogers (1 / (1 + w * (w ^ 2 - 2))) +
          2 * realRogers (1 / (w ^ 2 - 1)) - realRogers (1 / w ^ 2)) / (4 * Real.pi ^ 2) := by
      rw [Fin.sum_univ_three]
      change ((1 / 24 : ℚ) : ℝ) +
        ((nNeg 0 : ℝ) * realRogers (K.val (z 0).1) +
         (nNeg 1 : ℝ) * realRogers (K.val (z 1).1) +
         (nNeg 2 : ℝ) * realRogers (K.val (z 2).1)) / (4 * Real.pi ^ 2) = _
      rw [hz0, hz1, hz2]
      simp only [nNeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast
      ring
    rw [hval] at hres
    exact hres
  refine ⟨⟨Q23.isolated, fun w hw hf => (hmain w hw hf).1⟩,
          ⟨Q23.isolated, fun w hw hf => (hmain w hw hf).2⟩⟩

end Q23Specialization

end Ramakrishnan
