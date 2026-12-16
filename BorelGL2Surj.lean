import BorelInterface
import BorelPreBlochSymm
import BorelMotivicHedge
import BorelGTZCocycle
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsFields
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableKunneth
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Module.PID

/-!
# Surjectivity of the Degree-3 `GL₂(K)` Cross-Ratio Map onto `BlochGroup K`

For any characteristic-0 field `K`, we construct the degree-3 `GL₂(K)` cross-ratio map
`crMap K : GH (GL (Rows 1) K) (-3) →ₗ[ℚ] BlochGroup K`
(matching Stream C1's `gtzMap K 1` at `n = 2`) and prove `crMap_surjective K`,
via an explicit Dupont–Sah / Suslin 3-step lift in the normalized configuration double complex.
-/

noncomputable section

namespace Ramakrishnan.BorelSurge

open scoped TensorProduct Matrix DirectSum
open CategoryTheory Ramakrishnan
open OAI.NumberTheory.Transcendence Cx SC
open OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

/-! ## Section 1: `ℙ¹(K)`, `GL₂(K)` action, and the cross-ratio map `crMap K` -/

/-- Shorthand for `GL₂(K)` at stage 1 (`Rows 1 = Fin 2`). -/
abbrev GL2 (K : Type) [Field K] : Type := GL (Rows 1) K

/-- Projective line `ℙ¹(K)` represented as `Option K` (`none = ∞`, `some x = x`). -/
abbrev P1 (K : Type) : Type := Option K

section P1Action

variable {K : Type} [Field K]

/-- View a `GL (Rows 1) K` matrix as a `2 × 2` matrix indexed by `Fin 2`. -/
abbrev gl2Mat (g : GL2 K) : Matrix (Fin 2) (Fin 2) K := g.val

/-- View the inverse of a `GL (Rows 1) K` matrix as a `2 × 2` matrix indexed by `Fin 2`. -/
abbrev gl2InvMat (g : GL2 K) : Matrix (Fin 2) (Fin 2) K := g.inv

/-- Standard homogeneous representative vector of a point in `ℙ¹(K)`. -/
def p1Vec : P1 K → (Fin 2 → K)
  | none => ![1, 0]
  | some x => ![x, 1]

/-- Project a nonzero vector in `K²` to `ℙ¹(K)`. -/
def p1Proj (v : Fin 2 → K) : P1 K := by
  classical exact if v 1 = 0 then none else some (v 0 / v 1)

lemma p1Vec_ne_zero (p : P1 K) : p1Vec p ≠ 0 := by
  cases p with
  | none =>
    intro h
    have : (1 : K) = 0 := congrFun h 0
    exact one_ne_zero this
  | some x =>
    intro h
    have : (1 : K) = 0 := congrFun h 1
    exact one_ne_zero this

lemma p1Proj_p1Vec (p : P1 K) : p1Proj (p1Vec p) = p := by
  cases p with
  | none => simp [p1Proj, p1Vec]
  | some x => simp [p1Proj, p1Vec]

lemma p1Proj_smul {c : K} (hc : c ≠ 0) (v : Fin 2 → K) :
    p1Proj (c • v) = p1Proj v := by
  classical
  unfold p1Proj
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
  split_ifs with h
  · rfl
  · congr 1
    exact mul_div_mul_left (v 0) (v 1) hc

lemma p1Vec_p1Proj {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ v = c • p1Vec (p1Proj v) := by
  classical
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i
      · exact h0
      · exact h1
    refine ⟨v 0, h0, ?_⟩
    ext i
    fin_cases i
    · simp [p1Proj, h1, p1Vec]
    · simp [p1Proj, h1, p1Vec]
  · refine ⟨v 1, h1, ?_⟩
    ext i
    fin_cases i
    · simp [p1Proj, h1, p1Vec, mul_div_cancel₀ _ h1]
    · simp [p1Proj, h1, p1Vec]

/-- Left action of `GL₂(K)` on `ℙ¹(K)` by Möbius transformations. -/
def gl2Act (g : GL2 K) (p : P1 K) : P1 K :=
  p1Proj (gl2Mat g *ᵥ p1Vec p)

lemma gl2_mulVec_ne_zero (g : GL2 K) {v : Fin 2 → K} (hv : v ≠ 0) :
    gl2Mat g *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have h1 := congrArg (gl2InvMat g *ᵥ ·) h
  rw [Matrix.mulVec_mulVec] at h1
  have hmul : gl2InvMat g * gl2Mat g = (1 : Matrix (Fin 2) (Fin 2) K) := g.inv_val
  rw [hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact h1

lemma gl2Act_one (p : P1 K) : gl2Act (1 : GL2 K) p = p := by
  unfold gl2Act
  change p1Proj ((1 : Matrix (Fin 2) (Fin 2) K) *ᵥ p1Vec p) = p
  rw [Matrix.one_mulVec, p1Proj_p1Vec]

lemma gl2Act_mul (g h : GL2 K) (p : P1 K) :
    gl2Act (g * h) p = gl2Act g (gl2Act h p) := by
  unfold gl2Act
  obtain ⟨c, hc, hvec⟩ := p1Vec_p1Proj (gl2_mulVec_ne_zero h (p1Vec_ne_zero p))
  change p1Proj ((gl2Mat g * gl2Mat h) *ᵥ p1Vec p) =
    p1Proj (gl2Mat g *ᵥ p1Vec (p1Proj (gl2Mat h *ᵥ p1Vec p)))
  rw [← Matrix.mulVec_mulVec]
  conv_lhs => rw [hvec, Matrix.mulVec_smul, p1Proj_smul hc]

instance : MulAction (GL2 K) (P1 K) where
  smul := gl2Act
  one_smul := gl2Act_one
  mul_smul := gl2Act_mul

/-- 2×2 determinant of two vectors in `K²`. -/
def det2 (u v : Fin 2 → K) : K :=
  u 0 * v 1 - u 1 * v 0

lemma det2_antisymm (u v : Fin 2 → K) : det2 v u = -det2 u v := by
  unfold det2; ring

lemma det2_self (u : Fin 2 → K) : det2 u u = 0 := by
  unfold det2; ring

lemma det2_smul_left (c : K) (u v : Fin 2 → K) :
    det2 (c • u) v = c * det2 u v := by
  unfold det2; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma det2_smul_right (c : K) (u v : Fin 2 → K) :
    det2 u (c • v) = c * det2 u v := by
  unfold det2; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma det2_mulVec (g : Matrix (Fin 2) (Fin 2) K) (u v : Fin 2 → K) :
    det2 (g *ᵥ u) (g *ᵥ v) = g.det * det2 u v := by
  unfold det2
  rw [Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma det2_p1Vec_eq_zero_iff (p q : P1 K) :
    det2 (p1Vec p) (p1Vec q) = 0 ↔ p = q := by
  cases p with
  | none =>
    cases q with
    | none => simp [det2, p1Vec]
    | some y => simp [det2, p1Vec]
  | some x =>
    cases q with
    | none => simp [det2, p1Vec]
    | some y =>
      simp [det2, p1Vec, sub_eq_zero]

lemma det2_eq_zero_iff_p1Proj_eq {u v : Fin 2 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    det2 u v = 0 ↔ p1Proj u = p1Proj v := by
  obtain ⟨a, ha, hu'⟩ := p1Vec_p1Proj hu
  obtain ⟨b, hb, hv'⟩ := p1Vec_p1Proj hv
  rw [hu', hv', p1Proj_smul ha, p1Proj_smul hb, p1Proj_p1Vec, p1Proj_p1Vec,
    det2_smul_left, det2_smul_right, mul_eq_zero, mul_eq_zero]
  simp only [ha, hb, false_or, det2_p1Vec_eq_zero_iff]

lemma plucker2 (v₀ v₁ v₂ v₃ : Fin 2 → K) :
    det2 v₀ v₁ * det2 v₂ v₃ - det2 v₀ v₂ * det2 v₁ v₃ + det2 v₀ v₃ * det2 v₁ v₂ = 0 := by
  unfold det2; ring

/-- Cross-ratio of 4 pairwise distinct points in `ℙ¹(K)`, matching `BorelPreBlochSymm.puncCrossRatio`:
`[p₀ : p₁ : p₂ : p₃] = (det(p₀, p₃) det(p₁, p₂)) / (det(p₀, p₂) det(p₁, p₃))`. -/
def p1CrossRatio (p : Fin 4 → P1 K) (hp : Function.Injective p) : Punc K :=
  ⟨(det2 (p1Vec (p 0)) (p1Vec (p 3)) * det2 (p1Vec (p 1)) (p1Vec (p 2))) /
    (det2 (p1Vec (p 0)) (p1Vec (p 2)) * det2 (p1Vec (p 1)) (p1Vec (p 3))),
    div_ne_zero
      (mul_ne_zero
        (mt (det2_p1Vec_eq_zero_iff _ _).mp (hp.ne (by decide)))
        (mt (det2_p1Vec_eq_zero_iff _ _).mp (hp.ne (by decide))))
      (mul_ne_zero
        (mt (det2_p1Vec_eq_zero_iff _ _).mp (hp.ne (by decide)))
        (mt (det2_p1Vec_eq_zero_iff _ _).mp (hp.ne (by decide)))),
    by
      intro h
      have hden : det2 (p1Vec (p 0)) (p1Vec (p 2)) * det2 (p1Vec (p 1)) (p1Vec (p 3)) ≠ 0 :=
        mul_ne_zero
          (mt (det2_p1Vec_eq_zero_iff _ _).mp (hp.ne (by decide)))
          (mt (det2_p1Vec_eq_zero_iff _ _).mp (hp.ne (by decide)))
      have heq := (div_eq_one_iff_eq hden).mp h
      have hpl := plucker2 (p1Vec (p 0)) (p1Vec (p 1)) (p1Vec (p 2)) (p1Vec (p 3))
      have hfac : det2 (p1Vec (p 0)) (p1Vec (p 1)) * det2 (p1Vec (p 2)) (p1Vec (p 3)) = 0 := by
        linear_combination hpl - heq
      rcases mul_eq_zero.mp hfac with h01 | h23
      · exact hp.ne (by decide : (0 : Fin 4) ≠ 1) ((det2_p1Vec_eq_zero_iff _ _).mp h01)
      · exact hp.ne (by decide : (2 : Fin 4) ≠ 3) ((det2_p1Vec_eq_zero_iff _ _).mp h23)⟩

lemma p1CrossRatio_some (x : Fin 4 → K) (hx : Function.Injective x) :
    p1CrossRatio (fun i => some (x i)) (Option.some_injective K |>.comp hx) =
      puncCrossRatio x hx := by
  apply Subtype.ext
  change (det2 (p1Vec (some (x 0))) (p1Vec (some (x 3))) *
      det2 (p1Vec (some (x 1))) (p1Vec (some (x 2)))) /
    (det2 (p1Vec (some (x 0))) (p1Vec (some (x 2))) *
      det2 (p1Vec (some (x 1))) (p1Vec (some (x 3)))) =
    ((x 0 - x 3) * (x 1 - x 2)) / ((x 0 - x 2) * (x 1 - x 3))
  simp [det2, p1Vec]

lemma p1CrossRatio_smul (g : GL2 K) (p : Fin 4 → P1 K) (hp : Function.Injective p) :
    p1CrossRatio (fun i => g • p i) ((MulAction.injective g).comp hp) =
      p1CrossRatio p hp := by
  apply Subtype.ext
  have hvec : ∀ i, ∃ c : K, c ≠ 0 ∧ gl2Mat g *ᵥ p1Vec (p i) = c • p1Vec (g • p i) :=
    fun i => p1Vec_p1Proj (gl2_mulVec_ne_zero g (p1Vec_ne_zero (p i)))
  choose c hc hceq using hvec
  have hdet : ∀ i j, det2 (p1Vec (g • p i)) (p1Vec (g • p j)) =
      (c i)⁻¹ * (c j)⁻¹ * (gl2Mat g).det * det2 (p1Vec (p i)) (p1Vec (p j)) := by
    intro i j
    have h1 := det2_mulVec (gl2Mat g) (p1Vec (p i)) (p1Vec (p j))
    rw [hceq i, hceq j, det2_smul_left, det2_smul_right] at h1
    have hci : c i ≠ 0 := hc i
    have hcj : c j ≠ 0 := hc j
    field_simp [hci, hcj]
    linear_combination h1
  change (det2 (p1Vec (g • p 0)) (p1Vec (g • p 3)) *
      det2 (p1Vec (g • p 1)) (p1Vec (g • p 2))) /
    (det2 (p1Vec (g • p 0)) (p1Vec (g • p 2)) *
      det2 (p1Vec (g • p 1)) (p1Vec (g • p 3))) =
    (det2 (p1Vec (p 0)) (p1Vec (p 3)) * det2 (p1Vec (p 1)) (p1Vec (p 2))) /
    (det2 (p1Vec (p 0)) (p1Vec (p 2)) * det2 (p1Vec (p 1)) (p1Vec (p 3)))
  rw [hdet 0 3, hdet 1 2, hdet 0 2, hdet 1 3]
  have hdetg : (gl2Mat g).det ≠ 0 := g.det_ne_zero
  have hc0 : c 0 ≠ 0 := hc 0
  have hc1 : c 1 ≠ 0 := hc 1
  have hc2 : c 2 ≠ 0 := hc 2
  have hc3 : c 3 ≠ 0 := hc 3
  field_simp [hdetg, hc0, hc1, hc2, hc3]

/-- Construct a `GL2 K` element from a `2 × 2` matrix with nonzero determinant. -/
def mkGL2 (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) : GL2 K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (n := Rows 1) M hM

lemma gl2Mat_mkGL2 (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    gl2Mat (mkGL2 M hM) = M := rfl

/-- For an infinite field `K` (`[CharZero K]`), every finite set of points in `ℙ¹(K)` can be
moved into the affine chart `some '' K` by a single `GL₂(K)` element. -/
lemma exists_gl2_move_affine [CharZero K] {ι : Type*} [Fintype ι] (p : ι → P1 K) :
    ∃ g : GL2 K, ∀ i, ∃ x : K, g • p i = some x := by
  classical
  let bad : Finset K := Finset.univ.biUnion fun i =>
    match p i with
    | none => ∅
    | some x => {x}
  have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
  obtain ⟨a, _, ha⟩ := hinf.exists_notMem_finset bad
  let M : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, -a]
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [M]
  let g : GL2 K := mkGL2 M hM
  refine ⟨g, fun i => ?_⟩
  cases hpi : p i with
  | none =>
    refine ⟨0, ?_⟩
    change p1Proj (M *ᵥ ![1, 0]) = some 0
    simp [M, p1Proj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | some x =>
    have hxa : x - a ≠ 0 := by
      intro h
      apply ha
      have hxeq : x = a := sub_eq_zero.mp h
      rw [← hxeq]
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      rw [hpi]
      exact Finset.mem_singleton_self x
    refine ⟨(x - a)⁻¹, ?_⟩
    change p1Proj (M *ᵥ ![x, 1]) = some (x - a)⁻¹
    have hxa' : x + -a ≠ 0 := by rwa [← sub_eq_add_neg]
    simp [M, p1Proj, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hxa', sub_eq_add_neg]

/-- Everywhere-defined cross-ratio cochain on `(ℙ¹(K))⁴` into `PreBlochQ K`,
set to `0` on degenerate (non-injective) 4-tuples. -/
def p1Cr (p : Fin 4 → P1 K) : PreBlochQ K := by
  classical exact if hp : Function.Injective p then preBlochMk (p1CrossRatio p hp) else 0

lemma p1Cr_injective {p : Fin 4 → P1 K} (hp : Function.Injective p) :
    p1Cr p = preBlochMk (p1CrossRatio p hp) := by
  classical exact dite_eq_left hp

lemma p1Cr_not_injective {p : Fin 4 → P1 K} (hp : ¬Function.Injective p) :
    p1Cr p = 0 := by
  classical exact dite_eq_right hp

lemma p1Cr_smul (g : GL2 K) (p : Fin 4 → P1 K) :
    p1Cr (fun i => g • p i) = p1Cr p := by
  classical
  by_cases hp : Function.Injective p
  · have hgp : Function.Injective (fun i => g • p i) := (MulAction.injective g).comp hp
    rw [p1Cr_injective hgp, p1Cr_injective hp, p1CrossRatio_smul]
  · have hgp : ¬Function.Injective (fun i => g • p i) := fun h =>
      hp fun i j hij => h (congrArg (g • ·) hij)
    rw [p1Cr_not_injective hgp, p1Cr_not_injective hp]

lemma p1Cr_perm [CharZero K] (σ : Equiv.Perm (Fin 4)) (p : Fin 4 → P1 K) :
    p1Cr (p ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℚ) • p1Cr p := by
  classical
  by_cases hp : Function.Injective p
  · obtain ⟨g, hg⟩ := exists_gl2_move_affine p
    choose x hx using hg
    have hgp : (fun i => g • p i) = fun i => some (x i) := funext hx
    have hxin : Function.Injective x := fun i j hij =>
      hp ((MulAction.injective g) (by dsimp only; rw [hx i, hx j, hij]))
    have h1 : p1Cr p = preBlochMk (puncCrossRatio x hxin) := by
      rw [← p1Cr_smul g p, hgp,
        p1Cr_injective (p := fun i => some (x i)) ((Option.some_injective K).comp hxin),
        p1CrossRatio_some]
    have h2 : p1Cr (p ∘ σ) = preBlochMk (puncCrossRatio (x ∘ σ) (hxin.comp σ.injective)) := by
      rw [← p1Cr_smul g (p ∘ σ)]
      have hgps : (fun i => g • (p ∘ σ) i) = fun i => some ((x ∘ σ) i) :=
        funext fun i => hx (σ i)
      rw [hgps,
        p1Cr_injective (p := fun i => some ((x ∘ σ) i))
          ((Option.some_injective K).comp (hxin.comp σ.injective)),
        p1CrossRatio_some]
    rw [h1, h2]
    exact preBlochMk_crossRatio_perm σ x hxin
  · have hps : ¬Function.Injective (p ∘ σ) := fun h =>
      hp fun i j hij => by
        have := h (a₁ := σ.symm i) (a₂ := σ.symm j) (by simp [hij])
        exact σ.symm.injective this
    rw [p1Cr_not_injective hps, p1Cr_not_injective hp, smul_zero]

/-- Explicit cross-ratio of `(∞, 0, 1, z)` is `z⁻¹`, so `p1Cr ![none, some 0, some 1, some z] = -preBlochMk z`. -/
lemma p1Cr_std [CharZero K] (z : Punc K) :
    p1Cr ![none, some 0, some 1, some z.1] = -preBlochMk z := by
  have hinj : Function.Injective (![none, some 0, some 1, some z.1] : Fin 4 → P1 K) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact absurd hij.symm z.2.1
    · exact absurd hij.symm z.2.2
    · exact absurd hij z.2.1
    · exact absurd hij z.2.2
  rw [p1Cr_injective hinj, ← preBlochMk_inv]
  apply preBlochMk_congr
  change (det2 (p1Vec none) (p1Vec (some z.1)) * det2 (p1Vec (some 0)) (p1Vec (some 1))) /
      (det2 (p1Vec none) (p1Vec (some 1)) * det2 (p1Vec (some 0)) (p1Vec (some z.1))) = z.1⁻¹
  simp [det2, p1Vec]

/-- Five-term cocycle identity for `p1Cr` on ALL 5-tuples in `ℙ¹(K)` (both generic and degenerate). -/
lemma p1Cr_cocycle [CharZero K] (p : Fin 5 → P1 K) :
    p1Cr (p ∘ (0 : Fin 5).succAbove) - p1Cr (p ∘ (1 : Fin 5).succAbove) +
      p1Cr (p ∘ (2 : Fin 5).succAbove) - p1Cr (p ∘ (3 : Fin 5).succAbove) +
      p1Cr (p ∘ (4 : Fin 5).succAbove) = 0 := by
  classical
  by_cases hp : Function.Injective p
  · let u := p1Vec (p 0)
    let v := p1Vec (p 1)
    let w := p1Vec (p 2)
    have h01 : det2 u v ≠ 0 := mt (det2_p1Vec_eq_zero_iff _ _).mp (hp.ne (by decide))
    have h02 : det2 u w ≠ 0 := mt (det2_p1Vec_eq_zero_iff _ _).mp (hp.ne (by decide))
    have h12 : det2 v w ≠ 0 := mt (det2_p1Vec_eq_zero_iff _ _).mp (hp.ne (by decide))
    let a : K := det2 w v / det2 u v
    let b : K := det2 u w / det2 u v
    have ha : a ≠ 0 := div_ne_zero (by rw [det2_antisymm]; exact neg_ne_zero.mpr h12) h01
    have hb : b ≠ 0 := div_ne_zero h02 h01
    let M : Matrix (Fin 2) (Fin 2) K := !![a * u 0, b * v 0; a * u 1, b * v 1]
    have hM : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      have : M 0 0 * M 1 1 - M 0 1 * M 1 0 = a * b * det2 u v := by simp [M, det2]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero ha hb) h01
    let g : GL2 K := (mkGL2 M hM)⁻¹
    have hgp0 : g • p 0 = none := by
      apply (MulAction.injective g⁻¹)
      dsimp only
      rw [inv_smul_smul]
      change p 0 = p1Proj (M *ᵥ ![1, 0])
      have hvec : M *ᵥ ![1, 0] = a • u := by
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hvec, p1Proj_smul ha, p1Proj_p1Vec]
    have hgp1 : g • p 1 = some 0 := by
      apply (MulAction.injective g⁻¹)
      dsimp only
      rw [inv_smul_smul]
      change p 1 = p1Proj (M *ᵥ ![0, 1])
      have hvec : M *ᵥ ![0, 1] = b • v := by
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hvec, p1Proj_smul hb, p1Proj_p1Vec]
    have hgp2 : g • p 2 = some 1 := by
      apply (MulAction.injective g⁻¹)
      dsimp only
      rw [inv_smul_smul]
      change p 2 = p1Proj (M *ᵥ ![1, 1])
      have hvec : M *ᵥ ![1, 1] = w := by
        ext i; fin_cases i
        · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          change (a * u 0) * 1 + (b * v 0) * 1 = w 0
          simp only [a, b, det2, mul_one]
          have h01' : u 0 * v 1 - u 1 * v 0 ≠ 0 := h01
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h01']
          ring
        · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          change (a * u 1) * 1 + (b * v 1) * 1 = w 1
          simp only [a, b, det2, mul_one]
          have h01' : u 0 * v 1 - u 1 * v 0 ≠ 0 := h01
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h01']
          ring
      rw [hvec, p1Proj_p1Vec]
    have hginj : Function.Injective (fun i => g • p i) := (MulAction.injective g).comp hp
    have hgp3_ne : g • p 3 ≠ none := by rw [← hgp0]; exact hginj.ne (by decide)
    have hgp4_ne : g • p 4 ≠ none := by rw [← hgp0]; exact hginj.ne (by decide)
    obtain ⟨xval, hgp3⟩ := Option.ne_none_iff_exists'.mp hgp3_ne
    obtain ⟨yval, hgp4⟩ := Option.ne_none_iff_exists'.mp hgp4_ne
    have hx0 : xval ≠ 0 := fun h => hginj.ne (by decide : (3 : Fin 5) ≠ 1) (by rw [hgp3, hgp1, h])
    have hx1 : xval ≠ 1 := fun h => hginj.ne (by decide : (3 : Fin 5) ≠ 2) (by rw [hgp3, hgp2, h])
    have hy0 : yval ≠ 0 := fun h => hginj.ne (by decide : (4 : Fin 5) ≠ 1) (by rw [hgp4, hgp1, h])
    have hy1 : yval ≠ 1 := fun h => hginj.ne (by decide : (4 : Fin 5) ≠ 2) (by rw [hgp4, hgp2, h])
    have hxy : xval ≠ yval := fun h => hginj.ne (by decide : (3 : Fin 5) ≠ 4) (by rw [hgp3, hgp4, h])
    let x : Punc K := ⟨xval, hx0, hx1⟩
    let y : Punc K := ⟨yval, hy0, hy1⟩
    have hxy' : x.1 ≠ y.1 := hxy
    have hface : ∀ k : Fin 5, p1Cr (p ∘ k.succAbove) = p1Cr (fun i => g • p (k.succAbove i)) :=
      fun k => (p1Cr_smul g (p ∘ k.succAbove)).symm
    rw [hface 0, hface 1, hface 2, hface 3, hface 4]
    have heq4 : (fun i => g • p ((4 : Fin 5).succAbove i)) = ![none, some 0, some 1, some x.1] := by
      funext i; fin_cases i
      · exact hgp0
      · exact hgp1
      · exact hgp2
      · exact hgp3
    have heq3 : (fun i => g • p ((3 : Fin 5).succAbove i)) = ![none, some 0, some 1, some y.1] := by
      funext i; fin_cases i
      · exact hgp0
      · exact hgp1
      · exact hgp2
      · exact hgp4
    have heq2 : p1Cr (fun i => g • p ((2 : Fin 5).succAbove i)) = -preBlochMk (puncDiv hxy') := by
      have hinj2 : Function.Injective (fun i => g • p ((2 : Fin 5).succAbove i)) :=
        hginj.comp (Fin.succAbove_right_injective)
      rw [p1Cr_injective hinj2, ← preBlochMk_inv]
      apply preBlochMk_congr
      change (det2 (p1Vec (g • p 0)) (p1Vec (g • p 4)) * det2 (p1Vec (g • p 1)) (p1Vec (g • p 3))) /
          (det2 (p1Vec (g • p 0)) (p1Vec (g • p 3)) * det2 (p1Vec (g • p 1)) (p1Vec (g • p 4))) =
          (yval / xval)⁻¹
      rw [hgp0, hgp1, hgp3, hgp4]
      simp [det2, p1Vec]
    have heq1 : p1Cr (fun i => g • p ((1 : Fin 5).succAbove i)) = preBlochMk (puncOneSubDiv hxy') := by
      have hinj1 : Function.Injective (fun i => g • p ((1 : Fin 5).succAbove i)) :=
        hginj.comp (Fin.succAbove_right_injective)
      rw [p1Cr_injective hinj1]
      apply preBlochMk_congr
      change (det2 (p1Vec (g • p 0)) (p1Vec (g • p 4)) * det2 (p1Vec (g • p 2)) (p1Vec (g • p 3))) /
          (det2 (p1Vec (g • p 0)) (p1Vec (g • p 3)) * det2 (p1Vec (g • p 2)) (p1Vec (g • p 4))) =
          (1 - xval) / (1 - yval)
      rw [hgp0, hgp2, hgp3, hgp4]
      simp [det2, p1Vec]
    have heq0 : p1Cr (fun i => g • p ((0 : Fin 5).succAbove i)) = preBlochMk (puncInvSubDiv hxy') := by
      have hinj0 : Function.Injective (fun i => g • p ((0 : Fin 5).succAbove i)) :=
        hginj.comp (Fin.succAbove_right_injective)
      rw [p1Cr_injective hinj0]
      apply preBlochMk_congr
      change (det2 (p1Vec (g • p 1)) (p1Vec (g • p 4)) * det2 (p1Vec (g • p 2)) (p1Vec (g • p 3))) /
          (det2 (p1Vec (g • p 1)) (p1Vec (g • p 3)) * det2 (p1Vec (g • p 2)) (p1Vec (g • p 4))) =
          (1 - xval⁻¹) / (1 - yval⁻¹)
      rw [hgp1, hgp2, hgp3, hgp4]
      simp only [det2, p1Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul, mul_one, zero_sub]
      have h1y : 1 - yval ≠ 0 := sub_ne_zero.mpr hy1.symm
      field_simp [hx0, hy0, h1y]
      ring
    rw [heq4, heq3, p1Cr_std x, p1Cr_std y, heq2, heq1, heq0]
    have hft := preBlochMk_fiveTerm x y hxy'
    calc preBlochMk (puncInvSubDiv hxy') - preBlochMk (puncOneSubDiv hxy') +
          -preBlochMk (puncDiv hxy') - -preBlochMk y + -preBlochMk x
        = -(preBlochMk x - preBlochMk y + preBlochMk (puncDiv hxy') -
            preBlochMk (puncInvSubDiv hxy') + preBlochMk (puncOneSubDiv hxy')) := by abel
      _ = 0 := by rw [hft, neg_zero]
  · have hex : ∃ a b : Fin 5, a < b ∧ p a = p b := by
      rw [Function.Injective] at hp
      push Not at hp
      obtain ⟨a, b, hab, hne⟩ := hp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, hlt, hab⟩
      · exact ⟨b, a, hgt, hab.symm⟩
    obtain ⟨a, b, hab, hpab⟩ := hex
    have hvan : ∀ k : Fin 5, k ≠ a → k ≠ b → p1Cr (p ∘ k.succAbove) = 0 := by
      intro k hka hkb
      apply p1Cr_not_injective
      intro hinj
      obtain ⟨ia, hia⟩ := Fin.exists_succAbove_eq hka.symm
      obtain ⟨ib, hib⟩ := Fin.exists_succAbove_eq hkb.symm
      have hiaib : ia = ib := hinj (by simp only [Function.comp_apply, hia, hib, hpab])
      rw [hiaib, hib] at hia
      exact hab.ne hia.symm
    have hpair : ∀ (a b : Fin 5) (σ : Equiv.Perm (Fin 4)) (s : ℤ),
        (Equiv.Perm.sign σ : ℤ) = s →
        p ∘ b.succAbove = (p ∘ a.succAbove) ∘ σ →
        p1Cr (p ∘ b.succAbove) = (s : ℚ) • p1Cr (p ∘ a.succAbove) := by
      intro a b σ s hs heq
      rw [heq, p1Cr_perm, hs]
    fin_cases a <;> fin_cases b <;> simp only [Fin.mk_lt_mk] at hab <;> try omega
    · rw [hvan 2 (by decide) (by decide), hvan 3 (by decide) (by decide), hvan 4 (by decide) (by decide)]
      have h01 : p ∘ (1 : Fin 5).succAbove = p ∘ (0 : Fin 5).succAbove := by
        funext i; fin_cases i <;> first | rfl | exact hpab
      rw [h01]; abel
    · rw [hvan 1 (by decide) (by decide), hvan 3 (by decide) (by decide), hvan 4 (by decide) (by decide)]
      have h02 := hpair 0 2 (Equiv.swap 0 1) (-1) (by decide) (by
        funext i; fin_cases i <;> first | rfl | exact hpab)
      rw [h02]; simp
    · rw [hvan 1 (by decide) (by decide), hvan 2 (by decide) (by decide), hvan 4 (by decide) (by decide)]
      have h03 := hpair 0 3 (Equiv.swap 1 2 * Equiv.swap 0 1) 1 (by decide) (by
        funext i; fin_cases i <;> first | rfl | exact hpab)
      rw [h03]; simp
    · rw [hvan 1 (by decide) (by decide), hvan 2 (by decide) (by decide), hvan 3 (by decide) (by decide)]
      have h04 := hpair 0 4 (Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1) (-1) (by decide) (by
        funext i; fin_cases i <;> first | rfl | exact hpab)
      rw [h04]; simp
    · rw [hvan 0 (by decide) (by decide), hvan 3 (by decide) (by decide), hvan 4 (by decide) (by decide)]
      have h12 : p ∘ (2 : Fin 5).succAbove = p ∘ (1 : Fin 5).succAbove := by
        funext i; fin_cases i <;> first | rfl | exact hpab
      rw [h12]; abel
    · rw [hvan 0 (by decide) (by decide), hvan 2 (by decide) (by decide), hvan 4 (by decide) (by decide)]
      have h13 := hpair 1 3 (Equiv.swap 1 2) (-1) (by decide) (by
        funext i; fin_cases i <;> first | rfl | exact hpab)
      rw [h13]; simp
    · rw [hvan 0 (by decide) (by decide), hvan 2 (by decide) (by decide), hvan 3 (by decide) (by decide)]
      have h14 := hpair 1 4 (Equiv.swap 2 3 * Equiv.swap 1 2) 1 (by decide) (by
        funext i; fin_cases i <;> first | rfl | exact hpab)
      rw [h14]; simp
    · rw [hvan 0 (by decide) (by decide), hvan 1 (by decide) (by decide), hvan 4 (by decide) (by decide)]
      have h23 : p ∘ (3 : Fin 5).succAbove = p ∘ (2 : Fin 5).succAbove := by
        funext i; fin_cases i <;> first | rfl | exact hpab
      rw [h23]; abel
    · rw [hvan 0 (by decide) (by decide), hvan 1 (by decide) (by decide), hvan 3 (by decide) (by decide)]
      have h24 := hpair 2 4 (Equiv.swap 2 3) (-1) (by decide) (by
        funext i; fin_cases i <;> first | rfl | exact hpab)
      rw [h24]; simp
    · rw [hvan 0 (by decide) (by decide), hvan 1 (by decide) (by decide), hvan 2 (by decide) (by decide)]
      have h34 : p ∘ (4 : Fin 5).succAbove = p ∘ (3 : Fin 5).succAbove := by
        funext i; fin_cases i <;> first | rfl | exact hpab
      rw [h34]; abel

/-- Pullback of `p1Cr` to 4-tuples of `GL₂(K)` via `g_i ↦ g_i⁻¹ • ∞`. -/
def gl2CrFun (g : Fin 4 → GL2 K) : PreBlochQ K :=
  p1Cr (fun i => (g i)⁻¹ • (none : P1 K))

lemma gl2CrFun_mul (g : Fin 4 → GL2 K) (h : GL2 K) :
    gl2CrFun (fun i => g i * h) = gl2CrFun g := by
  unfold gl2CrFun
  have heq : (fun i => (g i * h)⁻¹ • (none : P1 K)) =
      fun i => h⁻¹ • ((g i)⁻¹ • (none : P1 K)) := by
    ext i
    rw [mul_inv_rev, mul_smul]
  rw [heq, p1Cr_smul]

/-- The degree-3 `GL₂(K)` cross-ratio map into `PreBlochQ K`. -/
def gl2CrPre (K : Type) [Field K] [CharZero K] :
    GH (GL2 K) (-3) →ₗ[ℚ] PreBlochQ K :=
  evalCocycle3 (gl2CrFun (K := K)) gl2CrFun_mul (fun g => p1Cr_cocycle (fun i => (g i)⁻¹ • none))

/-! ### Descent of `wedgeMap` to `PreBlochQ K` and vanishing on `gl2CrPre` -/

/-- Shorthand for `ℚ ⊗[ℤ] Additive Kˣ`. -/
abbrev UK (K : Type) [Field K] := TensorProduct ℤ ℚ (Additive Kˣ)

/-- Shorthand for `UK K ⊗[ℚ] UK K`. -/
abbrev W2K (K : Type) [Field K] := TensorProduct ℚ (UK K) (UK K)

/-- Alternating wedge `a ⊗ b - b ⊗ a` in `W2K K`. -/
def wedgeUK (a b : UK K) : W2K K :=
  a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a

lemma wedgeUK_self (a : UK K) : wedgeUK a a = 0 := sub_self _
lemma wedgeUK_skew (a b : UK K) : wedgeUK b a = -wedgeUK a b := (neg_sub _ _).symm
lemma wedgeUK_add_left (a b c : UK K) : wedgeUK (a + b) c = wedgeUK a c + wedgeUK b c := by
  simp only [wedgeUK, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
lemma wedgeUK_add_right (a b c : UK K) : wedgeUK a (b + c) = wedgeUK a b + wedgeUK a c := by
  simp only [wedgeUK, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
lemma wedgeUK_sub_left (a b c : UK K) : wedgeUK (a - b) c = wedgeUK a c - wedgeUK b c := by
  simp only [wedgeUK, TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
lemma wedgeUK_sub_right (a b c : UK K) : wedgeUK a (b - c) = wedgeUK a b - wedgeUK a c := by
  simp only [wedgeUK, TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
lemma wedgeUK_neg_left (a b : UK K) : wedgeUK (-a) b = -wedgeUK a b := by
  simp only [wedgeUK, TensorProduct.neg_tmul, TensorProduct.tmul_neg]; abel
lemma wedgeUK_neg_right (a b : UK K) : wedgeUK a (-b) = -wedgeUK a b := by
  simp only [wedgeUK, TensorProduct.neg_tmul, TensorProduct.tmul_neg]; abel
lemma wedgeUK_smul_left (q : ℚ) (a b : UK K) : wedgeUK (q • a) b = q • wedgeUK a b := by
  simp only [wedgeUK, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
lemma wedgeUK_smul_right (q : ℚ) (a b : UK K) : wedgeUK a (q • b) = q • wedgeUK a b := by
  simp only [wedgeUK, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]

/-- Element `[x]` in `UK K` for `x ≠ 0` (and `0` for `x = 0` to keep formulas total). -/
def uK (x : K) : UK K := by
  classical exact if hx : x = 0 then 0 else unitTensor (Units.mk0 x hx)

lemma uK_ne_zero {x : K} (hx : x ≠ 0) : uK x = unitTensor (Units.mk0 x hx) := by
  classical exact dite_eq_right hx

lemma uK_one : uK (1 : K) = 0 := by
  rw [uK_ne_zero one_ne_zero, unitTensor]
  have : Units.mk0 (1 : K) one_ne_zero = 1 := Units.ext rfl
  rw [this]
  change (1 : ℚ) ⊗ₜ[ℤ] (0 : Additive Kˣ) = 0
  exact TensorProduct.tmul_zero _ _

lemma uK_neg_one : uK (-1 : K) = 0 := by
  have h2 : (2 : ℚ) • uK (-1 : K) = 0 := by
    rw [uK_ne_zero (neg_ne_zero.mpr one_ne_zero), unitTensor]
    change (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (-1 : K) _)) = 0
    rw [TensorProduct.smul_tmul']
    have h2z : (2 : ℚ) • (1 : ℚ) = (2 : ℤ) • (1 : ℚ) := by norm_num
    rw [h2z, TensorProduct.smul_tmul]
    have : (2 : ℤ) • Additive.ofMul (Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero)) = 0 := by
      apply Additive.toMul.injective
      apply Units.ext
      rw [toMul_zsmul, toMul_ofMul, toMul_zero, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one]
      norm_num
    rw [this, TensorProduct.tmul_zero]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma uK_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    uK (x * y) = uK x + uK y := by
  rw [uK_ne_zero (mul_ne_zero hx hy), uK_ne_zero hx, uK_ne_zero hy, unitTensor, unitTensor, unitTensor,
    ← TensorProduct.tmul_add]
  congr 1
  apply Additive.toMul.injective
  apply Units.ext
  rfl

lemma uK_neg {x : K} (hx : x ≠ 0) : uK (-x) = uK x := by
  rw [neg_eq_neg_one_mul, uK_mul (neg_ne_zero.mpr one_ne_zero) hx, uK_neg_one, zero_add]

lemma uK_inv {x : K} (hx : x ≠ 0) : uK x⁻¹ = -uK x := by
  have h := uK_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, uK_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma uK_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : uK (x / y) = uK x - uK y := by
  rw [div_eq_mul_inv, uK_mul hx (inv_ne_zero hy), uK_inv hy, sub_eq_add_neg]

/-- `wedgeMap` descends to `PreBlochQ K →ₗ[ℚ] W2K K`. -/
def wedgeMapQ (K : Type) [Field K] : PreBlochQ K →ₗ[ℚ] W2K K :=
  Submodule.liftQ (fiveTermPre K) (wedgeMap K) <| by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, hxy, rfl⟩
    exact fiveTermElem_mem_blochCycle x y hxy

@[simp] lemma wedgeMapQ_preBlochMk (z : Punc K) :
    wedgeMapQ K (preBlochMk z) = wedgeUK (uK z.1) (uK (1 - z.1)) := by
  change wedgeMap K (Finsupp.single z 1) = _
  simp only [wedgeMap, Finsupp.linearCombination_single, one_smul, wedgeTerm, wedgeUK,
    uK_ne_zero z.2.1, uK_ne_zero (sub_ne_zero.mpr z.2.2.symm)]

/-- Column vector `v(g) = g⁻¹ e₀ ∈ K² \ {0}`. -/
def gl2Vec (g : GL2 K) : Fin 2 → K :=
  gl2InvMat g *ᵥ ![1, 0]

lemma gl2Vec_ne_zero (g : GL2 K) : gl2Vec g ≠ 0 := by
  have h := gl2_mulVec_ne_zero g⁻¹ (p1Vec_ne_zero (none : P1 K))
  exact h

lemma p1Proj_gl2Vec (g : GL2 K) : p1Proj (gl2Vec g) = g⁻¹ • (none : P1 K) := rfl

lemma gl2Vec_mul (g h : GL2 K) : gl2Vec (g * h) = gl2InvMat h *ᵥ gl2Vec g := by
  unfold gl2Vec
  change (gl2InvMat h * gl2InvMat g) *ᵥ ![1, 0] = gl2InvMat h *ᵥ (gl2InvMat g *ᵥ ![1, 0])
  rw [Matrix.mulVec_mulVec]

lemma det2_gl2Vec_mul (g₁ g₂ h : GL2 K) :
    det2 (gl2Vec (g₁ * h)) (gl2Vec (g₂ * h)) = (gl2Mat h).det⁻¹ * det2 (gl2Vec g₁) (gl2Vec g₂) := by
  rw [gl2Vec_mul, gl2Vec_mul, det2_mulVec]
  congr 1
  have hmul : gl2InvMat h * gl2Mat h = 1 := h.inv_val
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact eq_inv_of_mul_eq_one_left hdet

/-- Ratio `λ` with `gl2Vec g₁ = λ • gl2Vec g₂` when `p1Proj (gl2Vec g₁) = p1Proj (gl2Vec g₂)`. -/
def gl2Ratio (g₁ g₂ : GL2 K) : K := by
  classical
  exact if gl2Vec g₂ 0 ≠ 0 then gl2Vec g₁ 0 / gl2Vec g₂ 0 else gl2Vec g₁ 1 / gl2Vec g₂ 1

lemma gl2Ratio_spec {g₁ g₂ : GL2 K} (h : (g₁)⁻¹ • (none : P1 K) = (g₂)⁻¹ • (none : P1 K)) :
    gl2Ratio g₁ g₂ ≠ 0 ∧ gl2Vec g₁ = gl2Ratio g₁ g₂ • gl2Vec g₂ := by
  classical
  have hdet : det2 (gl2Vec g₁) (gl2Vec g₂) = 0 :=
    (det2_eq_zero_iff_p1Proj_eq (gl2Vec_ne_zero g₁) (gl2Vec_ne_zero g₂)).mpr h
  obtain ⟨c₁, hc₁, hv₁⟩ := p1Vec_p1Proj (gl2Vec_ne_zero g₁)
  obtain ⟨c₂, hc₂, hv₂⟩ := p1Vec_p1Proj (gl2Vec_ne_zero g₂)
  rw [p1Proj_gl2Vec, h] at hv₁
  rw [p1Proj_gl2Vec] at hv₂
  have hvec : gl2Vec g₁ = (c₁ / c₂) • gl2Vec g₂ := by
    rw [hv₁, hv₂, smul_smul, div_mul_cancel₀ _ hc₂]
  have hrat : gl2Ratio g₁ g₂ = c₁ / c₂ := by
    unfold gl2Ratio
    split_ifs with h0
    · rw [hvec, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ h0]
    · have h1 : gl2Vec g₂ 1 ≠ 0 := by
        intro h1
        apply gl2Vec_ne_zero g₂
        ext i; fin_cases i
        · exact not_not.mp h0
        · exact h1
      rw [hvec, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ h1]
  rw [hrat]
  exact ⟨div_ne_zero hc₁ hc₂, hvec⟩

lemma gl2Ratio_mul {g₁ g₂ : GL2 K} (h : GL2 K)
    (heq : (g₁)⁻¹ • (none : P1 K) = (g₂)⁻¹ • (none : P1 K)) :
    gl2Ratio (g₁ * h) (g₂ * h) = gl2Ratio g₁ g₂ := by
  have heq' : (g₁ * h)⁻¹ • (none : P1 K) = (g₂ * h)⁻¹ • (none : P1 K) := by
    rw [mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, heq]
  obtain ⟨_, hv1⟩ := gl2Ratio_spec heq
  obtain ⟨_, hv2⟩ := gl2Ratio_spec heq'
  have hv3 : gl2Vec (g₁ * h) = gl2Ratio g₁ g₂ • gl2Vec (g₂ * h) := by
    rw [gl2Vec_mul, gl2Vec_mul, hv1, Matrix.mulVec_smul]
  have hsub : (gl2Ratio (g₁ * h) (g₂ * h) - gl2Ratio g₁ g₂) • gl2Vec (g₂ * h) = 0 := by
    rw [sub_smul, ← hv2, ← hv3, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (gl2Vec_ne_zero _))

lemma uK_gl2Ratio_antisymm {g₁ g₂ : GL2 K}
    (heq : (g₁)⁻¹ • (none : P1 K) = (g₂)⁻¹ • (none : P1 K)) :
    uK (gl2Ratio g₂ g₁) = -uK (gl2Ratio g₁ g₂) := by
  obtain ⟨hr1, hv1⟩ := gl2Ratio_spec heq
  obtain ⟨hr2, hv2⟩ := gl2Ratio_spec heq.symm
  have hmul : (gl2Ratio g₂ g₁ * gl2Ratio g₁ g₂ - 1) • gl2Vec g₂ = 0 := by
    rw [sub_smul, one_smul, mul_smul, ← hv1, ← hv2, sub_self]
  have h1 : gl2Ratio g₂ g₁ = (gl2Ratio g₁ g₂)⁻¹ :=
    eq_inv_of_mul_eq_one_left (sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right (gl2Vec_ne_zero _)))
  rw [h1, uK_inv hr1]

lemma uK_gl2Ratio_trans {g₁ g₂ g₃ : GL2 K}
    (h12 : (g₁)⁻¹ • (none : P1 K) = (g₂)⁻¹ • (none : P1 K))
    (h23 : (g₂)⁻¹ • (none : P1 K) = (g₃)⁻¹ • (none : P1 K)) :
    uK (gl2Ratio g₁ g₃) = uK (gl2Ratio g₁ g₂) + uK (gl2Ratio g₂ g₃) := by
  obtain ⟨hr12, hv12⟩ := gl2Ratio_spec h12
  obtain ⟨hr23, hv23⟩ := gl2Ratio_spec h23
  obtain ⟨_, hv13⟩ := gl2Ratio_spec (h12.trans h23)
  have hmul : (gl2Ratio g₁ g₃ - gl2Ratio g₁ g₂ * gl2Ratio g₂ g₃) • gl2Vec g₃ = 0 := by
    rw [sub_smul, mul_smul, ← hv23, ← hv12, ← hv13, sub_self]
  have heq : gl2Ratio g₁ g₃ = gl2Ratio g₁ g₂ * gl2Ratio g₂ g₃ :=
    sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right (gl2Vec_ne_zero _))
  rw [heq, uK_mul hr12 hr23]

/-- Helper shorthands for the explicit 2-cochain `betaGL2`. -/
private def dU (g₁ g₂ : GL2 K) : UK K := uK (det2 (gl2Vec g₁) (gl2Vec g₂))
private def lU (g₁ g₂ : GL2 K) : UK K := uK (gl2Ratio g₁ g₂)
private def detU (g : GL2 K) : UK K := uK (gl2Mat g).det

private lemma lU_antisymm {g₁ g₂ : GL2 K}
    (heq : (g₁)⁻¹ • (none : P1 K) = (g₂)⁻¹ • (none : P1 K)) :
    lU g₂ g₁ = -lU g₁ g₂ :=
  uK_gl2Ratio_antisymm heq

private lemma lU_trans {g₁ g₂ g₃ : GL2 K}
    (h12 : (g₁)⁻¹ • (none : P1 K) = (g₂)⁻¹ • (none : P1 K))
    (h23 : (g₂)⁻¹ • (none : P1 K) = (g₃)⁻¹ • (none : P1 K)) :
    lU g₁ g₃ = lU g₁ g₂ + lU g₂ g₃ :=
  uK_gl2Ratio_trans h12 h23

private lemma dU_symm (g₁ g₂ : GL2 K)
    (hne : (g₁)⁻¹ • (none : P1 K) ≠ (g₂)⁻¹ • (none : P1 K)) :
    dU g₂ g₁ = dU g₁ g₂ := by
  unfold dU
  rw [det2_antisymm]
  exact uK_neg (mt (det2_eq_zero_iff_p1Proj_eq (gl2Vec_ne_zero g₁) (gl2Vec_ne_zero g₂)).mp hne)

private lemma dU_mul (g₁ g₂ h : GL2 K)
    (hne : (g₁)⁻¹ • (none : P1 K) ≠ (g₂)⁻¹ • (none : P1 K)) :
    dU (g₁ * h) (g₂ * h) = dU g₁ g₂ - detU h := by
  unfold dU detU
  have hdet : (gl2Mat h).det ≠ 0 := h.det_ne_zero
  have hd : det2 (gl2Vec g₁) (gl2Vec g₂) ≠ 0 :=
    mt (det2_eq_zero_iff_p1Proj_eq (gl2Vec_ne_zero g₁) (gl2Vec_ne_zero g₂)).mp hne
  rw [det2_gl2Vec_mul, uK_mul (inv_ne_zero hdet) hd, uK_inv hdet]
  abel

private lemma detU_mul (g h : GL2 K) : detU (g * h) = detU g + detU h := by
  unfold detU
  have hg : (gl2Mat g).det ≠ 0 := g.det_ne_zero
  have hh : (gl2Mat h).det ≠ 0 := h.det_ne_zero
  change uK ((gl2Mat g * gl2Mat h).det) = _
  rw [Matrix.det_mul, uK_mul hg hh]

private lemma dU_prop_left {g₀ g₁ g₂ : GL2 K}
    (h01 : (g₀)⁻¹ • (none : P1 K) = (g₁)⁻¹ • (none : P1 K))
    (h12 : (g₁)⁻¹ • (none : P1 K) ≠ (g₂)⁻¹ • (none : P1 K)) :
    dU g₀ g₂ = lU g₀ g₁ + dU g₁ g₂ := by
  obtain ⟨hr, hv⟩ := gl2Ratio_spec h01
  have hd : det2 (gl2Vec g₁) (gl2Vec g₂) ≠ 0 :=
    mt (det2_eq_zero_iff_p1Proj_eq (gl2Vec_ne_zero g₁) (gl2Vec_ne_zero g₂)).mp h12
  unfold dU lU
  rw [hv, det2_smul_left, uK_mul hr hd]

/-- Three-argument form of the explicit `GL₂(K)`-invariant 2-cochain `β_G`. -/
def betaGL2' (g₀ g₁ g₂ : GL2 K) : W2K K := by
  classical
  let p₀ := g₀⁻¹ • (none : P1 K)
  let p₁ := g₁⁻¹ • (none : P1 K)
  let p₂ := g₂⁻¹ • (none : P1 K)
  exact
    if p₀ = p₁ then
      if p₁ = p₂ then
        -wedgeUK (lU g₀ g₁) (lU g₁ g₂) +
          ((1 / 2 : ℚ) • wedgeUK (lU g₁ g₂) (detU g₀ - detU g₁)) +
          ((1 / 2 : ℚ) • wedgeUK (lU g₀ g₁) (detU g₂ - detU g₁))
      else
        -wedgeUK (lU g₀ g₁) (dU g₁ g₂ + (1 / 2 : ℚ) • (detU g₀ + detU g₁))
    else if p₁ = p₂ then
      -wedgeUK (lU g₁ g₂) (dU g₂ g₀ + (1 / 2 : ℚ) • (detU g₁ + detU g₂))
    else if p₂ = p₀ then
      -wedgeUK (lU g₂ g₀) (dU g₀ g₁ + (1 / 2 : ℚ) • (detU g₂ + detU g₀))
    else
      wedgeUK (dU g₀ g₁) (dU g₁ g₂) +
        wedgeUK (dU g₁ g₂) (dU g₀ g₂) +
        wedgeUK (dU g₀ g₂) (dU g₀ g₁)

/-- Explicit `GL₂(K)`-invariant 2-cochain `β_G : (GL₂(K))³ → ⋀² Kˣ_ℚ` whose coboundary
equals `wedgeMapQ ∘ gl2CrFun` on EVERY 4-tuple (generic and degenerate). -/
def betaGL2 (g : Fin 3 → GL2 K) : W2K K :=
  betaGL2' (g 0) (g 1) (g 2)

lemma betaGL2'_mul (g₀ g₁ g₂ h : GL2 K) :
    betaGL2' (g₀ * h) (g₁ * h) (g₂ * h) = betaGL2' g₀ g₁ g₂ := by
  classical
  have hp : ∀ a b : GL2 K, ((a * h)⁻¹ • (none : P1 K) = (b * h)⁻¹ • (none : P1 K)) ↔
      (a⁻¹ • (none : P1 K) = b⁻¹ • (none : P1 K)) := by
    intro a b
    simp only [mul_inv_rev, mul_smul]
    exact (MulAction.injective h⁻¹).eq_iff
  unfold betaGL2'
  dsimp only
  simp only [hp]
  split_ifs with h01 h12 h12' h20
  · simp only [lU, gl2Ratio_mul h h01, gl2Ratio_mul h h12, detU_mul]
    have e1 : detU g₀ + detU h - (detU g₁ + detU h) = detU g₀ - detU g₁ := by abel
    have e2 : detU g₂ + detU h - (detU g₁ + detU h) = detU g₂ - detU g₁ := by abel
    rw [e1, e2]
  · simp only [lU, gl2Ratio_mul h h01, dU_mul _ _ h h12, detU_mul]
    have e : dU g₁ g₂ - detU h + (1 / 2 : ℚ) • (detU g₀ + detU h + (detU g₁ + detU h)) =
        dU g₁ g₂ + (1 / 2 : ℚ) • (detU g₀ + detU g₁) := by module
    rw [e]
  · have h20' : g₂⁻¹ • (none : P1 K) ≠ g₀⁻¹ • (none : P1 K) := fun e => h01 (e.symm.trans h12'.symm)
    simp only [lU, gl2Ratio_mul h h12', dU_mul _ _ h h20', detU_mul]
    have e : dU g₂ g₀ - detU h + (1 / 2 : ℚ) • (detU g₁ + detU h + (detU g₂ + detU h)) =
        dU g₂ g₀ + (1 / 2 : ℚ) • (detU g₁ + detU g₂) := by module
    rw [e]
  · simp only [lU, gl2Ratio_mul h h20, dU_mul _ _ h h01, detU_mul]
    have e : dU g₀ g₁ - detU h + (1 / 2 : ℚ) • (detU g₂ + detU h + (detU g₀ + detU h)) =
        dU g₀ g₁ + (1 / 2 : ℚ) • (detU g₂ + detU g₀) := by module
    rw [e]
  · have h02 : g₀⁻¹ • (none : P1 K) ≠ g₂⁻¹ • (none : P1 K) := Ne.symm h20
    rw [dU_mul _ _ h h01, dU_mul _ _ h h12', dU_mul _ _ h h02]
    simp only [wedgeUK_sub_left, wedgeUK_sub_right, wedgeUK_self]
    have s1 := wedgeUK_skew (dU g₀ g₁) (detU h)
    have s2 := wedgeUK_skew (dU g₁ g₂) (detU h)
    have s3 := wedgeUK_skew (dU g₀ g₂) (detU h)
    rw [s1, s2, s3]; abel

lemma betaGL2_mul (g : Fin 3 → GL2 K) (h : GL2 K) :
    betaGL2 (fun i => g i * h) = betaGL2 g :=
  betaGL2'_mul (g 0) (g 1) (g 2) h

lemma betaGL2'_swap01 (g₀ g₁ g₂ : GL2 K) :
    betaGL2' g₁ g₀ g₂ = -betaGL2' g₀ g₁ g₂ := by
  classical
  unfold betaGL2'
  dsimp only
  by_cases h01 : g₀⁻¹ • (none : P1 K) = g₁⁻¹ • (none : P1 K)
  · have h10 : g₁⁻¹ • (none : P1 K) = g₀⁻¹ • (none : P1 K) := h01.symm
    by_cases h12 : g₁⁻¹ • (none : P1 K) = g₂⁻¹ • (none : P1 K)
    · have h02 : g₀⁻¹ • (none : P1 K) = g₂⁻¹ • (none : P1 K) := h01.trans h12
      rw [ite_eq_left h10, ite_eq_left h02, ite_eq_left h01, ite_eq_left h12]
      rw [lU_antisymm h01, lU_trans h01 h12]
      simp only [wedgeUK_neg_left, wedgeUK_add_right, wedgeUK_add_left, wedgeUK_self,
        wedgeUK_sub_right, smul_add, smul_sub, smul_neg]
      module
    · have h02 : g₀⁻¹ • (none : P1 K) ≠ g₂⁻¹ • (none : P1 K) := fun e => h12 (h01.symm.trans e)
      rw [ite_eq_left h10, ite_eq_right h02, ite_eq_left h01, ite_eq_right h12]
      rw [lU_antisymm h01, dU_prop_left h01 h12, wedgeUK_neg_left, add_comm (detU g₁) (detU g₀)]
      simp only [wedgeUK_add_right, wedgeUK_self]
      abel
  · have h10 : g₁⁻¹ • (none : P1 K) ≠ g₀⁻¹ • (none : P1 K) := Ne.symm h01
    by_cases h12 : g₁⁻¹ • (none : P1 K) = g₂⁻¹ • (none : P1 K)
    · have h02 : g₀⁻¹ • (none : P1 K) ≠ g₂⁻¹ • (none : P1 K) := fun e => h01 (e.trans h12.symm)
      have h21 : g₂⁻¹ • (none : P1 K) = g₁⁻¹ • (none : P1 K) := h12.symm
      rw [ite_eq_right h10, ite_eq_right h02, ite_eq_left h21, ite_eq_right h01, ite_eq_left h12]
      rw [lU_antisymm h12, dU_symm g₀ g₁ h01, dU_prop_left h21 h10, dU_symm g₀ g₁ h01,
        lU_antisymm h12, add_comm (detU g₂) (detU g₁)]
      simp only [wedgeUK_neg_left, wedgeUK_add_right, wedgeUK_neg_right, wedgeUK_self]
      abel
    · by_cases h20 : g₂⁻¹ • (none : P1 K) = g₀⁻¹ • (none : P1 K)
      · have h02 : g₀⁻¹ • (none : P1 K) = g₂⁻¹ • (none : P1 K) := h20.symm
        rw [ite_eq_right h10, ite_eq_left h02, ite_eq_right h01, ite_eq_right h12, ite_eq_left h20]
        rw [lU_antisymm h20, dU_prop_left h20 h01, add_comm (detU g₀) (detU g₂)]
        simp only [wedgeUK_neg_left, wedgeUK_add_right, wedgeUK_self]
        abel
      · have h02 : g₀⁻¹ • (none : P1 K) ≠ g₂⁻¹ • (none : P1 K) := Ne.symm h20
        have h21 : g₂⁻¹ • (none : P1 K) ≠ g₁⁻¹ • (none : P1 K) := Ne.symm h12
        rw [ite_eq_right h10, ite_eq_right h02, ite_eq_right h21, ite_eq_right h01,
          ite_eq_right h12, ite_eq_right h20]
        rw [dU_symm g₀ g₁ h01,
          wedgeUK_skew (dU g₀ g₁) (dU g₀ g₂),
          wedgeUK_skew (dU g₀ g₂) (dU g₁ g₂),
          wedgeUK_skew (dU g₁ g₂) (dU g₀ g₁)]
        abel

lemma betaGL2'_cycle (g₀ g₁ g₂ : GL2 K) :
    betaGL2' g₁ g₂ g₀ = betaGL2' g₀ g₁ g₂ := by
  classical
  unfold betaGL2'
  dsimp only
  by_cases h01 : g₀⁻¹ • (none : P1 K) = g₁⁻¹ • (none : P1 K)
  · by_cases h12 : g₁⁻¹ • (none : P1 K) = g₂⁻¹ • (none : P1 K)
    · have h20 : g₂⁻¹ • (none : P1 K) = g₀⁻¹ • (none : P1 K) := (h01.trans h12).symm
      rw [ite_eq_left h12, ite_eq_left h20, ite_eq_left h01, ite_eq_left h12]
      have hl20 : lU g₂ g₀ = -(lU g₀ g₁ + lU g₁ g₂) := by
        rw [lU_antisymm (h01.trans h12), lU_trans h01 h12]
      rw [hl20]
      have s1 := wedgeUK_skew (lU g₀ g₁) (lU g₁ g₂)
      simp only [wedgeUK_neg_left, wedgeUK_neg_right, wedgeUK_add_left, wedgeUK_add_right,
        wedgeUK_sub_right, wedgeUK_self, smul_add, smul_sub, smul_neg, s1]
      module
    · have h20 : g₂⁻¹ • (none : P1 K) ≠ g₀⁻¹ • (none : P1 K) := fun e => h12 (h01.symm.trans e.symm)
      rw [ite_eq_right h12, ite_eq_right h20, ite_eq_left h01, ite_eq_left h01, ite_eq_right h12]
  · by_cases h12 : g₁⁻¹ • (none : P1 K) = g₂⁻¹ • (none : P1 K)
    · have h20 : g₂⁻¹ • (none : P1 K) ≠ g₀⁻¹ • (none : P1 K) := fun e => h01 (e.symm.trans h12.symm)
      rw [ite_eq_left h12, ite_eq_right h20, ite_eq_right h01, ite_eq_left h12]
    · by_cases h20 : g₂⁻¹ • (none : P1 K) = g₀⁻¹ • (none : P1 K)
      · rw [ite_eq_right h12, ite_eq_left h20, ite_eq_right h01, ite_eq_right h12, ite_eq_left h20]
      · rw [ite_eq_right h12, ite_eq_right h20, ite_eq_right h01,
          ite_eq_right h01, ite_eq_right h12, ite_eq_right h20]
        rw [dU_symm g₀ g₂ (Ne.symm h20), dU_symm g₀ g₁ h01]
        abel

/-- Exact coboundary identity: `wedgeMapQ ∘ gl2CrFun = ∂ betaGL2` on ALL 4-tuples of `GL₂(K)`. -/
lemma wedgeMapQ_gl2CrFun [CharZero K] (g : Fin 4 → GL2 K) :
    wedgeMapQ K (gl2CrFun g) =
      betaGL2 (g ∘ (0 : Fin 4).succAbove) - betaGL2 (g ∘ (1 : Fin 4).succAbove) +
        betaGL2 (g ∘ (2 : Fin 4).succAbove) - betaGL2 (g ∘ (3 : Fin 4).succAbove) := by
  classical
  let dBeta (f : Fin 4 → GL2 K) : W2K K :=
    betaGL2' (f 1) (f 2) (f 3) - betaGL2' (f 0) (f 2) (f 3) +
      betaGL2' (f 0) (f 1) (f 3) - betaGL2' (f 0) (f 1) (f 2)
  change wedgeMapQ K (gl2CrFun g) = dBeta g
  have hswap12 : ∀ a b c : GL2 K, betaGL2' a c b = -betaGL2' a b c := by
    intro a b c
    calc betaGL2' a c b = betaGL2' c b a := (betaGL2'_cycle a c b).symm
      _ = -betaGL2' b c a := betaGL2'_swap01 b c a
      _ = -betaGL2' a b c := by rw [← betaGL2'_cycle a b c]
  have hd_swap01 : ∀ f : Fin 4 → GL2 K, dBeta (f ∘ Equiv.swap 0 1) = -dBeta f := by
    intro f
    change betaGL2' (f 0) (f 2) (f 3) - betaGL2' (f 1) (f 2) (f 3) +
        betaGL2' (f 1) (f 0) (f 3) - betaGL2' (f 1) (f 0) (f 2) = -dBeta f
    rw [betaGL2'_swap01 (f 0) (f 1) (f 3), betaGL2'_swap01 (f 0) (f 1) (f 2)]
    dsimp only [dBeta]; abel
  have hd_swap12 : ∀ f : Fin 4 → GL2 K, dBeta (f ∘ Equiv.swap 1 2) = -dBeta f := by
    intro f
    change betaGL2' (f 2) (f 1) (f 3) - betaGL2' (f 0) (f 1) (f 3) +
        betaGL2' (f 0) (f 2) (f 3) - betaGL2' (f 0) (f 2) (f 1) = -dBeta f
    rw [betaGL2'_swap01 (f 1) (f 2) (f 3), hswap12 (f 0) (f 1) (f 2)]
    dsimp only [dBeta]; abel
  have hd_swap23 : ∀ f : Fin 4 → GL2 K, dBeta (f ∘ Equiv.swap 2 3) = -dBeta f := by
    intro f
    change betaGL2' (f 1) (f 3) (f 2) - betaGL2' (f 0) (f 3) (f 2) +
        betaGL2' (f 0) (f 1) (f 2) - betaGL2' (f 0) (f 1) (f 3) = -dBeta f
    rw [hswap12 (f 1) (f 2) (f 3), hswap12 (f 0) (f 2) (f 3)]
    dsimp only [dBeta]; abel
  have hcase_eq01 : ∀ f : Fin 4 → GL2 K,
      (f 0)⁻¹ • (none : P1 K) = (f 1)⁻¹ • (none : P1 K) → dBeta f = 0 := by
    intro f h01
    simp only [dBeta]
    by_cases h12 : (f 1)⁻¹ • (none : P1 K) = (f 2)⁻¹ • (none : P1 K)
    · have h02 : (f 0)⁻¹ • (none : P1 K) = (f 2)⁻¹ • (none : P1 K) := h01.trans h12
      by_cases h23 : (f 2)⁻¹ • (none : P1 K) = (f 3)⁻¹ • (none : P1 K)
      · have h13 : (f 1)⁻¹ • (none : P1 K) = (f 3)⁻¹ • (none : P1 K) := h12.trans h23
        have h03 : (f 0)⁻¹ • (none : P1 K) = (f 3)⁻¹ • (none : P1 K) := h02.trans h23
        unfold betaGL2'; dsimp only
        rw [ite_eq_left h12, ite_eq_left h23, ite_eq_left h02, ite_eq_left h23,
          ite_eq_left h01, ite_eq_left h13, ite_eq_left h01, ite_eq_left h12]
        rw [lU_trans h01 h12, lU_trans h12 h23]
        simp only [wedgeUK_add_left, wedgeUK_add_right, wedgeUK_sub_right, smul_add, smul_sub]
        module
      · have h13 : (f 1)⁻¹ • (none : P1 K) ≠ (f 3)⁻¹ • (none : P1 K) := fun e => h23 (h12.symm.trans e)
        have h03 : (f 0)⁻¹ • (none : P1 K) ≠ (f 3)⁻¹ • (none : P1 K) := fun e => h23 (h02.symm.trans e)
        unfold betaGL2'; dsimp only
        rw [ite_eq_left h12, ite_eq_right h23, ite_eq_left h02, ite_eq_right h23,
          ite_eq_left h01, ite_eq_right h13, ite_eq_left h01, ite_eq_left h12]
        rw [lU_trans h01 h12, dU_prop_left h12 h23]
        simp only [wedgeUK_add_left, wedgeUK_add_right, wedgeUK_sub_right, wedgeUK_smul_right,
          smul_add, smul_sub]
        module
    · have h02 : (f 0)⁻¹ • (none : P1 K) ≠ (f 2)⁻¹ • (none : P1 K) := fun e => h12 (h01.symm.trans e)
      by_cases h23 : (f 2)⁻¹ • (none : P1 K) = (f 3)⁻¹ • (none : P1 K)
      · have h13 : (f 1)⁻¹ • (none : P1 K) ≠ (f 3)⁻¹ • (none : P1 K) := fun e => h12 (e.trans h23.symm)
        have h03 : (f 0)⁻¹ • (none : P1 K) ≠ (f 3)⁻¹ • (none : P1 K) := fun e => h02 (e.trans h23.symm)
        have h31 : (f 3)⁻¹ • (none : P1 K) ≠ (f 1)⁻¹ • (none : P1 K) := Ne.symm h13
        unfold betaGL2'; dsimp only
        rw [ite_eq_right h12, ite_eq_left h23, ite_eq_right h02, ite_eq_left h23,
          ite_eq_left h01, ite_eq_right h13, ite_eq_left h01, ite_eq_right h12]
        rw [dU_symm (f 0) (f 3) h03, dU_symm (f 1) (f 3) h13,
          dU_prop_left h01 h13, dU_symm (f 2) (f 1) (Ne.symm h12),
          dU_prop_left h23 h31, dU_symm (f 1) (f 3) h13]
        have s := wedgeUK_skew (lU (f 0) (f 1)) (lU (f 2) (f 3))
        simp only [wedgeUK_add_right, s]
        abel
      · by_cases h13 : (f 1)⁻¹ • (none : P1 K) = (f 3)⁻¹ • (none : P1 K)
        · have h03 : (f 0)⁻¹ • (none : P1 K) = (f 3)⁻¹ • (none : P1 K) := h01.trans h13
          have h31 : (f 3)⁻¹ • (none : P1 K) = (f 1)⁻¹ • (none : P1 K) := h13.symm
          have h30 : (f 3)⁻¹ • (none : P1 K) = (f 0)⁻¹ • (none : P1 K) := h03.symm
          unfold betaGL2'; dsimp only
          rw [ite_eq_right h12, ite_eq_right h23, ite_eq_left h31, ite_eq_right h02,
            ite_eq_right h23, ite_eq_left h30, ite_eq_left h01, ite_eq_left h13,
            ite_eq_left h01, ite_eq_right h12]
          rw [lU_antisymm h13, lU_antisymm h03, lU_trans h01 h13, dU_prop_left h01 h12]
          simp only [neg_add, wedgeUK, TensorProduct.add_tmul, TensorProduct.tmul_add,
            TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.neg_tmul,
            TensorProduct.tmul_neg, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
            smul_add, smul_sub, smul_neg]
          module
        · have h03 : (f 0)⁻¹ • (none : P1 K) ≠ (f 3)⁻¹ • (none : P1 K) := fun e => h13 (h01.symm.trans e)
          have h31 : (f 3)⁻¹ • (none : P1 K) ≠ (f 1)⁻¹ • (none : P1 K) := Ne.symm h13
          have h30 : (f 3)⁻¹ • (none : P1 K) ≠ (f 0)⁻¹ • (none : P1 K) := Ne.symm h03
          unfold betaGL2'; dsimp only
          rw [ite_eq_right h12, ite_eq_right h23, ite_eq_right h31, ite_eq_right h02,
            ite_eq_right h23, ite_eq_right h30, ite_eq_left h01, ite_eq_right h13,
            ite_eq_left h01, ite_eq_right h12]
          rw [dU_prop_left h01 h12, dU_prop_left h01 h13]
          have s2 := wedgeUK_skew (lU (f 0) (f 1)) (dU (f 1) (f 3))
          have s3 := wedgeUK_skew (lU (f 0) (f 1)) (dU (f 2) (f 3))
          simp only [wedgeUK_add_left, wedgeUK_add_right, wedgeUK_self, s2, s3]
          abel
  by_cases hinj : Function.Injective (fun i => (g i)⁻¹ • (none : P1 K))
  · have hne : ∀ i j : Fin 4, i ≠ j → (g i)⁻¹ • (none : P1 K) ≠ (g j)⁻¹ • (none : P1 K) :=
      fun _ _ h => hinj.ne h
    have hdet_ne : ∀ i j : Fin 4, i ≠ j → det2 (gl2Vec (g i)) (gl2Vec (g j)) ≠ 0 :=
      fun i j h => mt (det2_eq_zero_iff_p1Proj_eq (gl2Vec_ne_zero _) (gl2Vec_ne_zero _)).mp (hne i j h)
    have hcr : gl2CrFun g = preBlochMk (p1CrossRatio (fun i => (g i)⁻¹ • none) hinj) :=
      p1Cr_injective hinj
    rw [hcr, wedgeMapQ_preBlochMk]
    have hvec : ∀ i : Fin 4, ∃ c : K, c ≠ 0 ∧ gl2Vec (g i) = c • p1Vec ((g i)⁻¹ • none) :=
      fun i => p1Vec_p1Proj (gl2Vec_ne_zero (g i))
    choose c hc hceq using hvec
    have hdet_vec : ∀ i j : Fin 4,
        det2 (gl2Vec (g i)) (gl2Vec (g j)) = c i * c j * det2 (p1Vec ((g i)⁻¹ • none)) (p1Vec ((g j)⁻¹ • none)) := by
      intro i j
      rw [hceq i, hceq j, det2_smul_left, det2_smul_right, mul_assoc]
    have hr_val : (p1CrossRatio (fun i => (g i)⁻¹ • none) hinj).1 =
        (det2 (gl2Vec (g 0)) (gl2Vec (g 3)) * det2 (gl2Vec (g 1)) (gl2Vec (g 2))) /
        (det2 (gl2Vec (g 0)) (gl2Vec (g 2)) * det2 (gl2Vec (g 1)) (gl2Vec (g 3))) := by
      change (det2 (p1Vec ((g 0)⁻¹ • none)) (p1Vec ((g 3)⁻¹ • none)) *
          det2 (p1Vec ((g 1)⁻¹ • none)) (p1Vec ((g 2)⁻¹ • none))) /
        (det2 (p1Vec ((g 0)⁻¹ • none)) (p1Vec ((g 2)⁻¹ • none)) *
          det2 (p1Vec ((g 1)⁻¹ • none)) (p1Vec ((g 3)⁻¹ • none))) = _
      rw [hdet_vec 0 3, hdet_vec 1 2, hdet_vec 0 2, hdet_vec 1 3]
      have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
      field_simp [hc0, hc1, hc2, hc3]
    have h1r_val : 1 - (p1CrossRatio (fun i => (g i)⁻¹ • none) hinj).1 =
        (det2 (gl2Vec (g 0)) (gl2Vec (g 1)) * det2 (gl2Vec (g 2)) (gl2Vec (g 3))) /
        (det2 (gl2Vec (g 0)) (gl2Vec (g 2)) * det2 (gl2Vec (g 1)) (gl2Vec (g 3))) := by
      rw [hr_val]
      have hden : det2 (gl2Vec (g 0)) (gl2Vec (g 2)) * det2 (gl2Vec (g 1)) (gl2Vec (g 3)) ≠ 0 :=
        mul_ne_zero (hdet_ne 0 2 (by decide)) (hdet_ne 1 3 (by decide))
      rw [one_sub_div hden]
      congr 1
      have hpl := plucker2 (gl2Vec (g 0)) (gl2Vec (g 1)) (gl2Vec (g 2)) (gl2Vec (g 3))
      linear_combination -hpl
    rw [h1r_val, hr_val,
      uK_div (mul_ne_zero (hdet_ne 0 3 (by decide)) (hdet_ne 1 2 (by decide)))
        (mul_ne_zero (hdet_ne 0 2 (by decide)) (hdet_ne 1 3 (by decide))),
      uK_div (mul_ne_zero (hdet_ne 0 1 (by decide)) (hdet_ne 2 3 (by decide)))
        (mul_ne_zero (hdet_ne 0 2 (by decide)) (hdet_ne 1 3 (by decide))),
      uK_mul (hdet_ne 0 3 (by decide)) (hdet_ne 1 2 (by decide)),
      uK_mul (hdet_ne 0 2 (by decide)) (hdet_ne 1 3 (by decide)),
      uK_mul (hdet_ne 0 1 (by decide)) (hdet_ne 2 3 (by decide))]
    simp only [dBeta]
    unfold betaGL2'; dsimp only
    simp only [hne 0 1 (by decide), hne 0 2 (by decide),
      hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide),
      hne 2 0 (by decide), hne 3 0 (by decide), hne 3 1 (by decide), ↓reduceIte]
    change wedgeUK (dU (g 0) (g 3) + dU (g 1) (g 2) - (dU (g 0) (g 2) + dU (g 1) (g 3)))
        (dU (g 0) (g 1) + dU (g 2) (g 3) - (dU (g 0) (g 2) + dU (g 1) (g 3))) = _
    simp only [wedgeUK, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  · rw [show gl2CrFun g = 0 from p1Cr_not_injective hinj, map_zero]
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have hex : ∃ a b : Fin 4, a < b ∧ (g a)⁻¹ • (none : P1 K) = (g b)⁻¹ • (none : P1 K) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, hlt, hab⟩
      · exact ⟨b, a, hgt, hab.symm⟩
    obtain ⟨a, b, hab, heq⟩ := hex
    symm
    fin_cases a <;> fin_cases b <;> simp only [Fin.mk_lt_mk] at hab <;> try omega
    · exact hcase_eq01 g heq
    · have h := hd_swap12 g
      have h0 := hcase_eq01 (g ∘ Equiv.swap 1 2) heq
      rw [h0] at h; exact neg_eq_zero.mp h.symm
    · have h1 := hd_swap23 g
      have h2 := hd_swap12 (g ∘ Equiv.swap 2 3)
      have h0 := hcase_eq01 ((g ∘ Equiv.swap 2 3) ∘ Equiv.swap 1 2) heq
      rw [h0] at h2; rw [neg_eq_zero.mp h2.symm] at h1; exact neg_eq_zero.mp h1.symm
    · have h := hd_swap01 g
      have h2 := hd_swap12 (g ∘ Equiv.swap 0 1)
      have h0 := hcase_eq01 ((g ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2) heq
      rw [h0] at h2; rw [neg_eq_zero.mp h2.symm] at h; exact neg_eq_zero.mp h.symm
    · have h1 := hd_swap01 g
      have h2 := hd_swap23 (g ∘ Equiv.swap 0 1)
      have h3 := hd_swap12 ((g ∘ Equiv.swap 0 1) ∘ Equiv.swap 2 3)
      have h0 := hcase_eq01 (((g ∘ Equiv.swap 0 1) ∘ Equiv.swap 2 3) ∘ Equiv.swap 1 2) heq
      rw [h0] at h3; rw [neg_eq_zero.mp h3.symm] at h2
      rw [neg_eq_zero.mp h2.symm] at h1; exact neg_eq_zero.mp h1.symm
    · have h1 := hd_swap12 g
      have h2 := hd_swap01 (g ∘ Equiv.swap 1 2)
      have h3 := hd_swap23 ((g ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1)
      have h4 := hd_swap12 (((g ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1) ∘ Equiv.swap 2 3)
      have h0 := hcase_eq01 ((((g ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1) ∘ Equiv.swap 2 3) ∘ Equiv.swap 1 2) heq
      rw [h0] at h4; rw [neg_eq_zero.mp h4.symm] at h3
      rw [neg_eq_zero.mp h3.symm] at h2; rw [neg_eq_zero.mp h2.symm] at h1
      exact neg_eq_zero.mp h1.symm

lemma gl2CrFun_cocycle [CharZero K] (g : Fin 5 → GL2 K) :
    gl2CrFun (g ∘ (0 : Fin 5).succAbove) - gl2CrFun (g ∘ (1 : Fin 5).succAbove) +
      gl2CrFun (g ∘ (2 : Fin 5).succAbove) - gl2CrFun (g ∘ (3 : Fin 5).succAbove) +
      gl2CrFun (g ∘ (4 : Fin 5).succAbove) = 0 :=
  p1Cr_cocycle (fun i => (g i)⁻¹ • none)

/-- `wedgeMapQ` vanishes identically on the image of `gl2CrPre K`. -/
lemma wedgeMapQ_gl2CrPre [CharZero K] (x : GH (GL2 K) (-3)) :
    wedgeMapQ K (gl2CrPre K x) = 0 := by
  obtain ⟨z, hz, rfl⟩ := cl_surj x
  have hmk : (Chains (GL2 K)).cl z = mkCycle3 z hz := rfl
  have hgl : gl2CrPre K (mkCycle3 z hz) = evalChain3 (gl2CrFun (K := K)) z :=
    evalCocycle3_mkCycle3 (gl2CrFun (K := K)) gl2CrFun_mul gl2CrFun_cocycle z hz
  rw [hmk, hgl]
  let ev2 : (Chains (GL2 K)).E (-2) →+ W2K K :=
    Tuple.desc fun {n} hn v =>
      match n, hn with
      | 2, _ => LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ (W2K K) (betaGL2 v))
  have hev2_single : ∀ (v : Fin 3 → GL2 K) (q : ℚ),
      ev2 (barTuple2 v q) = q • betaGL2 v := by
    intro v q
    exact Tuple.desc_single _ rfl v q fun h => by
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, betaGL2_mul]
  have hcomp : ∀ c : (Chains (GL2 K)).E (-3),
      wedgeMapQ K (evalChain3 (gl2CrFun (K := K)) c) = ev2 ((Chains (GL2 K)).d rfl c) := by
    intro c
    induction c using Tuple.induction with
    | zero => simp
    | add a b iha ihb => simp only [map_add, iha, ihb]
    | single n hn v q =>
      obtain rfl : n = 3 := by omega
      change wedgeMapQ K (evalChain3 (gl2CrFun (K := K)) (barTuple3 v q)) =
        ev2 ((Chains (GL2 K)).d rfl (barTuple3 v q))
      rw [evalChain3_barTuple3 _ gl2CrFun_mul, map_smul, wedgeMapQ_gl2CrFun, d_barTuple3,
        map_sub, map_add, map_sub, hev2_single, hev2_single, hev2_single, hev2_single]
      module
  rw [hcomp z, hz.d_zero, map_zero]

/-- Lift any element of `ker(wedgeMapQ K)` uniquely to `BlochGroup K`. -/
def preBlochQToBloch (y : PreBlochQ K) (hy : wedgeMapQ K y = 0) : BlochGroup K :=
  let hsurj := Submodule.Quotient.mk_surjective (fiveTermPre K) y
  let c : PreBloch K := Classical.choose hsurj
  have hc_eq : (Submodule.Quotient.mk c : PreBlochQ K) = y := Classical.choose_spec hsurj
  have hc : c ∈ BlochCycle K := by
    rw [BlochCycle, LinearMap.mem_ker]
    change wedgeMapQ K (Submodule.Quotient.mk c) = 0
    rw [hc_eq]
    exact hy
  Submodule.Quotient.mk ⟨c, hc⟩

lemma blochGroupToPreBlochQ_preBlochQToBloch (y : PreBlochQ K) (hy : wedgeMapQ K y = 0) :
    blochGroupToPreBlochQ K (preBlochQToBloch y hy) = y :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective (fiveTermPre K) y)

/-- The degree-3 `GL₂(K)` cross-ratio map `crMap K : GH (GL (Rows 1) K) (-3) →ₗ[ℚ] BlochGroup K`,
uniquely characterized by `blochGroupToPreBlochQ K (crMap K x) = gl2CrPre K x`. -/
def crMap (K : Type) [Field K] [CharZero K] :
    GH (GL (Rows 1) K) (-3) →ₗ[ℚ] BlochGroup K where
  toFun x := preBlochQToBloch (gl2CrPre K x) (wedgeMapQ_gl2CrPre x)
  map_add' x y := by
    apply blochGroupToPreBlochQ_injective K
    rw [blochGroupToPreBlochQ_preBlochQToBloch, map_add (blochGroupToPreBlochQ K),
      blochGroupToPreBlochQ_preBlochQToBloch, blochGroupToPreBlochQ_preBlochQToBloch, map_add]
  map_smul' q x := by
    apply blochGroupToPreBlochQ_injective K
    rw [blochGroupToPreBlochQ_preBlochQToBloch, map_smul (blochGroupToPreBlochQ K),
      RingHom.id_apply, blochGroupToPreBlochQ_preBlochQToBloch, map_smul]

lemma blochGroupToPreBlochQ_crMap [CharZero K] (x : GH (GL (Rows 1) K) (-3)) :
    blochGroupToPreBlochQ K (crMap K x) = gl2CrPre K x :=
  blochGroupToPreBlochQ_preBlochQToBloch (gl2CrPre K x) (wedgeMapQ_gl2CrPre x)

end P1Action

/-! ## Section 2: Abelian `H₂` Injectivity (`GH A (-2) ↪ ⋀² A_ℚ`) -/

section AbelianH2

/-- Rationalization `ℚ ⊗_ℤ Additive A` of a commutative group `A`. -/
abbrev UA (A : Type) [CommGroup A] := TensorProduct ℤ ℚ (Additive A)

/-- Exterior square target `(ℚ ⊗_ℤ Additive A) ⊗_ℚ (ℚ ⊗_ℤ Additive A)`. -/
abbrev W2A (A : Type) [CommGroup A] := TensorProduct ℚ (UA A) (UA A)

/-- Canonical element `[a] = 1 ⊗ a` in `UA A`. -/
def uA {A : Type} [CommGroup A] (a : A) : UA A :=
  (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a

/-- Alternating wedge `x ⊗ y - y ⊗ x` in `W2A A`. -/
def wedgeUA {A : Type} [CommGroup A] (x y : UA A) : W2A A :=
  x ⊗ₜ[ℚ] y - y ⊗ₜ[ℚ] x

lemma uA_one {A : Type} [CommGroup A] : uA (1 : A) = 0 := by
  unfold uA
  change (1 : ℚ) ⊗ₜ[ℤ] (0 : Additive A) = 0
  exact TensorProduct.tmul_zero _ _

lemma uA_mul {A : Type} [CommGroup A] (a b : A) : uA (a * b) = uA a + uA b := by
  unfold uA
  rw [← TensorProduct.tmul_add]
  rfl

lemma uA_inv {A : Type} [CommGroup A] (a : A) : uA a⁻¹ = -uA a := by
  have h := uA_mul a a⁻¹
  rw [mul_inv_cancel, uA_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma uA_zpow {A : Type} [CommGroup A] (a : A) (n : ℤ) : uA (a ^ n) = (n : ℚ) • uA a := by
  unfold uA
  have h1 : Additive.ofMul (a ^ n) = n • Additive.ofMul a := rfl
  rw [h1, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

/-- Functorial map `UA A →ₗ[ℚ] UA B` induced by a group homomorphism `φ : A →* B`. -/
def mapUA {A B : Type} [CommGroup A] [CommGroup B] (φ : A →* B) : UA A →ₗ[ℚ] UA B :=
  LinearMap.baseChange ℚ (MonoidHom.toAdditive φ).toIntLinearMap

@[simp] lemma mapUA_uA {A B : Type} [CommGroup A] [CommGroup B] (φ : A →* B) (a : A) :
    mapUA φ (uA a) = uA (φ a) := by
  unfold mapUA uA
  rw [LinearMap.baseChange_tmul]
  rfl

/-- Functorial map `W2A A →ₗ[ℚ] W2A B` induced by `φ : A →* B`. -/
def mapW2A {A B : Type} [CommGroup A] [CommGroup B] (φ : A →* B) : W2A A →ₗ[ℚ] W2A B :=
  TensorProduct.map (mapUA φ) (mapUA φ)

@[simp] lemma mapW2A_wedgeUA {A B : Type} [CommGroup A] [CommGroup B] (φ : A →* B) (x y : UA A) :
    mapW2A φ (wedgeUA x y) = wedgeUA (mapUA φ x) (mapUA φ y) := by
  simp only [mapW2A, wedgeUA, map_sub, TensorProduct.map_tmul]

lemma mapUA_injective {A B : Type} [CommGroup A] [CommGroup B] {φ : A →* B}
    (hφ : Function.Injective φ) : Function.Injective (mapUA φ) := by
  have hadd : Function.Injective (MonoidHom.toAdditive φ).toIntLinearMap := fun a b h =>
    Additive.toMul.injective (hφ (congrArg Additive.toMul h))
  let : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) _ hadd

lemma mapW2A_injective {A B : Type} [CommGroup A] [CommGroup B] {φ : A →* B}
    (hφ : Function.Injective φ) : Function.Injective (mapW2A φ) :=
  TensorProduct.map_injective_of_flat_flat _ _ (mapUA_injective hφ) (mapUA_injective hφ)

/-- Chain-level abelianization map `(Chains A).E (-1) →+ UA A`. -/
def ab1Chain (A : Type) [CommGroup A] : (Chains A).E (-1) →+ UA A :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 1, _ => LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ (UA A) (uA (v 1 * (v 0)⁻¹)))

lemma ab1Chain_single {A : Type} [CommGroup A] (hn : -((1 : ℕ) : ℤ) = -1)
    (v : Fin 2 → A) (q : ℚ) :
    ab1Chain A (Tuple.single hn v q) = q • uA (v 1 * (v 0)⁻¹) := by
  exact Tuple.desc_single _ hn v q fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]

lemma ab1Chain_d_zero {A : Type} [CommGroup A] (c : (Chains A).E (-2)) :
    ab1Chain A ((Chains A).d (by decide : (-2 : ℤ) + 1 = -1) c) = 0 := by
  induction c using Tuple.induction with
  | zero => simp
  | add a b iha ihb => simp only [map_add, iha, ihb, add_zero]
  | single n hn v q =>
    obtain rfl : n = 2 := by omega
    rw [Tuple.d_single, Fin.sum_univ_three]
    have hs0 : sign ((0 : Fin 3).val : ℤ) = 1 := rfl
    have hs1 : sign ((1 : Fin 3).val : ℤ) = -1 := rfl
    have hs2 : sign ((2 : Fin 3).val : ℤ) = 1 := rfl
    simp only [hs0, hs1, hs2, one_zsmul, neg_smul, map_add, map_neg, ab1Chain_single]
    change q • uA (v 2 * (v 1)⁻¹) + -(q • uA (v 2 * (v 0)⁻¹)) + q • uA (v 1 * (v 0)⁻¹) = 0
    simp only [uA_mul, uA_inv]
    module

/-- Degree-1 abelianization homomorphism `GH A (-1) →ₗ[ℚ] UA A`. -/
def ab1 (A : Type) [CommGroup A] : GH A (-1) →ₗ[ℚ] UA A :=
  (Cx.desc (Chains A) (fun x => ab1Chain A x)
    (fun x y _ _ => map_add (ab1Chain A) x y)
    (fun _ ⟨w, hw⟩ => hw ▸ ab1Chain_d_zero w)).toRatLinearMap

lemma ab1_cl {A : Type} [CommGroup A] {x : (Chains A).E (-1)} (hx : (Chains A).Cycle x) :
    ab1 A ((Chains A).cl x) = ab1Chain A x := by
  change (Cx.desc (Chains A) (fun x => ab1Chain A x)
    (fun x y _ _ => map_add (ab1Chain A) x y)
    (fun _ ⟨w, hw⟩ => hw ▸ ab1Chain_d_zero w)) ((Chains A).cl x) = ab1Chain A x
  exact Cx.desc_cl _ _ _ hx

lemma ab1_push {A B : Type} [CommGroup A] [CommGroup B] (φ : A →* B) (x : GH A (-1)) :
    ab1 B (GH.push φ x) = mapUA φ (ab1 A x) := by
  obtain ⟨c, hc, rfl⟩ := cl_surj x
  rw [GH.push, Hom.H_cl _ hc, ab1_cl (hc.map _), ab1_cl hc]
  clear hc
  induction c using Tuple.induction with
  | zero => simp
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | single n hn v q =>
    obtain rfl : n = 1 := by omega
    rw [Tuple.map_single, ab1Chain_single, ab1Chain_single, map_smul, mapUA_uA]
    simp only [Function.comp_apply, map_mul, map_inv]

/-- Chain-level wedge map `(Chains A).E (-2) →+ W2A A`. -/
def wedgeAbChain (A : Type) [CommGroup A] : (Chains A).E (-2) →+ W2A A :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 2, _ => LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ (W2A A)
        (wedgeUA (uA (v 1 * (v 0)⁻¹)) (uA (v 2 * (v 1)⁻¹))))

lemma wedgeAbChain_single {A : Type} [CommGroup A] (v : Fin 3 → A) (q : ℚ) :
    wedgeAbChain A (barTuple2 v q) = q • wedgeUA (uA (v 1 * (v 0)⁻¹)) (uA (v 2 * (v 1)⁻¹)) := by
  exact Tuple.desc_single _ rfl v q fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]

lemma wedgeAbChain_d_zero {A : Type} [CommGroup A] (c : (Chains A).E (-3)) :
    wedgeAbChain A ((Chains A).d (by decide : (-3 : ℤ) + 1 = -2) c) = 0 := by
  induction c using Tuple.induction with
  | zero => simp
  | add a b iha ihb => simp only [map_add, iha, ihb, add_zero]
  | single n hn v q =>
    obtain rfl : n = 3 := by omega
    change wedgeAbChain A ((Chains A).d (by decide : (-3 : ℤ) + 1 = -2) (barTuple3 v q)) = 0
    rw [d_barTuple3, map_sub, map_add, map_sub,
      wedgeAbChain_single, wedgeAbChain_single, wedgeAbChain_single, wedgeAbChain_single]
    change q • wedgeUA (uA (v 2 * (v 1)⁻¹)) (uA (v 3 * (v 2)⁻¹)) -
        q • wedgeUA (uA (v 2 * (v 0)⁻¹)) (uA (v 3 * (v 2)⁻¹)) +
        q • wedgeUA (uA (v 1 * (v 0)⁻¹)) (uA (v 3 * (v 1)⁻¹)) -
        q • wedgeUA (uA (v 1 * (v 0)⁻¹)) (uA (v 2 * (v 1)⁻¹)) = 0
    have h20 : uA (v 2 * (v 0)⁻¹) = uA (v 1 * (v 0)⁻¹) + uA (v 2 * (v 1)⁻¹) := by
      simp only [uA_mul, uA_inv]; abel
    have h31 : uA (v 3 * (v 1)⁻¹) = uA (v 2 * (v 1)⁻¹) + uA (v 3 * (v 2)⁻¹) := by
      simp only [uA_mul, uA_inv]; abel
    rw [h20, h31]
    simp only [wedgeUA, TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add, smul_sub]
    abel

/-- Degree-2 wedge homomorphism `GH A (-2) →ₗ[ℚ] W2A A`. -/
def wedgeAb (A : Type) [CommGroup A] : GH A (-2) →ₗ[ℚ] W2A A :=
  (Cx.desc (Chains A) (fun x => wedgeAbChain A x)
    (fun x y _ _ => map_add (wedgeAbChain A) x y)
    (fun _ ⟨w, hw⟩ => hw ▸ wedgeAbChain_d_zero w)).toRatLinearMap

lemma wedgeAb_cl {A : Type} [CommGroup A] {x : (Chains A).E (-2)} (hx : (Chains A).Cycle x) :
    wedgeAb A ((Chains A).cl x) = wedgeAbChain A x := by
  change (Cx.desc (Chains A) (fun x => wedgeAbChain A x)
    (fun x y _ _ => map_add (wedgeAbChain A) x y)
    (fun _ ⟨w, hw⟩ => hw ▸ wedgeAbChain_d_zero w)) ((Chains A).cl x) = wedgeAbChain A x
  exact Cx.desc_cl _ _ _ hx

lemma wedgeAb_push {A B : Type} [CommGroup A] [CommGroup B] (φ : A →* B) (x : GH A (-2)) :
    wedgeAb B (GH.push φ x) = mapW2A φ (wedgeAb A x) := by
  obtain ⟨c, hc, rfl⟩ := cl_surj x
  rw [GH.push, Hom.H_cl _ hc, wedgeAb_cl (hc.map _), wedgeAb_cl hc]
  clear hc
  induction c using Tuple.induction with
  | zero => simp
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | single n hn v q =>
    obtain rfl : n = 2 := by omega
    have hmap : (chainsMap φ).f (-2) (barTuple2 v q) = barTuple2 (φ ∘ v) q :=
      Tuple.map_single φ rfl v q
    change wedgeAbChain B ((chainsMap φ).f (-2) (barTuple2 v q)) =
      mapW2A φ (wedgeAbChain A (barTuple2 v q))
    rw [hmap, wedgeAbChain_single, wedgeAbChain_single,
      map_smul, mapW2A_wedgeUA, mapUA_uA, mapUA_uA]
    simp only [Function.comp_apply, map_mul, map_inv]

/-- Inhomogeneous 1-simplex `[a]` in `Chains A`. -/
def bar1 {A : Type} [Group A] (a : A) (q : ℚ := 1) : (Chains A).E (-1) :=
  Tuple.single rfl ![1, a] q

/-- Inhomogeneous 2-simplex `[a | b]` in `Chains A`. -/
def bar2 {A : Type} [Group A] (a b : A) (q : ℚ := 1) : (Chains A).E (-2) :=
  barTuple2 ![1, a, b * a] q

/-- Inhomogeneous 3-simplex `[a | b | c]` in `Chains A`. -/
def bar3 {A : Type} [Group A] (a b c : A) (q : ℚ := 1) : (Chains A).E (-3) :=
  barTuple3 ![1, a, b * a, c * b * a] q

lemma cycle_bar1 {A : Type} [Group A] (a : A) (q : ℚ) : (Chains A).Cycle (bar1 a q) := by
  rw [cycle_iff (j := 0) (by decide), bar1, Tuple.d_single, Fin.sum_univ_two]
  have hs0 : sign ((0 : Fin 2).val : ℤ) = 1 := rfl
  have hs1 : sign ((1 : Fin 2).val : ℤ) = -1 := rfl
  simp only [hs0, hs1, neg_smul, one_smul]
  have e0 : (![1, a] ∘ (0 : Fin 2).succAbove) = fun _ => a := by funext i; fin_cases i; rfl
  have e1 : (![1, a] ∘ (1 : Fin 2).succAbove) = fun _ => 1 := by funext i; fin_cases i; rfl
  rw [e0, e1]
  have hm := Tuple.single_mul (n := 0) (G := A) rfl (fun _ => (1 : A)) a
  have hm' : Tuple.single rfl (fun _ : Fin 1 => a) q = Tuple.single rfl (fun _ : Fin 1 => (1 : A)) q := by
    have := congrArg (fun f => f q) hm
    simpa only [one_mul] using this
  rw [hm', add_neg_cancel]

lemma d_bar2 {A : Type} [Group A] (a b : A) (q : ℚ) :
    (Chains A).d (by decide : (-2 : ℤ) + 1 = -1) (bar2 a b q) =
      bar1 b q - bar1 (b * a) q + bar1 a q := by
  rw [bar2, barTuple2, Tuple.d_single, Fin.sum_univ_three]
  have hs0 : sign ((0 : Fin 3).val : ℤ) = 1 := rfl
  have hs1 : sign ((1 : Fin 3).val : ℤ) = -1 := rfl
  have hs2 : sign ((2 : Fin 3).val : ℤ) = 1 := rfl
  simp only [hs0, hs1, hs2, one_zsmul, neg_smul]
  have e0 : (![1, a, b * a] ∘ (0 : Fin 3).succAbove) = fun i => (![1, b] i) * a := by
    funext i; fin_cases i <;> simp
  have e1 : (![1, a, b * a] ∘ (1 : Fin 3).succAbove) = ![1, b * a] := by
    funext i; fin_cases i <;> rfl
  have e2 : (![1, a, b * a] ∘ (2 : Fin 3).succAbove) = ![1, a] := by
    funext i; fin_cases i <;> rfl
  rw [e0, e1, e2]
  have hm := congrArg (fun f => f q) (Tuple.single_mul (n := 1) (G := A) rfl ![1, b] a)
  rw [hm]
  simp only [bar1, sub_eq_add_neg]

lemma d_bar3 {A : Type} [Group A] (a b c : A) (q : ℚ) :
    (Chains A).d (by decide : (-3 : ℤ) + 1 = -2) (bar3 a b c q) =
      bar2 b c q - bar2 (b * a) c q + bar2 a (c * b) q - bar2 a b q := by
  rw [bar3, d_barTuple3]
  have e0 : (![1, a, b * a, c * b * a] ∘ (0 : Fin 4).succAbove) = fun i => (![1, b, c * b] i) * a := by
    funext i; fin_cases i <;> simp [mul_assoc]
  have e1 : (![1, a, b * a, c * b * a] ∘ (1 : Fin 4).succAbove) = ![1, b * a, c * (b * a)] := by
    funext i; fin_cases i
    · rfl
    · rfl
    · change c * b * a = c * (b * a); rw [mul_assoc]
  have e2 : (![1, a, b * a, c * b * a] ∘ (2 : Fin 4).succAbove) = ![1, a, (c * b) * a] := by
    funext i; fin_cases i <;> rfl
  have e3 : (![1, a, b * a, c * b * a] ∘ (3 : Fin 4).succAbove) = ![1, a, b * a] := by
    funext i; fin_cases i <;> rfl
  rw [e0, e1, e2, e3]
  have hm : barTuple2 (fun i => ![1, b, c * b] i * a) q = bar2 b c q :=
    congrArg (fun f => f q) (Tuple.single_mul (n := 2) (G := A) rfl ![1, b, c * b] a)
  rw [hm]
  rfl

lemma cycle_all_neg1 {A : Type} [Group A] (c : (Chains A).E (-1)) : (Chains A).Cycle c := by
  induction c using Tuple.induction with
  | zero => exact cycle_zero
  | add u v ihu ihv => exact ihu.add ihv
  | single n hn v q =>
    obtain rfl : n = 1 := by omega
    have hm := congrArg (fun f => f q) (Tuple.single_mul (n := 1) (G := A) rfl v (v 0)⁻¹)
    rw [← hm]
    have heq : (fun i => v i * (v 0)⁻¹) = ![1, v 1 * (v 0)⁻¹] := by
      funext i; fin_cases i <;> simp
    rw [heq]
    exact cycle_bar1 _ q

/-- Every 1-cycle in `Chains (Multiplicative ℤ)` is homologous to a rational multiple of `bar1 (ofAdd 1)`. -/
lemma gh_mulInt_neg1_span (x : GH (Multiplicative ℤ) (-1)) :
    ∃ q : ℚ, x = q • (Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd 1) 1) := by
  let g1 : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hcl : ∀ n : ℤ, (Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd n) 1) =
      (n : ℚ) • (Chains (Multiplicative ℤ)).cl (bar1 g1 1) := by
    intro n
    have h0 : (Chains (Multiplicative ℤ)).cl (bar1 (1 : Multiplicative ℤ) 1) = 0 := by
      have hd := d_bar2 (1 : Multiplicative ℤ) 1 1
      simp only [mul_one, sub_self, zero_add] at hd
      rw [← hd, cl_d]
    have hadd : ∀ a b : ℤ,
        (Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd (a + b)) 1) =
          (Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd a) 1) +
            (Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd b) 1) := by
      intro a b
      have hd := d_bar2 (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) 1
      have hba : Multiplicative.ofAdd b * Multiplicative.ofAdd a = Multiplicative.ofAdd (a + b) := by
        rw [← ofAdd_add, add_comm]
      rw [hba] at hd
      have hbd : (Chains (Multiplicative ℤ)).Bdry
          (bar1 (Multiplicative.ofAdd b) 1 - bar1 (Multiplicative.ofAdd (a + b)) 1 +
            bar1 (Multiplicative.ofAdd a) 1) := ⟨bar2 _ _ 1, hd⟩
      have hzero := (cl_eq_zero (((cycle_bar1 _ 1).sub (cycle_bar1 _ 1)).add (cycle_bar1 _ 1))).mpr hbd
      rw [cl_add ((cycle_bar1 _ 1).sub (cycle_bar1 _ 1)) (cycle_bar1 _ 1),
        cl_sub (cycle_bar1 _ 1) (cycle_bar1 _ 1)] at hzero
      exact eq_of_sub_eq_zero (by
        have h' : (Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd (a + b)) 1) -
            ((Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd a) 1) +
              (Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd b) 1)) =
            -((Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd b) 1) -
              (Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd (a + b)) 1) +
              (Chains (Multiplicative ℤ)).cl (bar1 (Multiplicative.ofAdd a) 1)) := by abel
        rw [h', hzero, neg_zero])
    induction n using Int.induction_on with
    | zero => simpa using h0
    | succ k ih =>
      rw [hadd, ih]; push_cast; module
    | pred k ih =>
      have h1 := hadd (-↑k - 1) 1
      rw [sub_add_cancel] at h1
      have h2 := eq_sub_of_add_eq h1.symm
      rw [h2, ih]; push_cast; module
  obtain ⟨c, hc, rfl⟩ := cl_surj x
  clear hc
  induction c using Tuple.induction with
  | zero => exact ⟨0, by simp⟩
  | add a b iha ihb =>
    obtain ⟨qa, hqa⟩ := iha
    obtain ⟨qb, hqb⟩ := ihb
    exact ⟨qa + qb, by rw [cl_add (cycle_all_neg1 a) (cycle_all_neg1 b), hqa, hqb, add_smul]⟩
  | single n hn v q =>
    obtain rfl : n = 1 := by omega
    have hm := congrArg (fun f => f q) (Tuple.single_mul (n := 1) (G := Multiplicative ℤ) rfl v (v 0)⁻¹)
    rw [← hm]
    have heq : (fun i => v i * (v 0)⁻¹) = ![1, v 1 * (v 0)⁻¹] := by
      funext i; fin_cases i <;> simp
    rw [heq]
    have hsm : Tuple.single rfl ![1, v 1 * (v 0)⁻¹] q = q • bar1 (v 1 * (v 0)⁻¹) 1 := by
      change SC.single _ rfl _ q = q • SC.single _ rfl _ 1
      rw [← SC.single_smul]; simp
    rw [hsm, cl_smul q (cycle_bar1 _ 1)]
    let m : ℤ := Multiplicative.toAdd (v 1 * (v 0)⁻¹)
    have hmeq : v 1 * (v 0)⁻¹ = Multiplicative.ofAdd m := rfl
    rw [hmeq, hcl m, smul_smul]
    exact ⟨q * m, rfl⟩

lemma ab1_mulInt_injective : Function.Injective (ab1 (Multiplicative ℤ)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨q, rfl⟩ := gh_mulInt_neg1_span x
  rw [LinearMap.mem_ker, map_smul, ab1_cl (cycle_bar1 _ 1), bar1, ab1Chain_single] at hx
  have h1 : (1 : ℚ) • uA (![(1 : Multiplicative ℤ), Multiplicative.ofAdd 1] 1 *
      (![(1 : Multiplicative ℤ), Multiplicative.ofAdd 1] 0)⁻¹) = uA (Multiplicative.ofAdd 1) := by
    simp
  rw [h1] at hx
  have hne : uA (Multiplicative.ofAdd (1 : ℤ)) ≠ 0 := by
    intro h0
    let fZ : Additive (Multiplicative ℤ) →ₗ[ℤ] ℤ :=
      { toFun := fun n => Multiplicative.toAdd (Additive.toMul n)
        map_add' := fun _ _ => rfl
        map_smul' := fun r a => by
          change Multiplicative.toAdd (Additive.toMul a ^ r) = r * Multiplicative.toAdd (Additive.toMul a)
          simp [toAdd_zpow] }
    let evZ : (ℚ ⊗[ℤ] Additive (Multiplicative ℤ)) →ₗ[ℤ] ℚ :=
      (TensorProduct.rid ℤ ℚ).toLinearMap.comp (TensorProduct.map (LinearMap.id (R := ℤ) (M := ℚ)) fZ)
    have h1' : evZ (uA (Multiplicative.ofAdd (1 : ℤ))) = 1 := by
      change (TensorProduct.rid ℤ ℚ) ((1 : ℚ) ⊗ₜ[ℤ] fZ (Additive.ofMul (Multiplicative.ofAdd 1))) = 1
      change (TensorProduct.rid ℤ ℚ) ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) = 1
      simp
    rw [h0, map_zero] at h1'
    exact zero_ne_one h1'
  have hq0 : q = 0 := (smul_eq_zero.mp hx).resolve_right hne
  rw [hq0, zero_smul]

/-- `H₂(ℤ; ℚ) = 0`: every 2-cycle in `Chains (Multiplicative ℤ)` is a boundary. -/
lemma gh_mulInt_neg2_eq_zero (x : GH (Multiplicative ℤ) (-2)) : x = 0 := by
  let Z := Multiplicative ℤ
  let e1 : Z := Multiplicative.ofAdd 1
  let d32 : (Chains Z).E (-3) →+ (Chains Z).E (-2) := (Chains Z).d (by decide : (-3 : ℤ) + 1 = -2)
  let P (c : (Chains Z).E (-2)) : Prop :=
    ∃ (f : ℤ →₀ ℚ) (w : (Chains Z).E (-3)),
      c - d32 w = f.sum fun k q => bar2 e1 (Multiplicative.ofAdd k) q
  have hP_zero : P 0 := ⟨0, 0, by simp⟩
  have hP_add : ∀ c₁ c₂, P c₁ → P c₂ → P (c₁ + c₂) := by
    rintro c₁ c₂ ⟨f₁, w₁, h₁⟩ ⟨f₂, w₂, h₂⟩
    refine ⟨f₁ + f₂, w₁ + w₂, ?_⟩
    rw [map_add, Finsupp.sum_add_index' (fun _ => by simp [bar2, barTuple2])
      (fun _ _ _ => by simp [bar2, barTuple2, map_add])]
    have hsum : c₁ + c₂ - (d32 w₁ + d32 w₂) = (c₁ - d32 w₁) + (c₂ - d32 w₂) := by abel
    rw [hsum, h₁, h₂]
  have hP_smul : ∀ (q : ℚ) (c : (Chains Z).E (-2)), P c → P (q • c) := by
    rintro q c ⟨f, w, h⟩
    refine ⟨q • f, q • w, ?_⟩
    have hd : d32 (q • w) = q • d32 w := (Chains Z).d_smul (by decide : (-3 : ℤ) + 1 = -2) q w
    rw [hd, ← smul_sub, h]
    rw [Finsupp.sum_smul_index' (fun _ => by simp [bar2, barTuple2]), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [bar2, barTuple2, Tuple.single, ← SC.single_smul, smul_eq_mul]
  have hP_e1 : ∀ k : ℤ, P (bar2 e1 (Multiplicative.ofAdd k) 1) := by
    intro k
    refine ⟨Finsupp.single k 1, 0, ?_⟩
    rw [map_zero, sub_zero, Finsupp.sum_single_index (by simp [bar2, barTuple2])]
  have hP_gen : ∀ a b : ℤ, P (bar2 (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) 1) := by
    intro a
    induction a using Int.induction_on with
    | zero =>
      intro b
      have hd := d_bar3 e1 (1 : Z) (Multiplicative.ofAdd b) 1
      simp only [one_mul, mul_one] at hd
      have hsub : bar2 (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd b) 1 -
          d32 (bar3 e1 1 (Multiplicative.ofAdd b) 1) =
          bar2 e1 (Multiplicative.ofAdd 0) 1 := by
        change bar2 (1 : Z) (Multiplicative.ofAdd b) 1 - _ = bar2 e1 1 1
        rw [show d32 (bar3 e1 1 (Multiplicative.ofAdd b) 1) = _ from hd]; abel
      refine ⟨Finsupp.single 0 1, bar3 e1 1 (Multiplicative.ofAdd b) 1, ?_⟩
      rw [hsub, Finsupp.sum_single_index (by simp [bar2, barTuple2])]
    | succ k ih =>
      intro b
      have hd := d_bar3 e1 (Multiplicative.ofAdd (k : ℤ)) (Multiplicative.ofAdd b) 1
      have hk1 : Multiplicative.ofAdd (k : ℤ) * e1 = Multiplicative.ofAdd ((k : ℤ) + 1) := rfl
      have hbk : Multiplicative.ofAdd b * Multiplicative.ofAdd (k : ℤ) = Multiplicative.ofAdd (b + k) := rfl
      rw [hk1, hbk] at hd
      have heq : bar2 (Multiplicative.ofAdd ((k : ℤ) + 1)) (Multiplicative.ofAdd b) 1 =
          bar2 (Multiplicative.ofAdd (k : ℤ)) (Multiplicative.ofAdd b) 1 +
            bar2 e1 (Multiplicative.ofAdd (b + k)) 1 - bar2 e1 (Multiplicative.ofAdd (k : ℤ)) 1 -
            d32 (bar3 e1 (Multiplicative.ofAdd (k : ℤ)) (Multiplicative.ofAdd b) 1) := by
        rw [show d32 _ = _ from hd]; abel
      obtain ⟨f₁, w₁, h₁⟩ := ih b
      obtain ⟨f₂, w₂, h₂⟩ := hP_e1 (b + k)
      obtain ⟨f₃, w₃, h₃⟩ := hP_e1 (k : ℤ)
      refine ⟨f₁ + f₂ - f₃, w₁ + w₂ - w₃ - bar3 e1 (Multiplicative.ofAdd (k : ℤ)) (Multiplicative.ofAdd b) 1, ?_⟩
      rw [heq, map_sub d32, map_sub d32, map_add d32,
        Finsupp.sum_sub_index (fun _ _ _ => by simp [bar2, barTuple2, map_sub]),
        Finsupp.sum_add_index' (fun _ => by simp [bar2, barTuple2])
          (fun _ _ _ => by simp [bar2, barTuple2, map_add])]
      rw [← h₁, ← h₂, ← h₃]; abel
    | pred k ih =>
      intro b
      have hd := d_bar3 e1 (Multiplicative.ofAdd (-(k : ℤ) - 1)) (Multiplicative.ofAdd b) 1
      have hk1 : Multiplicative.ofAdd (-(k : ℤ) - 1) * e1 = Multiplicative.ofAdd (-(k : ℤ)) := by
        change Multiplicative.ofAdd (-(k : ℤ) - 1 + 1) = Multiplicative.ofAdd (-(k : ℤ))
        rw [sub_add_cancel]
      have hbk : Multiplicative.ofAdd b * Multiplicative.ofAdd (-(k : ℤ) - 1) =
          Multiplicative.ofAdd (b + (-(k : ℤ) - 1)) := rfl
      rw [hk1, hbk] at hd
      have heq : bar2 (Multiplicative.ofAdd (-(k : ℤ) - 1)) (Multiplicative.ofAdd b) 1 =
          bar2 (Multiplicative.ofAdd (-(k : ℤ))) (Multiplicative.ofAdd b) 1 -
            bar2 e1 (Multiplicative.ofAdd (b + (-(k : ℤ) - 1))) 1 +
            bar2 e1 (Multiplicative.ofAdd (-(k : ℤ) - 1)) 1 +
            d32 (bar3 e1 (Multiplicative.ofAdd (-(k : ℤ) - 1)) (Multiplicative.ofAdd b) 1) := by
        rw [show d32 _ = _ from hd]; abel
      obtain ⟨f₁, w₁, h₁⟩ := ih b
      obtain ⟨f₂, w₂, h₂⟩ := hP_e1 (b + (-(k : ℤ) - 1))
      obtain ⟨f₃, w₃, h₃⟩ := hP_e1 (-(k : ℤ) - 1)
      refine ⟨f₁ - f₂ + f₃, w₁ - w₂ + w₃ + bar3 e1 (Multiplicative.ofAdd (-(k : ℤ) - 1)) (Multiplicative.ofAdd b) 1, ?_⟩
      rw [heq, map_add d32, map_add d32, map_sub d32,
        Finsupp.sum_add_index' (fun _ => by simp [bar2, barTuple2])
          (fun _ _ _ => by simp [bar2, barTuple2, map_add]),
        Finsupp.sum_sub_index (fun _ _ _ => by simp [bar2, barTuple2, map_sub])]
      rw [← h₁, ← h₂, ← h₃]; abel
  obtain ⟨c, hc, rfl⟩ := cl_surj x
  have hPc : P c := by
    clear hc
    induction c using Tuple.induction with
    | zero => exact hP_zero
    | add a b iha ihb => exact hP_add a b iha ihb
    | single n hn v q =>
      obtain rfl : n = 2 := by omega
      have hm := congrArg (fun f => f q) (Tuple.single_mul (n := 2) (G := Z) rfl v (v 0)⁻¹)
      rw [← hm]
      let a : ℤ := Multiplicative.toAdd (v 1 * (v 0)⁻¹)
      let b : ℤ := Multiplicative.toAdd (v 2 * (v 1)⁻¹)
      have heq : (fun i => v i * (v 0)⁻¹) =
          ![1, Multiplicative.ofAdd a, Multiplicative.ofAdd b * Multiplicative.ofAdd a] := by
        funext i; fin_cases i
        · simp
        · rfl
        · change v 2 * (v 0)⁻¹ = (v 2 * (v 1)⁻¹) * (v 1 * (v 0)⁻¹)
          rw [mul_assoc, inv_mul_cancel_left]
      rw [heq]
      have hsm : Tuple.single rfl ![1, Multiplicative.ofAdd a, Multiplicative.ofAdd b * Multiplicative.ofAdd a] q =
          q • bar2 (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) 1 := by
        change SC.single _ rfl _ q = q • SC.single _ rfl _ 1
        rw [← SC.single_smul]; simp
      rw [hsm]
      exact hP_smul q _ (hP_gen a b)
  obtain ⟨f, w, hfw⟩ := hPc
  have hds : (Chains Z).d (by decide : (-2 : ℤ) + 1 = -1)
      (f.sum fun k q => bar2 e1 (Multiplicative.ofAdd k) q) = 0 := by
    rw [← hfw, map_sub, hc.d_zero, Cx.d_d, sub_zero]
  let coeff1 (m : ℤ) : (Chains Z).E (-1) →+ ℚ :=
    Tuple.desc fun {n} hn v =>
      match n, hn with
      | 1, _ => if v 1 * (v 0)⁻¹ = Multiplicative.ofAdd m then AddMonoidHom.id ℚ else 0
  have hcoeff1_bar1 : ∀ (m k : ℤ) (q : ℚ),
      coeff1 m (bar1 (Multiplicative.ofAdd k) q) = if k = m then q else 0 := by
    intro m k q
    have hinv : ∀ g : Z,
        (if (![1, Multiplicative.ofAdd k] 1 * g) * (![1, Multiplicative.ofAdd k] 0 * g)⁻¹ =
            Multiplicative.ofAdd m then AddMonoidHom.id ℚ else 0) q =
        (if ![1, Multiplicative.ofAdd k] 1 * (![1, Multiplicative.ofAdd k] 0)⁻¹ =
            Multiplicative.ofAdd m then AddMonoidHom.id ℚ else 0) q := by
      intro g; simp [mul_assoc]
    rw [bar1, Tuple.desc_single _ rfl ![1, Multiplicative.ofAdd k] q hinv]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inv_one, mul_one]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hne : Multiplicative.ofAdd k ≠ Multiplicative.ofAdd m := fun h => hkm (Multiplicative.ofAdd.injective h)
      simp [hkm, hne]
  have hf_rel : ∀ m : ℤ, m ≠ 1 → f m = f (m - 1) := by
    intro m hm
    have h0 := congrArg (coeff1 m) hds
    rw [map_zero, Finsupp.sum, map_sum, map_sum] at h0
    have hterm : ∀ k ∈ f.support,
        coeff1 m ((Chains Z).d (by decide : (-2 : ℤ) + 1 = -1) (bar2 e1 (Multiplicative.ofAdd k) (f k))) =
          (if k = m then f k else 0) - (if k = m - 1 then f k else 0) := by
      intro k _
      rw [d_bar2]
      have hk1 : Multiplicative.ofAdd k * e1 = Multiplicative.ofAdd (k + 1) := rfl
      rw [hk1, map_add, map_sub, hcoeff1_bar1, hcoeff1_bar1, hcoeff1_bar1]
      have h1m : (1 : ℤ) ≠ m := hm.symm
      rw [ite_eq_right h1m, add_zero]
      have heq : (k + 1 = m) ↔ (k = m - 1) := by omega
      simp only [heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib] at h0
    have hs1 : ∑ k ∈ f.support, (if k = m then f k else 0) = f m := by
      by_cases hmem : m ∈ f.support
      · simp [hmem]
      · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    have hs2 : ∑ k ∈ f.support, (if k = m - 1 then f k else 0) = f (m - 1) := by
      by_cases hmem : m - 1 ∈ f.support
      · simp [hmem]
      · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    rw [hs1, hs2] at h0
    exact sub_eq_zero.mp h0
  have hf_zero : f = 0 := by
    ext m
    by_cases hm : 1 ≤ m
    · have hstep : ∀ n : ℕ, f m = f (m + n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [ih, hf_rel (m + (n + 1 : ℕ)) (by omega)]
          congr 1; omega
      obtain ⟨B, hB⟩ := f.support.bddAbove
      let N : ℕ := (max B 1 - m + 2).toNat
      rw [hstep N]
      apply Finsupp.notMem_support_iff.mp
      intro hmem
      have := hB hmem
      omega
    · have hstep : ∀ n : ℕ, f m = f (m - n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [ih, hf_rel (m - n) (by omega)]
          congr 1; omega
      obtain ⟨B, hB⟩ := f.support.bddBelow
      let N : ℕ := (m - min B 0 + 2).toNat
      rw [hstep N]
      apply Finsupp.notMem_support_iff.mp
      intro hmem
      have := hB hmem
      omega
  rw [hf_zero, Finsupp.sum_zero_index] at hfw
  have hcw : c = d32 w := sub_eq_zero.mp hfw
  rw [hcw]
  exact cl_d (by decide : (-3 : ℤ) + 1 = -2) w

/-- `ab1` is injective on `G × J` whenever it is injective on `G` and `J`. -/
lemma ab1_prod_injective {G J : Type} [CommGroup G] [CommGroup J]
    (hG : Function.Injective (ab1 G)) (hJ : Function.Injective (ab1 J)) :
    Function.Injective (ab1 (G × J)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hmix : GH.mixed z = 0 := by
    refine GH.mixed_span BarGen.assemblyStep (by decide : (-1 : ℤ) < 0) (fun w => w = 0) rfl
      (fun a b ha hb => by rw [ha, hb, add_zero]) (fun i j hij hi hj _ _ => by omega) z
  have hdecomp : z = GH.push (MonoidHom.inl G J) (GH.push (MonoidHom.fst G J) z) +
      GH.push (MonoidHom.inr G J) (GH.push (MonoidHom.snd G J) z) := by
    have h1 : GH.push (MonoidHom.prodMap (MonoidHom.id G) (1 : J →* J)) z =
        GH.push (MonoidHom.inl G J) (GH.push (MonoidHom.fst G J) z) :=
      (GH.push_comp_eq z fun _ => rfl).symm
    have h2 : GH.push (MonoidHom.prodMap (1 : G →* G) (MonoidHom.id J)) z =
        GH.push (MonoidHom.inr G J) (GH.push (MonoidHom.snd G J) z) :=
      (GH.push_comp_eq z fun _ => rfl).symm
    rw [GH.mixed, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, h1, h2] at hmix
    exact eq_of_sub_eq_zero (by rw [← sub_sub]; exact hmix)
  have hfst : GH.push (MonoidHom.fst G J) z = 0 := by
    apply hG
    rw [ab1_push, hz, map_zero, map_zero]
  have hsnd : GH.push (MonoidHom.snd G J) z = 0 := by
    apply hJ
    rw [ab1_push, hz, map_zero, map_zero]
  rw [hdecomp, hfst, hsnd, map_zero, map_zero, add_zero]

/-- Explicit value of `wedgeAb` on the external product `GH.cross (-1 + -1 = -2)` of two 1-classes. -/
lemma wedgeAb_cross {G J : Type} [CommGroup G] [CommGroup J]
    (x : GH G (-1)) (y : GH J (-1)) :
    wedgeAb (G × J) (GH.cross (by decide : (-1 : ℤ) + -1 = -2) x y) =
      (-2 : ℚ) • wedgeUA (mapUA (MonoidHom.inl G J) (ab1 G x))
        (mapUA (MonoidHom.inr G J) (ab1 J y)) ∨
    wedgeAb (G × J) (GH.cross (by decide : (-1 : ℤ) + -1 = -2) x y) =
      (2 : ℚ) • wedgeUA (mapUA (MonoidHom.inl G J) (ab1 G x))
        (mapUA (MonoidHom.inr G J) (ab1 J y)) := by
  -- Actually compute the exact sign on bar1 g 1 and bar1 j 1!
  have hsign : ∀ (g : G) (j : J),
      wedgeAbChain (G × J)
        ((SC.barPair (GH.pack G J)).f (by decide : (-1 : ℤ) + -1 = -2) (bar1 g 1) (bar1 j 1)) =
        (2 : ℚ) • wedgeUA (uA (g, (1 : J))) (uA ((1 : G), j)) := by
    intro g j
    have hps := SC.Product.pair_single (SC.nerveProduct (GH.pack G J)) AddMonoidHom.mul
      (by decide : (-1 : ℤ) + -1 = -2) (by decide : -((1 : ℕ) : ℤ) = -1)
      (by decide : -((1 : ℕ) : ℤ) = -1) (by decide : 1 + 1 = 2)
      (Tuple.simplex ![1, g]) (Tuple.simplex ![1, j]) (1 : ℚ) (1 : ℚ)
    change wedgeAbChain (G × J) (((SC.nerveProduct (GH.pack G J)).pair AddMonoidHom.mul).f _ _ _) = _
    rw [bar1, bar1, Tuple.single, Tuple.single, hps]
    rw [SC.sh, SC.sh_zero_left, SC.sh_zero_right]
    have hs : sign (((0 + 1 : ℕ) : ℤ)) = -1 := rfl
    rw [hs, neg_one_zsmul, map_add, map_neg]
    have hnp : ∀ (α β : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 1),
        (SC.nerveProduct (GH.pack G J)).app
          ((nerve (SingleObj G)).map α.op (Tuple.simplex ![1, g]))
          ((nerve (SingleObj J)).map β.op (Tuple.simplex ![1, j])) =
        Tuple.simplex (fun k : Fin 3 => (![1, g] (α.toOrderHom k), ![1, j] (β.toOrderHom k))) := by
      intro α β
      apply Tuple.ext; intro a b hab; rfl
    rw [hnp, hnp]
    have hmul1 : AddMonoidHom.mul (1 : ℚ) 1 = 1 := mul_one 1
    rw [hmul1]
    change wedgeAbChain (G × J) (barTuple2 _ 1) + -wedgeAbChain (G × J) (barTuple2 _ 1) = _
    rw [wedgeAbChain_single, wedgeAbChain_single]
    have hstep0 : (SC.Sh.step (SC.collapse 1)).toOrderHom 0 = 0 := rfl
    have hstep1 : (SC.Sh.step (SC.collapse 1)).toOrderHom 1 = 1 := rfl
    have hstep2 : (SC.Sh.step (SC.collapse 1)).toOrderHom 2 = 1 := rfl
    have hstay0 : (SC.Sh.stay (𝟙 (SimplexCategory.mk 1))).toOrderHom 0 = 0 := rfl
    have hstay1 : (SC.Sh.stay (𝟙 (SimplexCategory.mk 1))).toOrderHom 1 = 0 := rfl
    have hstay2 : (SC.Sh.stay (𝟙 (SimplexCategory.mk 1))).toOrderHom 2 = 1 := rfl
    simp only [hstep0, hstep1, hstep2, hstay0, hstay1, hstay2,
      Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, mul_one,
      Prod.mk_mul_mk, Prod.inv_mk, mul_inv_cancel, one_smul, wedgeUA]
    module
  right
  obtain ⟨cx, hcx, rfl⟩ := cl_surj x
  obtain ⟨cy, hcy, rfl⟩ := cl_surj y
  have hcyc : (Chains (G × J)).Cycle
      ((SC.barPair (GH.pack G J)).f (by decide : (-1 : ℤ) + -1 = -2) cx cy) := by
    rw [Cx.cycle_iff (j := -1) (by decide),
      (SC.barPair (GH.pack G J)).leibniz (by decide : (-1 : ℤ) + -1 = -2)
        (by decide : (-1 : ℤ) + 1 = 0) (by decide : (-1 : ℤ) + 1 = 0)
        (by decide : (-2 : ℤ) + 1 = -1) cx cy]
    rw [hcx.d_zero, hcy.d_zero, map_zero, AddMonoidHom.zero_apply, map_zero, smul_zero, add_zero]
  rw [GH.cross, Pairing.H_cl _ _ hcx hcy,
    wedgeAb_cl hcyc, ab1_cl hcx, ab1_cl hcy]
  clear hcx hcy hcyc
  induction cx using Tuple.induction with
  | zero => simp [wedgeUA]
  | add a b iha ihb =>
    simp only [map_add, AddMonoidHom.add_apply, iha, ihb, wedgeUA,
      TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add, smul_sub]
    abel
  | single n hn vx qx =>
    obtain rfl : n = 1 := by omega
    have hmx := congrArg (fun f => f qx) (Tuple.single_mul (n := 1) (G := G) rfl vx (vx 0)⁻¹)
    rw [← hmx]
    have heqx : (fun i => vx i * (vx 0)⁻¹) = ![1, vx 1 * (vx 0)⁻¹] := by
      funext i; fin_cases i <;> simp
    rw [heqx]
    have hsmx : Tuple.single rfl ![1, vx 1 * (vx 0)⁻¹] qx = qx • bar1 (vx 1 * (vx 0)⁻¹) 1 := by
      change SC.single _ rfl _ qx = qx • SC.single _ rfl _ 1; rw [← SC.single_smul]; simp
    rw [hsmx]
    induction cy using Tuple.induction with
    | zero => simp [wedgeUA]
    | add a b iha ihb =>
      simp only [map_add, iha, ihb, wedgeUA,
        TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add, smul_sub]
      abel
    | single m hm vy qy =>
      obtain rfl : m = 1 := by omega
      have hmy := congrArg (fun f => f qy) (Tuple.single_mul (n := 1) (G := J) rfl vy (vy 0)⁻¹)
      rw [← hmy]
      have heqy : (fun i => vy i * (vy 0)⁻¹) = ![1, vy 1 * (vy 0)⁻¹] := by
        funext i; fin_cases i <;> simp
      rw [heqy]
      have hsmy : Tuple.single rfl ![1, vy 1 * (vy 0)⁻¹] qy = qy • bar1 (vy 1 * (vy 0)⁻¹) 1 := by
        change SC.single _ rfl _ qy = qy • SC.single _ rfl _ 1; rw [← SC.single_smul]; simp
      rw [hsmy]
      have hbil : ((SC.barPair (GH.pack G J)).f (by decide : (-1 : ℤ) + -1 = -2)
          (qx • bar1 (vx 1 * (vx 0)⁻¹) 1) (qy • bar1 (vy 1 * (vy 0)⁻¹) 1)) =
          (qx * qy) • ((SC.barPair (GH.pack G J)).f (by decide : (-1 : ℤ) + -1 = -2)
            (bar1 (vx 1 * (vx 0)⁻¹) 1) (bar1 (vy 1 * (vy 0)⁻¹) 1)) := by
        rw [map_rat_smul ((SC.barPair (GH.pack G J)).f (by decide : (-1 : ℤ) + -1 = -2)) qx,
          AddMonoidHom.smul_apply,
          map_rat_smul (((SC.barPair (GH.pack G J)).f (by decide : (-1 : ℤ) + -1 = -2)) _) qy,
          smul_smul]
      rw [hbil, map_rat_smul (wedgeAbChain (G × J)), hsign, map_rat_smul (ab1Chain G),
        map_rat_smul (ab1Chain J), bar1, bar1, ab1Chain_single, ab1Chain_single]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, mul_one, one_smul,
        map_smul, mapUA_uA, MonoidHom.inl_apply, MonoidHom.inr_apply, wedgeUA,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub, smul_smul]
      ring_nf

/-- `wedgeAb` is injective on `Multiplicative ℤ × J` whenever `ab1 J` and `wedgeAb J` are injective. -/
lemma wedgeAb_mulInt_prod_injective {J : Type} [CommGroup J]
    (h1J : Function.Injective (ab1 J)) (h2J : Function.Injective (wedgeAb J)) :
    Function.Injective (wedgeAb (Multiplicative ℤ × J)) := by
  let Z := Multiplicative ℤ
  let g1 : GH Z (-1) := (Chains Z).cl (bar1 (Multiplicative.ofAdd 1) 1)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hdecomp : z = GH.push (MonoidHom.inl Z J) (GH.push (MonoidHom.fst Z J) z) +
      GH.push (MonoidHom.inr Z J) (GH.push (MonoidHom.snd Z J) z) + GH.mixed z := by
    have h1 : GH.push (MonoidHom.prodMap (MonoidHom.id Z) (1 : J →* J)) z =
        GH.push (MonoidHom.inl Z J) (GH.push (MonoidHom.fst Z J) z) :=
      (GH.push_comp_eq z fun _ => rfl).symm
    have h2 : GH.push (MonoidHom.prodMap (1 : Z →* Z) (MonoidHom.id J)) z =
        GH.push (MonoidHom.inr Z J) (GH.push (MonoidHom.snd Z J) z) :=
      (GH.push_comp_eq z fun _ => rfl).symm
    rw [GH.mixed, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, h1, h2]
    abel
  have hfst : GH.push (MonoidHom.fst Z J) z = 0 := gh_mulInt_neg2_eq_zero _
  have hsnd : GH.push (MonoidHom.snd Z J) z = 0 := by
    apply h2J
    rw [wedgeAb_push, hz, map_zero, map_zero]
  have hmix_eq : z = GH.mixed z := by
    rw [hfst, hsnd, map_zero, map_zero, add_zero, zero_add] at hdecomp
    exact hdecomp
  have hex_y : ∃ y : GH J (-1), GH.mixed z = GH.cross (by decide : (-1 : ℤ) + -1 = -2) g1 y := by
    refine GH.mixed_span BarGen.assemblyStep (by decide : (-2 : ℤ) < 0)
      (fun w => ∃ y : GH J (-1), w = GH.cross (by decide : (-1 : ℤ) + -1 = -2) g1 y)
      ⟨0, by simp⟩
      (fun a b ⟨ya, ha⟩ ⟨yb, hb⟩ => ⟨ya + yb, by rw [ha, hb, map_add]⟩)
      (fun i j hij hi hj x y => ?_) z
    obtain rfl : i = -1 := by omega
    obtain rfl : j = -1 := by omega
    obtain ⟨q, rfl⟩ := gh_mulInt_neg1_span x
    refine ⟨q • y, ?_⟩
    rw [map_rat_smul, AddMonoidHom.smul_apply, map_rat_smul]
  obtain ⟨y, hy⟩ := hex_y
  rw [hmix_eq, hy] at hz ⊢
  let fZ : Additive Z →ₗ[ℤ] ℤ :=
    { toFun := fun n => Multiplicative.toAdd (Additive.toMul n)
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => by
        change Multiplicative.toAdd (Additive.toMul a ^ r) = r * Multiplicative.toAdd (Additive.toMul a)
        rw [toAdd_zpow, smul_eq_mul] }
  let evZ : UA Z →ₗ[ℚ] ℚ :=
    (TensorProduct.rid ℤ ℚ).toLinearMap.comp
      (TensorProduct.map (LinearMap.id (R := ℤ) (M := ℚ)) fZ) |>.toAddMonoidHom.toRatLinearMap
  have hevZ_g1 : evZ (ab1 Z g1) = 1 := by
    rw [ab1_cl (cycle_bar1 _ 1), bar1, ab1Chain_single]
    change evZ ((1 : ℚ) • uA (Multiplicative.ofAdd 1 * (1 : Z)⁻¹)) = 1
    rw [inv_one, mul_one, one_smul]
    change (TensorProduct.rid ℤ ℚ) ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) = 1
    exact (TensorProduct.rid_tmul (1 : ℚ) (1 : ℤ)).trans (one_smul ℤ (1 : ℚ))
  let proj : W2A (Z × J) →ₗ[ℚ] UA J :=
    (TensorProduct.lid ℚ (UA J)).toLinearMap.comp
      (TensorProduct.map (evZ.comp (mapUA (MonoidHom.fst Z J))) (mapUA (MonoidHom.snd Z J)))
  have hproj_wedge : ∀ (u : UA Z) (v : UA J),
      proj (wedgeUA (mapUA (MonoidHom.inl Z J) u) (mapUA (MonoidHom.inr Z J) v)) = evZ u • v := by
    intro u v
    have hfl : mapUA (MonoidHom.fst Z J) (mapUA (MonoidHom.inl Z J) u) = u := by
      have hcomp : ((mapUA (MonoidHom.fst Z J)).comp (mapUA (MonoidHom.inl Z J))).restrictScalars ℤ =
          (LinearMap.id (R := ℚ) (M := UA Z)).restrictScalars ℤ := by
        apply TensorProduct.ext'; intro q a
        change mapUA (MonoidHom.fst Z J) (mapUA (MonoidHom.inl Z J) (q ⊗ₜ[ℤ] a)) = q ⊗ₜ[ℤ] a
        simp only [mapUA, LinearMap.baseChange_tmul]; rfl
      exact LinearMap.congr_fun hcomp u
    have hfr : mapUA (MonoidHom.fst Z J) (mapUA (MonoidHom.inr Z J) v) = 0 := by
      have hcomp : ((mapUA (MonoidHom.fst Z J)).comp (mapUA (MonoidHom.inr Z J))).restrictScalars ℤ =
          (0 : UA J →ₗ[ℚ] UA Z).restrictScalars ℤ := by
        apply TensorProduct.ext'; intro q a
        change mapUA (MonoidHom.fst Z J) (mapUA (MonoidHom.inr Z J) (q ⊗ₜ[ℤ] a)) = 0
        simp only [mapUA, LinearMap.baseChange_tmul]
        change q ⊗ₜ[ℤ] (0 : Additive Z) = 0
        exact TensorProduct.tmul_zero _ _
      exact LinearMap.congr_fun hcomp v
    have hsl : mapUA (MonoidHom.snd Z J) (mapUA (MonoidHom.inl Z J) u) = 0 := by
      have hcomp : ((mapUA (MonoidHom.snd Z J)).comp (mapUA (MonoidHom.inl Z J))).restrictScalars ℤ =
          (0 : UA Z →ₗ[ℚ] UA J).restrictScalars ℤ := by
        apply TensorProduct.ext'; intro q a
        change mapUA (MonoidHom.snd Z J) (mapUA (MonoidHom.inl Z J) (q ⊗ₜ[ℤ] a)) = 0
        simp only [mapUA, LinearMap.baseChange_tmul]
        change q ⊗ₜ[ℤ] (0 : Additive J) = 0
        exact TensorProduct.tmul_zero _ _
      exact LinearMap.congr_fun hcomp u
    have hsr : mapUA (MonoidHom.snd Z J) (mapUA (MonoidHom.inr Z J) v) = v := by
      have hcomp : ((mapUA (MonoidHom.snd Z J)).comp (mapUA (MonoidHom.inr Z J))).restrictScalars ℤ =
          (LinearMap.id (R := ℚ) (M := UA J)).restrictScalars ℤ := by
        apply TensorProduct.ext'; intro q a
        change mapUA (MonoidHom.snd Z J) (mapUA (MonoidHom.inr Z J) (q ⊗ₜ[ℤ] a)) = q ⊗ₜ[ℤ] a
        simp only [mapUA, LinearMap.baseChange_tmul]; rfl
      exact LinearMap.congr_fun hcomp v
    simp only [proj, wedgeUA, map_sub, LinearMap.comp_apply, TensorProduct.map_tmul,
      hfl, hfr, hsl, hsr, map_zero, TensorProduct.tmul_zero, sub_zero,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  have hab_y : ab1 J y = 0 := by
    rcases wedgeAb_cross g1 y with hwc | hwc
    · rw [hwc] at hz
      have h0 := congrArg proj hz
      rw [map_zero, map_smul, hproj_wedge, hevZ_g1, one_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    · rw [hwc] at hz
      have h0 := congrArg proj hz
      rw [map_zero, map_smul, hproj_wedge, hevZ_g1, one_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have hy0 : y = 0 := h1J (hab_y.trans (map_zero _).symm)
  rw [hy0, map_zero]

/-- `wedgeAb` is injective on `G × F` whenever `F` is finite and `wedgeAb G` is injective. -/
lemma wedgeAb_prod_finite_injective {G F : Type} [CommGroup G] [CommGroup F] [Finite F]
    (h2G : Function.Injective (wedgeAb G)) :
    Function.Injective (wedgeAb (G × F)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hmix : GH.mixed z = 0 := by
    refine GH.mixed_span BarGen.assemblyStep (by decide : (-2 : ℤ) < 0) (fun w => w = 0) rfl
      (fun a b ha hb => by rw [ha, hb, add_zero]) (fun i j hij hi hj x y => ?_) z
    have hy0 : y = 0 := chains_vanish F (ne_of_lt hj) y
    rw [hy0, map_zero]
  have hdecomp : z = GH.push (MonoidHom.inl G F) (GH.push (MonoidHom.fst G F) z) +
      GH.push (MonoidHom.inr G F) (GH.push (MonoidHom.snd G F) z) := by
    have h1 : GH.push (MonoidHom.prodMap (MonoidHom.id G) (1 : F →* F)) z =
        GH.push (MonoidHom.inl G F) (GH.push (MonoidHom.fst G F) z) :=
      (GH.push_comp_eq z fun _ => rfl).symm
    have h2 : GH.push (MonoidHom.prodMap (1 : G →* G) (MonoidHom.id F)) z =
        GH.push (MonoidHom.inr G F) (GH.push (MonoidHom.snd G F) z) :=
      (GH.push_comp_eq z fun _ => rfl).symm
    rw [GH.mixed, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, h1, h2] at hmix
    exact eq_of_sub_eq_zero (by rw [← sub_sub]; exact hmix)
  have hfst : GH.push (MonoidHom.fst G F) z = 0 := by
    apply h2G
    rw [wedgeAb_push, hz, map_zero, map_zero]
  have hsnd : GH.push (MonoidHom.snd G F) z = 0 := chains_vanish F (by decide) _
  rw [hdecomp, hfst, hsnd, map_zero, map_zero, add_zero]

lemma wedgeAb_equiv_injective {A B : Type} [CommGroup A] [CommGroup B] (e : A ≃* B)
    (hB : Function.Injective (wedgeAb B)) : Function.Injective (wedgeAb A) := by
  intro x y hxy
  have h1 : GH.push e.toMonoidHom x = GH.push e.toMonoidHom y := by
    apply hB
    rw [wedgeAb_push, wedgeAb_push, hxy]
  have h2 := congrArg (GH.push e.symm.toMonoidHom) h1
  rwa [GH.push_left_inverse x e.symm_apply_apply, GH.push_left_inverse y e.symm_apply_apply] at h2

/-- `ab1` and `wedgeAb` are injective on `(Fin n → Multiplicative ℤ)` for all `n : ℕ`. -/
lemma ab1_wedgeAb_fin_mulInt_injective (n : ℕ) :
    Function.Injective (ab1 (Fin n → Multiplicative ℤ)) ∧
    Function.Injective (wedgeAb (Fin n → Multiplicative ℤ)) := by
  induction n with
  | zero =>
    have : Finite (Fin 0 → Multiplicative ℤ) := inferInstance
    exact ⟨fun x y _ => (chains_vanish _ (by decide) x).trans (chains_vanish _ (by decide) y).symm,
      fun x y _ => (chains_vanish _ (by decide) x).trans (chains_vanish _ (by decide) y).symm⟩
  | succ n ih =>
    let e : (Fin (n + 1) → Multiplicative ℤ) ≃* Multiplicative ℤ × (Fin n → Multiplicative ℤ) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => Prod.ext rfl (funext fun _ => rfl)
        map_mul' := fun f g => Prod.ext rfl (funext fun _ => rfl) }
    constructor
    · intro x y hxy
      have h1 : GH.push e.toMonoidHom x = GH.push e.toMonoidHom y := by
        apply ab1_prod_injective ab1_mulInt_injective ih.1
        rw [ab1_push, ab1_push, hxy]
      have h2 := congrArg (GH.push e.symm.toMonoidHom) h1
      rwa [GH.push_left_inverse x e.symm_apply_apply, GH.push_left_inverse y e.symm_apply_apply] at h2
    · exact wedgeAb_equiv_injective e (wedgeAb_mulInt_prod_injective ih.1 ih.2)

/-- `wedgeAb` is injective on every finitely generated abelian group. -/
lemma wedgeAb_fg_injective (H : Type) [CommGroup H] [Group.FG H] :
    Function.Injective (wedgeAb H) := by
  classical
  have hfin : Module.Finite ℤ (Additive H) := by
    obtain ⟨S, hS⟩ := Group.FG.out (G := H)
    refine Module.Finite.of_fg_top ?_
    rw [Submodule.fg_iff_addSubgroup_fg]
    refine ⟨S.image Additive.ofMul, ?_⟩
    rw [Submodule.top_toAddSubgroup, eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := Additive.ofMul.surjective x
    have hy : y ∈ Subgroup.closure (S : Set H) := by rw [hS]; trivial
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      exact AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
    | one => exact AddSubgroup.zero_mem _
    | mul a b _ _ iha ihb => exact AddSubgroup.add_mem _ (iha trivial) (ihb trivial)
    | inv a _ iha => exact AddSubgroup.neg_mem _ (iha trivial)
  obtain ⟨n, ι, hι, p, hp, e, ⟨iso⟩⟩ := Module.equiv_free_prod_directSum ℤ (Additive H)
  let : Fintype ι := hι
  let T := ⨁ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i))
  have hfinT : Finite T := by
    have hcomp : ∀ i : ι, Finite (ℤ ⧸ (ℤ ∙ (p i ^ e i))) := by
      intro i
      have hne : p i ^ e i ≠ 0 := pow_ne_zero (e i) (hp i).ne_zero
      let g : ZMod (p i ^ e i).natAbs →+ ℤ ⧸ (ℤ ∙ (p i ^ e i)) :=
        ZMod.lift (p i ^ e i).natAbs
          ⟨(Submodule.mkQ (ℤ ∙ (p i ^ e i))).toAddMonoidHom, by
            change Submodule.mkQ _ ((p i ^ e i).natAbs : ℤ) = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
            rcases Int.natAbs_eq (p i ^ e i) with h | h
            · exact ⟨1, by rw [one_smul]; exact h⟩
            · exact ⟨-1, by rw [neg_smul, one_smul]; linarith⟩⟩
      have hsurj : Function.Surjective g := by
        intro q
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        refine ⟨(m : ZMod (p i ^ e i).natAbs), ?_⟩
        unfold g
        rw [ZMod.lift_coe]
        rfl
      have : NeZero (p i ^ e i).natAbs := ⟨Int.natAbs_ne_zero.mpr hne⟩
      exact Finite.of_surjective g hsurj
    let := hcomp
    exact Finite.of_equiv (∀ i : ι, ℤ ⧸ (ℤ ∙ (p i ^ e i)))
      (DFinsupp.equivFunOnFintype).symm
  let eFin : (Fin n →₀ ℤ) ≃+ (Fin n → ℤ) := Finsupp.addEquivFunOnFinite
  let eAdd : Additive H ≃+ (Fin n → ℤ) × T :=
    iso.toAddEquiv.trans (AddEquiv.prodCongr eFin (AddEquiv.refl T))
  let eMul : H ≃* (Fin n → Multiplicative ℤ) × Multiplicative T :=
    { toFun := fun h => (fun i => Multiplicative.ofAdd (eAdd (Additive.ofMul h)).1 i,
        Multiplicative.ofAdd (eAdd (Additive.ofMul h)).2)
      invFun := fun q => Additive.toMul (eAdd.symm (fun i => Multiplicative.toAdd (q.1 i),
        Multiplicative.toAdd q.2))
      left_inv := fun h => by
        change Additive.toMul (eAdd.symm (eAdd (Additive.ofMul h))) = h
        simp
      right_inv := fun q => Prod.ext (funext fun i => by
        change Multiplicative.ofAdd ((eAdd (eAdd.symm _)).1 i) = q.1 i
        simp) (by
        change Multiplicative.ofAdd (eAdd (eAdd.symm _)).2 = q.2
        simp)
      map_mul' := fun a b => Prod.ext (funext fun _ => by
        change Multiplicative.ofAdd (eAdd (Additive.ofMul a + Additive.ofMul b)).1 _ = _
        rw [map_add]; rfl) (by
        change Multiplicative.ofAdd (eAdd (Additive.ofMul a + Additive.ofMul b)).2 = _
        rw [map_add]; rfl) }
  let : Finite (Multiplicative T) := hfinT
  exact wedgeAb_equiv_injective eMul
    (wedgeAb_prod_finite_injective (ab1_wedgeAb_fin_mulInt_injective n).2)

/-- **Main Theorem of Section 2 (Abelian `H₂` Injectivity)**:
For ANY commutative group `A`, `wedgeAb A : GH A (-2) →ₗ[ℚ] ⋀² A_ℚ` is INJECTIVE. -/
theorem wedgeAb_injective (A : Type) [CommGroup A] :
    Function.Injective (wedgeAb A) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  let I := { H : Subgroup A // H.FG }
  have : Nonempty I := ⟨⟨⊥, ⟨∅, by simp⟩⟩⟩
  let φ : ∀ i : I, i.1 →* A := fun i => i.1.subtype
  have hinj : ∀ i : I, Function.Injective (φ i) := fun i => Subtype.val_injective
  have hdir : Directed (· ⊆ ·) (fun i : I => Set.range (φ i)) := by
    intro i j
    obtain ⟨Si, hSi⟩ := i.2
    obtain ⟨Sj, hSj⟩ := j.2
    have hfg : (i.1 ⊔ j.1).FG := ⟨Si ∪ Sj, by rw [Finset.coe_union, Subgroup.closure_union, hSi, hSj]⟩
    refine ⟨⟨i.1 ⊔ j.1, hfg⟩, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, Subgroup.mem_sup_left a.2⟩, rfl⟩
    · rintro _ ⟨b, rfl⟩; exact ⟨⟨b.1, Subgroup.mem_sup_right b.2⟩, rfl⟩
  have hcov : ∀ a : A, ∃ i : I, a ∈ Set.range (φ i) := fun a =>
    ⟨⟨Subgroup.closure {a}, ⟨{a}, by simp⟩⟩, ⟨a, Subgroup.subset_closure rfl⟩, rfl⟩
  obtain ⟨i, y, rfl⟩ := chains_union_H φ hinj hdir hcov x
  change GH.push (φ i) y = 0
  have hfg_i : Group.FG i.1 := by
    obtain ⟨S, hS⟩ := i.2
    refine ⟨⟨S.attach.image fun s => (⟨s.1, by rw [← hS]; exact Subgroup.subset_closure s.2⟩ : i.1), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨a, ha_mem⟩ _
    have ha : a ∈ Subgroup.closure (S : Set A) := by rw [hS]; exact ha_mem
    induction ha using Subgroup.closure_induction with
    | mem z hz =>
      exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩))
    | one => exact Subgroup.one_mem _
    | mul u v hu hv ihu ihv =>
      exact Subgroup.mul_mem _ (ihu (by rw [← hS]; exact hu) trivial) (ihv (by rw [← hS]; exact hv) trivial)
    | inv u hu ihu =>
      exact Subgroup.inv_mem _ (ihu (by rw [← hS]; exact hu) trivial)
  have hy0 : y = 0 := by
    apply @wedgeAb_fg_injective i.1 _ hfg_i
    rw [map_zero]
    apply mapW2A_injective (hinj i)
    rw [map_zero, ← wedgeAb_push]
    exact hx
  rw [hy0, map_zero]

end AbelianH2

/-! ## Section 3: Borel–Torus `H₂` Isomorphism via Center Dilation -/

section BorelTorusH2

variable {K : Type} [Field K]

/-- Extensionality for `GL2 K` via `gl2Mat` (which has explicit `Fin 2` indices). -/
lemma gl2_ext {g h : GL2 K} (heq : gl2Mat g = gl2Mat h) : g = h :=
  Units.ext heq

@[simp] lemma gl2Mat_one : gl2Mat (1 : GL2 K) = (1 : Matrix (Fin 2) (Fin 2) K) := rfl
@[simp] lemma gl2Mat_mul (a b : GL2 K) : gl2Mat (a * b) = gl2Mat a * gl2Mat b := rfl

/-- The upper-triangular Borel subgroup `B(K) ≤ GL₂(K)`. -/
def BorelSub (K : Type) [Field K] : Subgroup (GL2 K) where
  carrier := { g : GL2 K | gl2Mat g 1 0 = 0 }
  mul_mem' {a b} ha hb := by
    change gl2Mat a 1 0 = 0 at ha
    change gl2Mat b 1 0 = 0 at hb
    change (gl2Mat a * gl2Mat b) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    simp
  inv_mem' {a} ha := by
    change gl2Mat a 1 0 = 0 at ha
    change gl2InvMat a 1 0 = 0
    have hmul : (gl2InvMat a * gl2Mat a) 1 0 = 0 := by
      have : gl2InvMat a * gl2Mat a = 1 := a.inv_val
      rw [this]; simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, mul_zero, add_zero] at hmul
    have ha00 : gl2Mat a 0 0 ≠ 0 := by
      intro h0
      have hdet : (gl2Mat a).det ≠ 0 := a.det_ne_zero
      rw [Matrix.det_fin_two, h0, ha] at hdet
      simp at hdet
    exact (mul_eq_zero.mp hmul).resolve_right ha00

/-- Shorthand for the Borel subgroup type `B(K)`. -/
abbrev Borel (K : Type) [Field K] : Type := BorelSub K

/-- The diagonal torus `T(K) = Kˣ × Kˣ`. -/
abbrev Torus (K : Type) [Field K] : Type := Kˣ × Kˣ

/-- The unipotent radical `U(K) = Multiplicative K`. -/
abbrev Unip (K : Type) [Field K] : Type := Multiplicative K

lemma borel_10 (b : Borel K) : gl2Mat b.1 1 0 = 0 := b.2

lemma borel_00_ne_zero (b : Borel K) : gl2Mat b.1 0 0 ≠ 0 := by
  intro h0
  have hdet : (gl2Mat b.1).det ≠ 0 := b.1.det_ne_zero
  rw [Matrix.det_fin_two, h0, borel_10 b] at hdet
  simp at hdet

lemma borel_11_ne_zero (b : Borel K) : gl2Mat b.1 1 1 ≠ 0 := by
  intro h1
  have hdet : (gl2Mat b.1).det ≠ 0 := b.1.det_ne_zero
  rw [Matrix.det_fin_two, h1, borel_10 b] at hdet
  simp at hdet

/-- Projection `B(K) →* T(K)` extracting the diagonal entries `(b₀₀, b₁₁)`. -/
def borelToTorus : Borel K →* Torus K where
  toFun b := (Units.mk0 (gl2Mat b.1 0 0) (borel_00_ne_zero b),
    Units.mk0 (gl2Mat b.1 1 1) (borel_11_ne_zero b))
  map_one' := Prod.ext (Units.ext rfl) (Units.ext rfl)
  map_mul' a b := by
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · change (gl2Mat a.1 * gl2Mat b.1) 0 0 = gl2Mat a.1 0 0 * gl2Mat b.1 0 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, borel_10 b]
    · change (gl2Mat a.1 * gl2Mat b.1) 1 1 = gl2Mat a.1 1 1 * gl2Mat b.1 1 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, borel_10 a]

/-- Inclusion `T(K) →* B(K)` sending `(a, d) ↦ diag(a, d)`. -/
def torusToBorel : Torus K →* Borel K where
  toFun t :=
    let M : Matrix (Fin 2) (Fin 2) K := !![(t.1 : K), 0; 0, (t.2 : K)]
    have hM : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp [M, t.1.ne_zero, t.2.ne_zero]
    ⟨mkGL2 M hM, by change gl2Mat (mkGL2 M hM) 1 0 = 0; simp [gl2Mat_mkGL2, M]⟩
  map_one' := by
    apply Subtype.ext; apply gl2_ext; ext i j
    change gl2Mat (mkGL2 _ _) i j = (1 : Matrix (Fin 2) (Fin 2) K) i j
    fin_cases i <;> fin_cases j <;> simp [gl2Mat_mkGL2]
  map_mul' a b := by
    apply Subtype.ext; apply gl2_ext; ext i j
    simp only [Subgroup.coe_mul, gl2Mat_mul, gl2Mat_mkGL2]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Inclusion `U(K) →* B(K)` sending `ofAdd x ↦ [[1, x], [0, 1]]`. -/
def unipToBorel : Unip K →* Borel K where
  toFun u :=
    let x : K := Multiplicative.toAdd u
    let M : Matrix (Fin 2) (Fin 2) K := !![1, x; 0, 1]
    have hM : M.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [M]
    ⟨mkGL2 M hM, by change gl2Mat (mkGL2 M hM) 1 0 = 0; simp [gl2Mat_mkGL2, M]⟩
  map_one' := by
    apply Subtype.ext; apply gl2_ext; ext i j
    change gl2Mat (mkGL2 _ _) i j = (1 : Matrix (Fin 2) (Fin 2) K) i j
    fin_cases i <;> fin_cases j <;> simp [gl2Mat_mkGL2]
  map_mul' a b := by
    apply Subtype.ext; apply gl2_ext; ext i j
    simp only [Subgroup.coe_mul, gl2Mat_mul, gl2Mat_mkGL2]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma unipToBorel_injective : Function.Injective (unipToBorel (K := K)) := by
  intro a b h
  have h01 : gl2Mat (unipToBorel a).1 0 1 = gl2Mat (unipToBorel b).1 0 1 :=
    congrArg (fun g : Borel K => gl2Mat g.1 0 1) h
  simp only [unipToBorel, MonoidHom.coe_mk, OneHom.coe_mk, gl2Mat_mkGL2,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h01
  exact Multiplicative.toAdd.injective h01

/-- Unipotent part `u(b) ∈ U(K)` of `b ∈ B(K)` so that `b = unipToBorel (borelUnip b) * torusToBorel (borelToTorus b)`. -/
def borelUnip (b : Borel K) : Unip K :=
  Multiplicative.ofAdd (gl2Mat b.1 0 1 / gl2Mat b.1 1 1)

lemma borel_eq_unip_mul_torus (b : Borel K) :
    b = unipToBorel (borelUnip b) * torusToBorel (borelToTorus b) := by
  apply Subtype.ext; apply gl2_ext; ext i j
  change gl2Mat b.1 i j = (gl2Mat (unipToBorel (borelUnip b)).1 * gl2Mat (torusToBorel (borelToTorus b)).1) i j
  fin_cases i <;> fin_cases j
  · simp [unipToBorel, torusToBorel, borelToTorus, borelUnip, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [unipToBorel, torusToBorel, borelToTorus, borelUnip, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two,
      div_mul_cancel₀ _ (borel_11_ne_zero b)]
  · simp [borel_10 b, unipToBorel, torusToBorel, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [unipToBorel, torusToBorel, borelToTorus, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Action of `T(K)` on `U(K)` by conjugation inside `B(K)`. -/
def torusConjUnip (t : Torus K) (u : Unip K) : Unip K :=
  Multiplicative.ofAdd (((t.1 : K) / (t.2 : K)) * Multiplicative.toAdd u)

lemma torus_mul_unip_eq (t : Torus K) (u : Unip K) :
    torusToBorel t * unipToBorel u = unipToBorel (torusConjUnip t u) * torusToBorel t := by
  apply Subtype.ext; apply gl2_ext; ext i j
  change (gl2Mat (torusToBorel t).1 * gl2Mat (unipToBorel u).1) i j =
    (gl2Mat (unipToBorel (torusConjUnip t u)).1 * gl2Mat (torusToBorel t).1) i j
  fin_cases i <;> fin_cases j
  · simp [torusToBorel, unipToBorel, torusConjUnip, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [torusToBorel, unipToBorel, torusConjUnip, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [t.2.ne_zero]
  · simp [torusToBorel, unipToBorel, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [torusToBorel, unipToBorel, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]

lemma borelUnip_mul (a b : Borel K) :
    borelUnip (a * b) = borelUnip a * torusConjUnip (borelToTorus a) (borelUnip b) := by
  apply unipToBorel_injective
  have h1 := borel_eq_unip_mul_torus (a * b)
  have h2 : a * b = (unipToBorel (borelUnip a) * unipToBorel (torusConjUnip (borelToTorus a) (borelUnip b))) *
      torusToBorel (borelToTorus (a * b)) := by
    calc a * b
        = (unipToBorel (borelUnip a) * torusToBorel (borelToTorus a)) *
            (unipToBorel (borelUnip b) * torusToBorel (borelToTorus b)) := by
              rw [← borel_eq_unip_mul_torus a, ← borel_eq_unip_mul_torus b]
      _ = unipToBorel (borelUnip a) * (torusToBorel (borelToTorus a) * unipToBorel (borelUnip b)) *
            torusToBorel (borelToTorus b) := by group
      _ = unipToBorel (borelUnip a) * (unipToBorel (torusConjUnip (borelToTorus a) (borelUnip b)) *
            torusToBorel (borelToTorus a)) * torusToBorel (borelToTorus b) := by
              rw [torus_mul_unip_eq]
      _ = (unipToBorel (borelUnip a) * unipToBorel (torusConjUnip (borelToTorus a) (borelUnip b))) *
            torusToBorel (borelToTorus (a * b)) := by rw [map_mul, map_mul]; group
  rw [map_mul]
  exact mul_right_cancel (h1.symm.trans h2)

lemma torusConjUnip_mul (t : Torus K) (u v : Unip K) :
    torusConjUnip t (u * v) = torusConjUnip t u * torusConjUnip t v := by
  apply unipToBorel_injective
  have h1 := torus_mul_unip_eq t (u * v)
  have h2 : torusToBorel t * unipToBorel (u * v) =
      (unipToBorel (torusConjUnip t u) * unipToBorel (torusConjUnip t v)) * torusToBorel t := by
    rw [map_mul, ← mul_assoc, torus_mul_unip_eq, mul_assoc, torus_mul_unip_eq, ← mul_assoc]
  rw [map_mul]
  exact mul_right_cancel (h1.symm.trans h2)

private lemma tuple_single_eq_smul_bar2 {G : Type} [Group G] (v : Fin 3 → G) (q : ℚ) :
    Tuple.single (n := 2) (G := G) rfl v q = q • bar2 (v 1 * (v 0)⁻¹) (v 2 * (v 1)⁻¹) 1 := by
  have hm := congrArg (fun f => f q) (Tuple.single_mul (n := 2) (G := G) rfl v (v 0)⁻¹)
  rw [← hm]
  have heq : (fun i => v i * (v 0)⁻¹) = ![1, v 1 * (v 0)⁻¹, (v 2 * (v 1)⁻¹) * (v 1 * (v 0)⁻¹)] := by
    funext i; fin_cases i
    · exact mul_inv_cancel (v 0)
    · rfl
    · change v 2 * (v 0)⁻¹ = (v 2 * (v 1)⁻¹) * (v 1 * (v 0)⁻¹)
      rw [mul_assoc, inv_mul_cancel_left]
  rw [heq]
  change SC.single _ rfl _ q = q • SC.single _ rfl _ 1
  rw [← SC.single_smul]; simp

private lemma chainsMap_bar2 {G J : Type} [Group G] [Group J] (ψ : G →* J) (a b : G) :
    (MixedTate.KTheory.Stable.chainsMap ψ).f (-2) (bar2 a b 1) = bar2 (ψ a) (ψ b) 1 := by
  rw [bar2, barTuple2, Tuple.map_single]
  have h : (⇑ψ ∘ ![1, a, b * a]) = ![1, ψ a, ψ b * ψ a] := by
    funext i; fin_cases i <;> simp
  rw [h]; rfl

private def borelConjTerm (t : Torus K) (u : Unip K) : (Chains (Borel K)).E (-2) :=
  bar2 (torusToBorel t) (unipToBorel (torusConjUnip t u)) 1 -
    bar2 (unipToBorel u) (torusToBorel t) 1

private def borelW : (Chains (Borel K)).E (-2) →+ (Chains (Borel K)).E (-3) :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 2, _ =>
      let b₁ := v 1 * (v 0)⁻¹
      let b₂ := v 2 * (v 1)⁻¹
      let t₁ := torusToBorel (borelToTorus b₁)
      let t₂ := torusToBorel (borelToTorus b₂)
      let u₁ := unipToBorel (borelUnip b₁)
      let u₂ := unipToBorel (borelUnip b₂)
      let u₁' := unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁))
      LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ ((Chains (Borel K)).E (-3))
        (-bar3 t₁ u₁ b₂ 1 + bar3 t₁ t₂ (u₂ * u₁') 1 + bar3 u₁ t₂ u₂ 1 - bar3 t₂ u₁' u₂ 1))

private def borelYUT : (Chains (Borel K)).E (-2) →+ (Chains (Borel K)).E (-2) :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 2, _ =>
      let b₁ := v 1 * (v 0)⁻¹
      let b₂ := v 2 * (v 1)⁻¹
      LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ ((Chains (Borel K)).E (-2))
        (borelConjTerm (borelToTorus b₂) (borelUnip b₁)))

private def borelYUU : (Chains (Borel K)).E (-2) →+ (Chains (Unip K)).E (-2) :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 2, _ =>
      let b₁ := v 1 * (v 0)⁻¹
      let b₂ := v 2 * (v 1)⁻¹
      LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ ((Chains (Unip K)).E (-2))
        (-bar2 (torusConjUnip (borelToTorus b₂) (borelUnip b₁)) (borelUnip b₂) 1))

private def borelS1 : (Chains (Borel K)).E (-1) →+ (Chains (Borel K)).E (-2) :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 1, _ =>
      let b := v 1 * (v 0)⁻¹
      LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ ((Chains (Borel K)).E (-2))
        (bar2 (torusToBorel (borelToTorus b)) (unipToBorel (borelUnip b)) 1))

private def borelV : (Chains (Borel K)).E (-2) →+ (Chains (Borel K)).E (-3) :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 2, _ =>
      let b₁ := v 1 * (v 0)⁻¹
      let b₂ := v 2 * (v 1)⁻¹
      let t := torusToBorel (borelToTorus b₂)
      let u := unipToBorel (borelUnip b₁)
      let u' := unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁))
      LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ ((Chains (Borel K)).E (-3))
        (bar3 t u' u' 1 - bar3 u t u' 1 + bar3 u u t 1))

private def borelVUU : (Chains (Borel K)).E (-2) →+ (Chains (Unip K)).E (-2) :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 2, _ =>
      let b₁ := v 1 * (v 0)⁻¹
      let b₂ := v 2 * (v 1)⁻¹
      let u := borelUnip b₁
      let u' := torusConjUnip (borelToTorus b₂) u
      LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ ((Chains (Unip K)).E (-2))
        (bar2 u' u' 1 - bar2 u u 1))

private lemma borelW_bar2 (b₁ b₂ : Borel K) :
    borelW (bar2 b₁ b₂ 1) =
      -bar3 (torusToBorel (borelToTorus b₁)) (unipToBorel (borelUnip b₁)) b₂ 1 +
        bar3 (torusToBorel (borelToTorus b₁)) (torusToBorel (borelToTorus b₂))
          (unipToBorel (borelUnip b₂) * unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁))) 1 +
        bar3 (unipToBorel (borelUnip b₁)) (torusToBorel (borelToTorus b₂)) (unipToBorel (borelUnip b₂)) 1 -
        bar3 (torusToBorel (borelToTorus b₂)) (unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁)))
          (unipToBorel (borelUnip b₂)) 1 := by
  unfold borelW
  rw [bar2, barTuple2, Tuple.desc_single _ rfl ![1, b₁, b₂ * b₁] (1 : ℚ) fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, mul_one, mul_inv_cancel_right,
    LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, one_smul]

private lemma borelYUT_bar2 (b₁ b₂ : Borel K) :
    borelYUT (bar2 b₁ b₂ 1) = borelConjTerm (borelToTorus b₂) (borelUnip b₁) := by
  unfold borelYUT
  rw [bar2, barTuple2, Tuple.desc_single _ rfl ![1, b₁, b₂ * b₁] (1 : ℚ) fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, mul_one, mul_inv_cancel_right,
    LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, one_smul]

private lemma borelYUU_bar2 (b₁ b₂ : Borel K) :
    borelYUU (bar2 b₁ b₂ 1) =
      -bar2 (torusConjUnip (borelToTorus b₂) (borelUnip b₁)) (borelUnip b₂) 1 := by
  unfold borelYUU
  rw [bar2, barTuple2, Tuple.desc_single _ rfl ![1, b₁, b₂ * b₁] (1 : ℚ) fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, mul_one, mul_inv_cancel_right,
    LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, one_smul]

private lemma borelS1_bar1 (b : Borel K) :
    borelS1 (bar1 b 1) = bar2 (torusToBorel (borelToTorus b)) (unipToBorel (borelUnip b)) 1 := by
  unfold borelS1
  rw [bar1, Tuple.desc_single _ rfl ![1, b] (1 : ℚ) fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, mul_one,
    LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, one_smul]

private lemma borelV_bar2 (b₁ b₂ : Borel K) :
    borelV (bar2 b₁ b₂ 1) =
      bar3 (torusToBorel (borelToTorus b₂)) (unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁)))
          (unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁))) 1 -
        bar3 (unipToBorel (borelUnip b₁)) (torusToBorel (borelToTorus b₂))
          (unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁))) 1 +
        bar3 (unipToBorel (borelUnip b₁)) (unipToBorel (borelUnip b₁)) (torusToBorel (borelToTorus b₂)) 1 := by
  unfold borelV
  rw [bar2, barTuple2, Tuple.desc_single _ rfl ![1, b₁, b₂ * b₁] (1 : ℚ) fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, mul_one, mul_inv_cancel_right,
    LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, one_smul]

private lemma borelVUU_bar2 (b₁ b₂ : Borel K) :
    borelVUU (bar2 b₁ b₂ 1) =
      bar2 (torusConjUnip (borelToTorus b₂) (borelUnip b₁))
          (torusConjUnip (borelToTorus b₂) (borelUnip b₁)) 1 -
        bar2 (borelUnip b₁) (borelUnip b₁) 1 := by
  unfold borelVUU
  rw [bar2, barTuple2, Tuple.desc_single _ rfl ![1, b₁, b₂ * b₁] (1 : ℚ) fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, mul_one, mul_inv_cancel_right,
    LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, one_smul]

private lemma d_borelW (c : (Chains (Borel K)).E (-2)) :
    (Chains (Borel K)).d (by decide : (-3 : ℤ) + 1 = -2) (borelW c) =
      c - (MixedTate.KTheory.Stable.chainsMap (torusToBorel.comp borelToTorus)).f (-2) c +
        borelS1 ((Chains (Borel K)).d (by decide : (-2 : ℤ) + 1 = -1) c) +
        borelYUT c + (MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) (borelYUU c) := by
  induction c using Tuple.induction with
  | zero => simp
  | add a b iha ihb =>
    simp only [map_add, iha, ihb]; abel
  | single n hn v q =>
    obtain rfl : n = 2 := by omega
    rw [tuple_single_eq_smul_bar2]
    simp only [map_rat_smul, ← smul_add, ← smul_sub]
    congr 1
    set b₁ := v 1 * (v 0)⁻¹
    set b₂ := v 2 * (v 1)⁻¹
    rw [borelW_bar2, borelYUT_bar2, borelYUU_bar2, d_bar2]
    simp only [map_sub, map_add, map_neg, borelS1_bar1, chainsMap_bar2]
    rw [d_bar3, d_bar3, d_bar3, d_bar3]
    have hb1 : unipToBorel (borelUnip b₁) * torusToBorel (borelToTorus b₁) = b₁ :=
      (borel_eq_unip_mul_torus b₁).symm
    have hb2 : unipToBorel (borelUnip b₂) * torusToBorel (borelToTorus b₂) = b₂ :=
      (borel_eq_unip_mul_torus b₂).symm
    have hconj : torusToBorel (borelToTorus b₂) * unipToBorel (borelUnip b₁) =
        unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁)) * torusToBorel (borelToTorus b₂) :=
      torus_mul_unip_eq _ _
    have hb2u1 : b₂ * unipToBorel (borelUnip b₁) =
        (unipToBorel (borelUnip b₂) * unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁))) *
          torusToBorel (borelToTorus b₂) := by
      calc b₂ * unipToBorel (borelUnip b₁)
          = (unipToBorel (borelUnip b₂) * torusToBorel (borelToTorus b₂)) * unipToBorel (borelUnip b₁) := by rw [hb2]
        _ = (unipToBorel (borelUnip b₂) * unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁))) *
              torusToBorel (borelToTorus b₂) := by rw [mul_assoc, hconj, ← mul_assoc]
    have hpi21 : torusToBorel (borelToTorus (b₂ * b₁)) =
        torusToBorel (borelToTorus b₂) * torusToBorel (borelToTorus b₁) := by rw [map_mul, map_mul]
    have hu21 : unipToBorel (borelUnip (b₂ * b₁)) =
        unipToBorel (borelUnip b₂) * unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁)) := by
      rw [borelUnip_mul, map_mul]
    rw [hb1, hb2, hb2u1, ← hconj, hpi21, hu21]
    dsimp only [borelConjTerm, MonoidHom.comp_apply]
    abel

private def borelC2 [CharZero K] : Borel K :=
  torusToBorel (Units.mk0 (2 : K) two_ne_zero, 1)

private def borelPhi2 [CharZero K] : Borel K →* Borel K :=
  MulAut.conj (borelC2 (K := K))

private def unipMul2 : Unip K →* Unip K where
  toFun u := u * u
  map_one' := mul_one 1
  map_mul' a b := by rw [mul_mul_mul_comm]

private lemma borelPhi2_unip [CharZero K] (u : Unip K) :
    borelPhi2 (unipToBorel u) = unipToBorel (unipMul2 u) := by
  change borelC2 * unipToBorel u * borelC2⁻¹ = unipToBorel (u * u)
  dsimp only [borelC2]
  rw [torus_mul_unip_eq, mul_inv_cancel_right]
  congr 1
  apply Multiplicative.toAdd.injective
  change ((2 : K) / 1) * Multiplicative.toAdd u = Multiplicative.toAdd u + Multiplicative.toAdd u
  ring

private lemma borelPhi2_torus [CharZero K] (t : Torus K) :
    borelPhi2 (torusToBorel t) = torusToBorel t := by
  change borelC2 * torusToBorel t * borelC2⁻¹ = torusToBorel t
  have hcomm : borelC2 * torusToBorel t = torusToBorel t * borelC2 := by
    dsimp only [borelC2]; rw [← map_mul, ← map_mul, mul_comm]
  rw [hcomm, mul_inv_cancel_right]

private lemma d_borelV [CharZero K] (c : (Chains (Borel K)).E (-2)) :
    (Chains (Borel K)).d (by decide : (-3 : ℤ) + 1 = -2) (borelV c) =
      (MixedTate.KTheory.Stable.chainsMap (borelPhi2 (K := K))).f (-2) (borelYUT c) - (2 : ℚ) • borelYUT c +
        (MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) (borelVUU c) := by
  induction c using Tuple.induction with
  | zero => simp
  | add a b iha ihb =>
    simp only [map_add, smul_add, iha, ihb]; abel
  | single n hn v q =>
    obtain rfl : n = 2 := by omega
    rw [tuple_single_eq_smul_bar2]
    simp only [map_rat_smul, smul_comm (2 : ℚ) q]
    set b₁ := v 1 * (v 0)⁻¹
    set b₂ := v 2 * (v 1)⁻¹
    rw [borelV_bar2, borelYUT_bar2, borelVUU_bar2]
    dsimp only [borelConjTerm]
    simp only [map_sub, map_add, chainsMap_bar2, borelPhi2_torus, borelPhi2_unip]
    rw [d_bar3, d_bar3, d_bar3]
    have hconj : torusToBorel (borelToTorus b₂) * unipToBorel (borelUnip b₁) =
        unipToBorel (torusConjUnip (borelToTorus b₂) (borelUnip b₁)) * torusToBorel (borelToTorus b₂) :=
      torus_mul_unip_eq _ _
    rw [hconj]
    have hmul2 : ∀ u : Unip K, unipToBorel (unipMul2 u) = unipToBorel u * unipToBorel u :=
      fun u => map_mul unipToBorel u u
    rw [hmul2, hmul2]
    module

/-- **Main Theorem of Section 3 (Borel–Torus `H₂` Isomorphism)**:
Over any characteristic-0 field `K`, `GH.push borelToTorus : GH (Borel K) (-2) →+ GH (Torus K) (-2)` is INJECTIVE. -/
theorem borelToTorus_H2_injective [CharZero K] :
    Function.Injective (GH.push (i := -2) (borelToTorus (K := K))) := by
  have hφ2_H : ∀ y : GH (Borel K) (-2), GH.push (borelPhi2 (K := K)) y = y := fun y =>
    congrFun (congrArg DFunLike.coe (gh_push_conj (borelC2 (K := K)))) y
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, hc, rfl⟩ := cl_surj x
  -- Since GH.push borelToTorus (cl c) = 0, torusToBorel ∘ borelToTorus kills cl c!
  have hπ0 : (Chains (Borel K)).cl
      ((MixedTate.KTheory.Stable.chainsMap (torusToBorel.comp borelToTorus)).f (-2) c) = 0 := by
    rw [← Hom.H_cl _ hc]
    change GH.push (torusToBorel.comp borelToTorus) ((Chains (Borel K)).cl c) = 0
    rw [← GH.push_push, hx, map_zero]
  have hcT_cyc : (Chains (Borel K)).Cycle
      ((MixedTate.KTheory.Stable.chainsMap (torusToBorel.comp borelToTorus)).f (-2) c) := hc.map _
  -- By d_borelW, y' := borelYUT c + unipToBorel (borelYUU c) is a 2-cycle homologous to -c!
  let y' : (Chains (Borel K)).E (-2) :=
    borelYUT c + (MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) (borelYUU c)
  have hy'_eq : y' = (Chains (Borel K)).d (by decide : (-3 : ℤ) + 1 = -2) (borelW c) -
      (c - (MixedTate.KTheory.Stable.chainsMap (torusToBorel.comp borelToTorus)).f (-2) c) := by
    have h := d_borelW c
    rw [hc.d_zero, map_zero, add_zero] at h
    dsimp only [y']
    rw [h]; abel
  have hy'_cyc : (Chains (Borel K)).Cycle y' := by
    rw [hy'_eq]
    exact (cycle_d (by decide : (-3 : ℤ) + 1 = -2) (borelW c)).sub (hc.sub hcT_cyc)
  have hcl_y' : (Chains (Borel K)).cl y' = -(Chains (Borel K)).cl c := by
    rw [hy'_eq, cl_sub (cycle_d _ _) (hc.sub hcT_cyc), cl_d, zero_sub,
      cl_sub hc hcT_cyc, hπ0, sub_zero]
  -- Form z_U0 ∈ (Chains (Unip K)).E (-2) such that unipToBorel z_U0 = borelPhi2 y' - 2 y' - d(borelV c)!
  let z_U0 : (Chains (Unip K)).E (-2) :=
    (MixedTate.KTheory.Stable.chainsMap unipMul2).f (-2) (borelYUU c) - (2 : ℚ) • borelYUU c - borelVUU c
  have hzU_eq : (MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) z_U0 =
      (MixedTate.KTheory.Stable.chainsMap (borelPhi2 (K := K))).f (-2) y' - (2 : ℚ) • y' -
        (Chains (Borel K)).d (by decide : (-3 : ℤ) + 1 = -2) (borelV c) := by
    have hcomm : (MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2)
          ((MixedTate.KTheory.Stable.chainsMap unipMul2).f (-2) (borelYUU c)) =
        (MixedTate.KTheory.Stable.chainsMap (borelPhi2 (K := K))).f (-2)
          ((MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) (borelYUU c)) := by
      have hc1 : MixedTate.KTheory.Stable.chainsMap (unipToBorel.comp unipMul2) =
          MixedTate.KTheory.Stable.chainsMap ((borelPhi2 (K := K)).comp unipToBorel) :=
        congrArg MixedTate.KTheory.Stable.chainsMap (MonoidHom.ext fun u => (borelPhi2_unip u).symm)
      rw [chainsMap_comp, chainsMap_comp] at hc1
      exact congrArg (fun f : Chains (Unip K) ⟶ Chains (Borel K) => f.f (-2) (borelYUU c)) hc1
    dsimp only [z_U0, y']
    simp only [map_sub, map_add, map_rat_smul, smul_add, hcomm, d_borelV c]
    abel
  have hzU_cyc : (Chains (Unip K)).Cycle z_U0 := by
    apply chainsMap_injective unipToBorel_injective (-1)
    rw [← Hom.comm, map_zero, hzU_eq]
    have h1 : (Chains (Borel K)).Cycle ((MixedTate.KTheory.Stable.chainsMap (borelPhi2 (K := K))).f (-2) y') :=
      hy'_cyc.map _
    have h2 : (Chains (Borel K)).Cycle ((2 : ℚ) • y') := by
      rw [Cx.cycle_iff (j := -1) (by decide), (Chains (Borel K)).d_smul, hy'_cyc.d_zero, smul_zero]
    exact ((h1.sub h2).sub (cycle_d (by decide : (-3 : ℤ) + 1 = -2) (borelV c))).d_zero _
  -- In GH (Unip K) (-2), unipMul2 acts as 4 • id (via wedgeAb_injective)!
  have hmul2_4 : GH.push unipMul2 ((Chains (Unip K)).cl z_U0) = (4 : ℚ) • (Chains (Unip K)).cl z_U0 := by
    apply wedgeAb_injective (Unip K)
    rw [wedgeAb_push, map_smul]
    have hmap4 : mapW2A (unipMul2 (K := K)) = (4 : ℚ) • LinearMap.id := by
      have hmap2 : mapUA (unipMul2 (K := K)) = (2 : ℚ) • LinearMap.id := by
        apply LinearMap.restrictScalars_injective ℤ
        apply TensorProduct.ext'; intro q a
        change mapUA unipMul2 (q ⊗ₜ[ℤ] a) = (2 : ℚ) • (q ⊗ₜ[ℤ] a)
        simp only [mapUA, LinearMap.baseChange_tmul]
        have ha : (MonoidHom.toAdditive (unipMul2 (K := K))).toIntLinearMap a = (2 : ℤ) • a := by
          change Additive.ofMul (Additive.toMul a * Additive.toMul a) = (2 : ℤ) • a
          rw [two_zsmul]; rfl
        rw [ha, TensorProduct.tmul_smul, two_zsmul, two_smul]
      unfold mapW2A
      rw [hmap2]
      apply TensorProduct.ext'; intro a b
      simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
      norm_num
    rw [hmap4]; rfl
  -- Push along unipToBorel to GH (Borel K) (-2): borelPhi2 = 4 • id and borelPhi2 = id!
  have hzU_zero : (Chains (Borel K)).cl ((MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) z_U0) = 0 := by
    have h1 : GH.push (borelPhi2 (K := K))
          ((Chains (Borel K)).cl ((MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) z_U0)) =
        (4 : ℚ) • (Chains (Borel K)).cl ((MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) z_U0) := by
      rw [← Hom.H_cl _ hzU_cyc]
      change GH.push borelPhi2 (GH.push unipToBorel ((Chains (Unip K)).cl z_U0)) =
        (4 : ℚ) • GH.push unipToBorel ((Chains (Unip K)).cl z_U0)
      have hcomp : (borelPhi2 (K := K)).comp unipToBorel = unipToBorel.comp unipMul2 :=
        MonoidHom.ext (borelPhi2_unip (K := K))
      rw [GH.push_push, hcomp, ← GH.push_push, hmul2_4, map_rat_smul]
    rw [hφ2_H] at h1
    have h3 : (3 : ℚ) • (Chains (Borel K)).cl ((MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) z_U0) = 0 := by
      have : (3 : ℚ) • (Chains (Borel K)).cl ((MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) z_U0) =
          (4 : ℚ) • (Chains (Borel K)).cl ((MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) z_U0) -
            (Chains (Borel K)).cl ((MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) z_U0) := by module
      rw [this, ← h1, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  -- Finally, cl (unipToBorel z_U0) = cl y' - 2 cl y' = -cl y' = cl c!
  have hcl_zU : (Chains (Borel K)).cl ((MixedTate.KTheory.Stable.chainsMap unipToBorel).f (-2) z_U0) =
      (Chains (Borel K)).cl c := by
    rw [hzU_eq]
    have h1 : (Chains (Borel K)).Cycle ((MixedTate.KTheory.Stable.chainsMap (borelPhi2 (K := K))).f (-2) y') :=
      hy'_cyc.map _
    have h2 : (Chains (Borel K)).Cycle ((2 : ℚ) • y') := by
      rw [Cx.cycle_iff (j := -1) (by decide), (Chains (Borel K)).d_smul, hy'_cyc.d_zero, smul_zero]
    rw [cl_sub (h1.sub h2) (cycle_d _ _), cl_d, sub_zero, cl_sub h1 h2, ← Hom.H_cl _ hy'_cyc,
      cl_smul (2 : ℚ) hy'_cyc]
    change GH.push borelPhi2 ((Chains (Borel K)).cl y') - (2 : ℚ) • (Chains (Borel K)).cl y' = _
    rw [hφ2_H, hcl_y']
    module
  rw [← hcl_zU, hzU_zero]

end BorelTorusH2

/-! ## Section 4: Normalized Double Complex, Join Identity, and Shapiro Lift -/

section DoubleComplex

variable {K : Type} [Field K]

/-- Basis types for the low-degree terms of the normalized bar-configuration double complex `B_q(GL₂) ⊗_{GL₂} C_p(ℙ¹)`. -/
abbrev D03 (K : Type) := (Fin 4 → P1 K) →₀ ℚ
abbrev D02 (K : Type) := (Fin 3 → P1 K) →₀ ℚ
abbrev D12 (K : Type) [Field K] := (GL2 K × (Fin 3 → P1 K)) →₀ ℚ
abbrev D11 (K : Type) [Field K] := (GL2 K × (Fin 2 → P1 K)) →₀ ℚ
abbrev D10 (K : Type) [Field K] := (GL2 K × P1 K) →₀ ℚ
abbrev D21 (K : Type) [Field K] := (GL2 K × GL2 K × (Fin 2 → P1 K)) →₀ ℚ
abbrev D20 (K : Type) [Field K] := (GL2 K × GL2 K × P1 K) →₀ ℚ
abbrev D30 (K : Type) [Field K] := (GL2 K × GL2 K × GL2 K × P1 K) →₀ ℚ

/-- Single basis elements in each bidegree. -/
noncomputable def t03 (p : Fin 4 → P1 K) : D03 K := Finsupp.single p 1
noncomputable def t02 (p : Fin 3 → P1 K) : D02 K := Finsupp.single p 1
noncomputable def t12 (g : GL2 K) (p : Fin 3 → P1 K) : D12 K := Finsupp.single (g, p) 1
noncomputable def t11 (g : GL2 K) (p : Fin 2 → P1 K) : D11 K := Finsupp.single (g, p) 1
noncomputable def t10 (g : GL2 K) (p : P1 K) : D10 K := Finsupp.single (g, p) 1
noncomputable def t21 (g₁ g₂ : GL2 K) (p : Fin 2 → P1 K) : D21 K := Finsupp.single (g₁, g₂, p) 1
noncomputable def t20 (g₁ g₂ : GL2 K) (p : P1 K) : D20 K := Finsupp.single (g₁, g₂, p) 1
noncomputable def t30 (g₁ g₂ g₃ : GL2 K) (p : P1 K) : D30 K := Finsupp.single (g₁, g₂, g₃, p) 1

/-- Vertical (bar) differentials `d^v`. -/
noncomputable def dv12 : D12 K →ₗ[ℚ] D02 K :=
  Finsupp.lsum ℚ fun ⟨g, p⟩ =>
    LinearMap.toSpanSingleton ℚ (D02 K) (t02 (fun i => g⁻¹ • p i) - t02 p)

noncomputable def dv21 : D21 K →ₗ[ℚ] D11 K :=
  Finsupp.lsum ℚ fun ⟨g₁, g₂, p⟩ =>
    LinearMap.toSpanSingleton ℚ (D11 K)
      (t11 g₂ (fun i => g₁⁻¹ • p i) - t11 (g₁ * g₂) p + t11 g₁ p)

noncomputable def dv20 : D20 K →ₗ[ℚ] D10 K :=
  Finsupp.lsum ℚ fun ⟨g₁, g₂, p⟩ =>
    LinearMap.toSpanSingleton ℚ (D10 K)
      (t10 g₂ (g₁⁻¹ • p) - t10 (g₁ * g₂) p + t10 g₁ p)

noncomputable def dv30 : D30 K →ₗ[ℚ] D20 K :=
  Finsupp.lsum ℚ fun ⟨g₁, g₂, g₃, p⟩ =>
    LinearMap.toSpanSingleton ℚ (D20 K)
      (t20 g₂ g₃ (g₁⁻¹ • p) - t20 (g₁ * g₂) g₃ p + t20 g₁ (g₂ * g₃) p - t20 g₁ g₂ p)

/-- Horizontal (`ℙ¹`) differentials `d^h`. -/
noncomputable def dh03 : D03 K →ₗ[ℚ] D02 K :=
  Finsupp.lsum ℚ fun p =>
    LinearMap.toSpanSingleton ℚ (D02 K)
      (t02 (p ∘ (0 : Fin 4).succAbove) - t02 (p ∘ (1 : Fin 4).succAbove) +
        t02 (p ∘ (2 : Fin 4).succAbove) - t02 (p ∘ (3 : Fin 4).succAbove))

noncomputable def dh12 : D12 K →ₗ[ℚ] D11 K :=
  Finsupp.lsum ℚ fun ⟨g, p⟩ =>
    LinearMap.toSpanSingleton ℚ (D11 K)
      (t11 g (p ∘ (0 : Fin 3).succAbove) - t11 g (p ∘ (1 : Fin 3).succAbove) +
        t11 g (p ∘ (2 : Fin 3).succAbove))

noncomputable def dh11 : D11 K →ₗ[ℚ] D10 K :=
  Finsupp.lsum ℚ fun ⟨g, p⟩ =>
    LinearMap.toSpanSingleton ℚ (D10 K) (t10 g (p 1) - t10 g (p 0))

noncomputable def dh21 : D21 K →ₗ[ℚ] D20 K :=
  Finsupp.lsum ℚ fun ⟨g₁, g₂, p⟩ =>
    LinearMap.toSpanSingleton ℚ (D20 K) (t20 g₁ g₂ (p 1) - t20 g₁ g₂ (p 0))

@[simp] lemma dv12_t12 (g : GL2 K) (p : Fin 3 → P1 K) :
    dv12 (t12 g p) = t02 (fun i => g⁻¹ • p i) - t02 p := by
  simp [dv12, t12]

@[simp] lemma dv21_t21 (g₁ g₂ : GL2 K) (p : Fin 2 → P1 K) :
    dv21 (t21 g₁ g₂ p) = t11 g₂ (fun i => g₁⁻¹ • p i) - t11 (g₁ * g₂) p + t11 g₁ p := by
  simp [dv21, t21]

@[simp] lemma dv20_t20 (g₁ g₂ : GL2 K) (p : P1 K) :
    dv20 (t20 g₁ g₂ p) = t10 g₂ (g₁⁻¹ • p) - t10 (g₁ * g₂) p + t10 g₁ p := by
  simp [dv20, t20]

@[simp] lemma dv30_t30 (g₁ g₂ g₃ : GL2 K) (p : P1 K) :
    dv30 (t30 g₁ g₂ g₃ p) =
      t20 g₂ g₃ (g₁⁻¹ • p) - t20 (g₁ * g₂) g₃ p + t20 g₁ (g₂ * g₃) p - t20 g₁ g₂ p := by
  simp [dv30, t30]

omit [Field K] in
@[simp] lemma dh03_t03 (p : Fin 4 → P1 K) :
    dh03 (t03 p) =
      t02 (p ∘ (0 : Fin 4).succAbove) - t02 (p ∘ (1 : Fin 4).succAbove) +
        t02 (p ∘ (2 : Fin 4).succAbove) - t02 (p ∘ (3 : Fin 4).succAbove) := by
  simp [dh03, t03]

@[simp] lemma dh12_t12 (g : GL2 K) (p : Fin 3 → P1 K) :
    dh12 (t12 g p) =
      t11 g (p ∘ (0 : Fin 3).succAbove) - t11 g (p ∘ (1 : Fin 3).succAbove) +
        t11 g (p ∘ (2 : Fin 3).succAbove) := by
  simp [dh12, t12]

@[simp] lemma dh11_t11 (g : GL2 K) (p : Fin 2 → P1 K) :
    dh11 (t11 g p) = t10 g (p 1) - t10 g (p 0) := by
  simp [dh11, t11]

@[simp] lemma dh21_t21 (g₁ g₂ : GL2 K) (p : Fin 2 → P1 K) :
    dh21 (t21 g₁ g₂ p) = t20 g₁ g₂ (p 1) - t20 g₁ g₂ (p 0) := by
  simp [dh21, t21]

lemma dh11_dh12 (x : D12 K) : dh11 (dh12 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v q =>
    rcases v with ⟨g, p⟩
    have h1 : Finsupp.single (g, p) q = q • t12 g p := by simp [t12]
    rw [h1, map_smul, map_smul, dh12_t12]
    simp only [map_add, map_sub, dh11_t11, Function.comp_apply]
    change q • ((t10 g (p 2) - t10 g (p 1)) - (t10 g (p 2) - t10 g (p 0)) + (t10 g (p 1) - t10 g (p 0))) = 0
    have : (t10 g (p 2) - t10 g (p 1)) - (t10 g (p 2) - t10 g (p 0)) + (t10 g (p 1) - t10 g (p 0)) = 0 := by abel
    rw [this, smul_zero]

lemma dv20_dh21 (x : D21 K) : dv20 (dh21 x) = dh11 (dv21 x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v q =>
    rcases v with ⟨g₁, g₂, p⟩
    have h1 : Finsupp.single (g₁, g₂, p) q = q • t21 g₁ g₂ p := by simp [t21]
    rw [h1, map_smul, map_smul, map_smul, map_smul, dh21_t21, dv21_t21]
    simp only [map_sub, map_add, dv20_t20, dh11_t11]
    congr 1; abel

/-- Augmentation `D30 → (Chains (GL2 K)).E (-3)` and `D20 → (Chains (GL2 K)).E (-2)`. -/
noncomputable def eps3 : D30 K →ₗ[ℚ] (Chains (GL2 K)).E (-3) :=
  Finsupp.lsum ℚ fun ⟨g₁, g₂, g₃, _⟩ =>
    LinearMap.toSpanSingleton ℚ ((Chains (GL2 K)).E (-3))
      (barTuple3 ![1, g₁⁻¹, (g₁ * g₂)⁻¹, (g₁ * g₂ * g₃)⁻¹] 1)

noncomputable def eps2 : D20 K →ₗ[ℚ] (Chains (GL2 K)).E (-2) :=
  Finsupp.lsum ℚ fun ⟨g₁, g₂, _⟩ =>
    LinearMap.toSpanSingleton ℚ ((Chains (GL2 K)).E (-2))
      (barTuple2 ![1, g₁⁻¹, (g₁ * g₂)⁻¹] 1)

@[simp] lemma eps3_t30 (g₁ g₂ g₃ : GL2 K) (p : P1 K) :
    eps3 (t30 g₁ g₂ g₃ p) = barTuple3 ![1, g₁⁻¹, (g₁ * g₂)⁻¹, (g₁ * g₂ * g₃)⁻¹] 1 := by
  simp [eps3, t30]

@[simp] lemma eps2_t20 (g₁ g₂ : GL2 K) (p : P1 K) :
    eps2 (t20 g₁ g₂ p) = barTuple2 ![1, g₁⁻¹, (g₁ * g₂)⁻¹] 1 := by
  simp [eps2, t20]

lemma d_eps3 (x : D30 K) :
    (Chains (GL2 K)).d (by decide : (-3 : ℤ) + 1 = -2) (eps3 x) = eps2 (dv30 x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v q =>
    rcases v with ⟨g₁, g₂, g₃, p⟩
    have h1 : Finsupp.single (g₁, g₂, g₃, p) q = q • t30 g₁ g₂ g₃ p := by simp [t30]
    rw [h1, map_smul, (Chains (GL2 K)).d_smul, map_smul, map_smul, eps3_t30, dv30_t30]
    congr 1
    rw [d_barTuple3]
    simp only [map_sub, map_add, eps2_t20]
    have e0 : (![1, g₁⁻¹, (g₁ * g₂)⁻¹, (g₁ * g₂ * g₃)⁻¹] ∘ (0 : Fin 4).succAbove) =
        fun i => (![1, g₂⁻¹, (g₂ * g₃)⁻¹] i) * g₁⁻¹ := by
      funext i; fin_cases i
      · simp
      · simp [mul_inv_rev]
      · simp [mul_inv_rev, mul_assoc]
    have e1 : (![1, g₁⁻¹, (g₁ * g₂)⁻¹, (g₁ * g₂ * g₃)⁻¹] ∘ (1 : Fin 4).succAbove) =
        ![1, (g₁ * g₂)⁻¹, ((g₁ * g₂) * g₃)⁻¹] := by
      funext i; fin_cases i <;> rfl
    have e2 : (![1, g₁⁻¹, (g₁ * g₂)⁻¹, (g₁ * g₂ * g₃)⁻¹] ∘ (2 : Fin 4).succAbove) =
        ![1, g₁⁻¹, (g₁ * (g₂ * g₃))⁻¹] := by
      funext i; fin_cases i
      · rfl
      · rfl
      · change (g₁ * g₂ * g₃)⁻¹ = (g₁ * (g₂ * g₃))⁻¹; rw [mul_assoc]
    have e3 : (![1, g₁⁻¹, (g₁ * g₂)⁻¹, (g₁ * g₂ * g₃)⁻¹] ∘ (3 : Fin 4).succAbove) =
        ![1, g₁⁻¹, (g₁ * g₂)⁻¹] := by
      funext i; fin_cases i <;> rfl
    rw [e0, e1, e2, e3]
    have hm := congrArg (fun f => f (1 : ℚ))
      (Tuple.single_mul (n := 2) (G := GL2 K) rfl ![1, g₂⁻¹, (g₂ * g₃)⁻¹] g₁⁻¹)
    change barTuple2 (fun i => ![1, g₂⁻¹, (g₂ * g₃)⁻¹] i * g₁⁻¹) 1 - _ + _ - _ = _
    rw [barTuple2, hm]; rfl

lemma eps2_dh21 (x : D21 K) : eps2 (dh21 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v q =>
    rcases v with ⟨g₁, g₂, p⟩
    have h1 : Finsupp.single (g₁, g₂, p) q = q • t21 g₁ g₂ p := by simp [t21]
    rw [h1, map_smul, map_smul, dh21_t21, map_sub, eps2_t20, eps2_t20, sub_self, smul_zero]

/-- Linearized cross-ratio evaluation on `D03`, plus the three intermediate Join maps `J02, J11, J20`. -/
noncomputable def ev03 : D03 K →ₗ[ℚ] PreBlochQ K :=
  Finsupp.lsum ℚ fun p => LinearMap.toSpanSingleton ℚ (PreBlochQ K) (p1Cr p)

noncomputable def join02 : D02 K →ₗ[ℚ] PreBlochQ K :=
  Finsupp.lsum ℚ fun p => LinearMap.toSpanSingleton ℚ (PreBlochQ K) (p1Cr ![none, p 0, p 1, p 2])

noncomputable def join11 : D11 K →ₗ[ℚ] PreBlochQ K :=
  Finsupp.lsum ℚ fun ⟨g, p⟩ =>
    LinearMap.toSpanSingleton ℚ (PreBlochQ K) (p1Cr ![none, g • none, p 0, p 1])

noncomputable def join20 : D20 K →ₗ[ℚ] PreBlochQ K :=
  Finsupp.lsum ℚ fun ⟨g₁, g₂, p⟩ =>
    LinearMap.toSpanSingleton ℚ (PreBlochQ K) (p1Cr ![none, g₁ • none, (g₁ * g₂) • none, p])

@[simp] lemma ev03_t03 (p : Fin 4 → P1 K) : ev03 (t03 p) = p1Cr p := by simp [ev03, t03]
@[simp] lemma join02_t02 (p : Fin 3 → P1 K) : join02 (t02 p) = p1Cr ![none, p 0, p 1, p 2] := by
  simp [join02, t02]
@[simp] lemma join11_t11 (g : GL2 K) (p : Fin 2 → P1 K) :
    join11 (t11 g p) = p1Cr ![none, g • none, p 0, p 1] := by simp [join11, t11]
@[simp] lemma join20_t20 (g₁ g₂ : GL2 K) (p : P1 K) :
    join20 (t20 g₁ g₂ p) = p1Cr ![none, g₁ • none, (g₁ * g₂) • none, p] := by simp [join20, t20]

lemma join02_dh03 [CharZero K] (x : D03 K) : join02 (dh03 x) = ev03 x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p q =>
    have h1 : Finsupp.single p q = q • t03 p := by simp [t03]
    rw [h1, map_smul, map_smul, map_smul, dh03_t03, ev03_t03]
    congr 1
    simp only [map_sub, map_add, join02_t02]
    have hc := p1Cr_cocycle (K := K) ![none, p 0, p 1, p 2, p 3]
    have f0 : (![none, p 0, p 1, p 2, p 3] ∘ (0 : Fin 5).succAbove) = p := by
      funext i; fin_cases i <;> rfl
    have f1 : (![none, p 0, p 1, p 2, p 3] ∘ (1 : Fin 5).succAbove) =
        ![none, (p ∘ (0 : Fin 4).succAbove) 0, (p ∘ (0 : Fin 4).succAbove) 1, (p ∘ (0 : Fin 4).succAbove) 2] := by
      funext i; fin_cases i <;> rfl
    have f2 : (![none, p 0, p 1, p 2, p 3] ∘ (2 : Fin 5).succAbove) =
        ![none, (p ∘ (1 : Fin 4).succAbove) 0, (p ∘ (1 : Fin 4).succAbove) 1, (p ∘ (1 : Fin 4).succAbove) 2] := by
      funext i; fin_cases i <;> rfl
    have f3 : (![none, p 0, p 1, p 2, p 3] ∘ (3 : Fin 5).succAbove) =
        ![none, (p ∘ (2 : Fin 4).succAbove) 0, (p ∘ (2 : Fin 4).succAbove) 1, (p ∘ (2 : Fin 4).succAbove) 2] := by
      funext i; fin_cases i <;> rfl
    have f4 : (![none, p 0, p 1, p 2, p 3] ∘ (4 : Fin 5).succAbove) =
        ![none, (p ∘ (3 : Fin 4).succAbove) 0, (p ∘ (3 : Fin 4).succAbove) 1, (p ∘ (3 : Fin 4).succAbove) 2] := by
      funext i; fin_cases i <;> rfl
    rw [f0, f1, f2, f3, f4] at hc
    rw [← sub_eq_zero]
    rw [← neg_eq_zero]
    convert hc using 1; abel

lemma join11_dh12 [CharZero K] (x : D12 K) : join11 (dh12 x) = -join02 (dv12 x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]; abel
  | single v q =>
    rcases v with ⟨g, p⟩
    have h1 : Finsupp.single (g, p) q = q • t12 g p := by simp [t12]
    rw [h1, map_smul, map_smul, map_smul, map_smul, ← smul_neg, dh12_t12, dv12_t12]
    congr 1
    simp only [map_sub, map_add, join11_t11, join02_t02]
    have hc := p1Cr_cocycle (K := K) ![none, g • none, p 0, p 1, p 2]
    have f0 : p1Cr (![none, g • none, p 0, p 1, p 2] ∘ (0 : Fin 5).succAbove) =
        p1Cr ![none, g⁻¹ • p 0, g⁻¹ • p 1, g⁻¹ • p 2] := by
      rw [← p1Cr_smul g⁻¹]
      congr 1; funext i; fin_cases i <;> simp [inv_smul_smul]
    have f1 : (![none, g • none, p 0, p 1, p 2] ∘ (1 : Fin 5).succAbove) = ![none, p 0, p 1, p 2] := by
      funext i; fin_cases i <;> rfl
    have f2 : (![none, g • none, p 0, p 1, p 2] ∘ (2 : Fin 5).succAbove) =
        ![none, g • none, (p ∘ (0 : Fin 3).succAbove) 0, (p ∘ (0 : Fin 3).succAbove) 1] := by
      funext i; fin_cases i <;> rfl
    have f3 : (![none, g • none, p 0, p 1, p 2] ∘ (3 : Fin 5).succAbove) =
        ![none, g • none, (p ∘ (1 : Fin 3).succAbove) 0, (p ∘ (1 : Fin 3).succAbove) 1] := by
      funext i; fin_cases i <;> rfl
    have f4 : (![none, g • none, p 0, p 1, p 2] ∘ (4 : Fin 5).succAbove) =
        ![none, g • none, (p ∘ (2 : Fin 3).succAbove) 0, (p ∘ (2 : Fin 3).succAbove) 1] := by
      funext i; fin_cases i <;> rfl
    rw [f0, f1, f2, f3, f4] at hc
    rw [← sub_eq_zero]
    convert hc using 1; abel

lemma join20_dh21 [CharZero K] (x : D21 K) : join20 (dh21 x) = join11 (dv21 x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v q =>
    rcases v with ⟨g₁, g₂, p⟩
    have h1 : Finsupp.single (g₁, g₂, p) q = q • t21 g₁ g₂ p := by simp [t21]
    rw [h1, map_smul, map_smul, map_smul, map_smul, dh21_t21, dv21_t21]
    congr 1
    simp only [map_sub, map_add, join20_t20, join11_t11]
    have hc := p1Cr_cocycle (K := K) ![none, g₁ • none, (g₁ * g₂) • none, p 0, p 1]
    have f0 : p1Cr (![none, g₁ • none, (g₁ * g₂) • none, p 0, p 1] ∘ (0 : Fin 5).succAbove) =
        p1Cr ![none, g₂ • none, g₁⁻¹ • p 0, g₁⁻¹ • p 1] := by
      rw [← p1Cr_smul g₁⁻¹]
      congr 1; funext i; fin_cases i <;> simp [mul_smul, inv_smul_smul]
    have f1 : (![none, g₁ • none, (g₁ * g₂) • none, p 0, p 1] ∘ (1 : Fin 5).succAbove) =
        ![none, (g₁ * g₂) • none, p 0, p 1] := by funext i; fin_cases i <;> rfl
    have f2 : (![none, g₁ • none, (g₁ * g₂) • none, p 0, p 1] ∘ (2 : Fin 5).succAbove) =
        ![none, g₁ • none, p 0, p 1] := by funext i; fin_cases i <;> rfl
    have f3 : (![none, g₁ • none, (g₁ * g₂) • none, p 0, p 1] ∘ (3 : Fin 5).succAbove) =
        ![none, g₁ • none, (g₁ * g₂) • none, p 1] := by funext i; fin_cases i <;> rfl
    have f4 : (![none, g₁ • none, (g₁ * g₂) • none, p 0, p 1] ∘ (4 : Fin 5).succAbove) =
        ![none, g₁ • none, (g₁ * g₂) • none, p 0] := by funext i; fin_cases i <;> rfl
    rw [f0, f1, f2, f3, f4] at hc
    rw [← sub_eq_zero, ← neg_eq_zero]
    convert hc using 1; abel

lemma evalChain3_eps3 [CharZero K] (x : D30 K) :
    evalChain3 (gl2CrFun (K := K)) (eps3 x) = -join20 (dv30 x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]; abel
  | single v q =>
    rcases v with ⟨g₁, g₂, g₃, p⟩
    have h1 : Finsupp.single (g₁, g₂, g₃, p) q = q • t30 g₁ g₂ g₃ p := by simp [t30]
    rw [h1, map_smul, map_rat_smul, map_smul, map_smul, ← smul_neg, eps3_t30, dv30_t30]
    congr 1
    rw [evalChain3_barTuple3 _ gl2CrFun_mul, one_smul]
    simp only [map_sub, map_add, join20_t20]
    have hgl : gl2CrFun ![1, g₁⁻¹, (g₁ * g₂)⁻¹, (g₁ * g₂ * g₃)⁻¹] =
        p1Cr ![none, g₁ • none, (g₁ * g₂) • none, (g₁ * g₂ * g₃) • none] := by
      unfold gl2CrFun; congr 1; funext i; fin_cases i <;> simp
    rw [hgl]
    have hc := p1Cr_cocycle (K := K) ![none, g₁ • none, (g₁ * g₂) • none, (g₁ * g₂ * g₃) • none, p]
    have f0 : p1Cr (![none, g₁ • none, (g₁ * g₂) • none, (g₁ * g₂ * g₃) • none, p] ∘ (0 : Fin 5).succAbove) =
        p1Cr ![none, g₂ • none, (g₂ * g₃) • none, g₁⁻¹ • p] := by
      rw [← p1Cr_smul g₁⁻¹]
      congr 1; funext i; fin_cases i <;> simp [mul_smul, inv_smul_smul, mul_assoc]
    have f1 : (![none, g₁ • none, (g₁ * g₂) • none, (g₁ * g₂ * g₃) • none, p] ∘ (1 : Fin 5).succAbove) =
        ![none, (g₁ * g₂) • none, ((g₁ * g₂) * g₃) • none, p] := by funext i; fin_cases i <;> rfl
    have f2 : (![none, g₁ • none, (g₁ * g₂) • none, (g₁ * g₂ * g₃) • none, p] ∘ (2 : Fin 5).succAbove) =
        ![none, g₁ • none, (g₁ * (g₂ * g₃)) • none, p] := by
      funext i; fin_cases i
      · rfl
      · rfl
      · change (g₁ * g₂ * g₃) • none = (g₁ * (g₂ * g₃)) • none; rw [mul_assoc]
      · rfl
    have f3 : (![none, g₁ • none, (g₁ * g₂) • none, (g₁ * g₂ * g₃) • none, p] ∘ (3 : Fin 5).succAbove) =
        ![none, g₁ • none, (g₁ * g₂) • none, p] := by funext i; fin_cases i <;> rfl
    have f4 : (![none, g₁ • none, (g₁ * g₂) • none, (g₁ * g₂ * g₃) • none, p] ∘ (4 : Fin 5).succAbove) =
        ![none, g₁ • none, (g₁ * g₂) • none, (g₁ * g₂ * g₃) • none] := by funext i; fin_cases i <;> rfl
    rw [f0, f1, f2, f3, f4] at hc
    rw [← sub_eq_zero]
    convert hc using 1; abel

/-- **4-Step Join Evaluation Theorem**:
Given a 3-cycle `(x0, x1, x2, x3)` in the normalized double complex (`dh03 x0 = dv12 x1`,
`dh12 x1 = -dv21 x2`, `dh21 x2 = dv30 x3`), `eps3 x3` is a 3-cycle in `Chains (GL2 K)` whose
image under `gl2CrPre K` equals `-ev03 x0`! -/
theorem doubleComplex_eval [CharZero K]
    (x0 : D03 K) (x1 : D12 K) (x2 : D21 K) (x3 : D30 K)
    (h01 : dh03 x0 = dv12 x1) (h12 : dh12 x1 = -dv21 x2) (h23 : dh21 x2 = dv30 x3) :
    ∃ (hz : (Chains (GL2 K)).Cycle (eps3 x3)),
      gl2CrPre K (mkCycle3 (eps3 x3) hz) = -ev03 x0 := by
  have hz : (Chains (GL2 K)).Cycle (eps3 x3) := by
    rw [Cx.cycle_iff (j := -2) (by decide), d_eps3, ← h23, eps2_dh21]
  refine ⟨hz, ?_⟩
  have hgl : gl2CrPre K (mkCycle3 (eps3 x3) hz) = evalChain3 (gl2CrFun (K := K)) (eps3 x3) :=
    evalCocycle3_mkCycle3 (gl2CrFun (K := K)) gl2CrFun_mul gl2CrFun_cocycle (eps3 x3) hz
  rw [hgl, evalChain3_eps3, ← h23, join20_dh21]
  have h12' : dv21 x2 = -dh12 x1 := by rw [h12, neg_neg]
  rw [h12', map_neg, neg_neg, join11_dh12, ← h01, join02_dh03]

/-! ### Explicit Shapiro Retraction and 3-Term Prism Homotopy -/

/-- Explicit section `σ : ℙ¹(K) → GL₂(K)` with `σ(p) • ∞ = p`. -/
def shapiroSec (p : P1 K) : GL2 K :=
  match p with
  | none => 1
  | some x =>
    let M : Matrix (Fin 2) (Fin 2) K := !![x, 1; 1, 0]
    have hM : M.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [M]
    mkGL2 M hM

lemma shapiroSec_smul_none (p : P1 K) : shapiroSec p • (none : P1 K) = p := by
  cases p with
  | none => exact one_smul _ _
  | some x =>
    change p1Proj (gl2Mat (shapiroSec (some x)) *ᵥ p1Vec (none : P1 K)) = some x
    have hv : gl2Mat (shapiroSec (some x)) *ᵥ p1Vec (none : P1 K) = ![x, 1] := by
      ext i; fin_cases i <;>
        simp [shapiroSec, gl2Mat_mkGL2, p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv]
    simp [p1Proj]

lemma mem_borelSub_iff (g : GL2 K) : g ∈ BorelSub K ↔ g • (none : P1 K) = none := by
  classical
  change gl2Mat g 1 0 = 0 ↔ p1Proj (gl2Mat g *ᵥ p1Vec (none : P1 K)) = none
  have hv : gl2Mat g *ᵥ p1Vec (none : P1 K) = ![gl2Mat g 0 0, gl2Mat g 1 0] := by
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv]
  unfold p1Proj
  change gl2Mat g 1 0 = 0 ↔ (if gl2Mat g 1 0 = 0 then none else some (gl2Mat g 0 0 / gl2Mat g 1 0)) = none
  split_ifs with h0
  · exact ⟨fun _ => rfl, fun _ => h0⟩
  · exact ⟨fun h => absurd h h0, fun h => by cases h⟩

/-- Shapiro cocycle `b(g, p) = σ(g • p)⁻¹ * g * σ(p) ∈ Borel K`. -/
def shapiroCocycle (g : GL2 K) (p : P1 K) : Borel K :=
  ⟨(shapiroSec (g • p))⁻¹ * g * shapiroSec p, by
    rw [mem_borelSub_iff]
    rw [mul_smul, mul_smul, shapiroSec_smul_none, inv_smul_eq_iff, shapiroSec_smul_none]⟩

lemma shapiroCocycle_mul (g₁ g₂ : GL2 K) (p : P1 K) :
    shapiroCocycle (g₁ * g₂) p = shapiroCocycle g₁ (g₂ • p) * shapiroCocycle g₂ p := by
  apply Subtype.ext
  change (shapiroSec ((g₁ * g₂) • p))⁻¹ * (g₁ * g₂) * shapiroSec p =
    ((shapiroSec (g₁ • (g₂ • p)))⁻¹ * g₁ * shapiroSec (g₂ • p)) *
      ((shapiroSec (g₂ • p))⁻¹ * g₂ * shapiroSec p)
  rw [mul_smul]
  group

lemma shapiroCocycle_coe (g : GL2 K) (p : P1 K) :
    (shapiroCocycle g p : GL2 K) = (shapiroSec (g • p))⁻¹ * g * shapiroSec p := rfl

/-- Shapiro retraction `D20 → (Chains (Borel K)).E (-2)` and `D10 → (Chains (Borel K)).E (-1)`. -/
noncomputable def shapiroR : D20 K →ₗ[ℚ] (Chains (Borel K)).E (-2) :=
  Finsupp.lsum ℚ fun ⟨g₁, g₂, p⟩ =>
    let b₁ := shapiroCocycle g₁ (g₁⁻¹ • p)
    let b₂ := shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p)
    LinearMap.toSpanSingleton ℚ ((Chains (Borel K)).E (-2))
      (barTuple2 ![1, b₁⁻¹, (b₁ * b₂)⁻¹] 1)

noncomputable def shapiroR1 : D10 K →ₗ[ℚ] (Chains (Borel K)).E (-1) :=
  Finsupp.lsum ℚ fun ⟨g, p⟩ =>
    let b := shapiroCocycle g (g⁻¹ • p)
    LinearMap.toSpanSingleton ℚ ((Chains (Borel K)).E (-1)) (bar1 b⁻¹ 1)

@[simp] lemma shapiroR_t20 (g₁ g₂ : GL2 K) (p : P1 K) :
    shapiroR (t20 g₁ g₂ p) =
      barTuple2 ![1, (shapiroCocycle g₁ (g₁⁻¹ • p))⁻¹,
        (shapiroCocycle g₁ (g₁⁻¹ • p) * shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p))⁻¹] 1 := by
  simp [shapiroR, t20]

@[simp] lemma shapiroR1_t10 (g : GL2 K) (p : P1 K) :
    shapiroR1 (t10 g p) = bar1 (shapiroCocycle g (g⁻¹ • p))⁻¹ 1 := by
  simp [shapiroR1, t10]

lemma d_shapiroR (u : D20 K) :
    (Chains (Borel K)).d (by decide : (-2 : ℤ) + 1 = -1) (shapiroR u) = shapiroR1 (dv20 u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v q =>
    rcases v with ⟨g₁, g₂, p⟩
    have h1 : Finsupp.single (g₁, g₂, p) q = q • t20 g₁ g₂ p := by simp [t20]
    rw [h1, map_smul, (Chains (Borel K)).d_smul, map_smul, map_smul, shapiroR_t20, dv20_t20]
    congr 1
    set b₁ := shapiroCocycle g₁ (g₁⁻¹ • p)
    set b₂ := shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p)
    have hbar : barTuple2 ![1, b₁⁻¹, (b₁ * b₂)⁻¹] 1 = bar2 b₁⁻¹ b₂⁻¹ 1 := by
      rw [bar2, mul_inv_rev]
    rw [hbar, d_bar2]
    simp only [map_sub, map_add, shapiroR1_t10]
    have h12 : shapiroCocycle (g₁ * g₂) ((g₁ * g₂)⁻¹ • p) = b₁ * b₂ := by
      rw [shapiroCocycle_mul]
      congr 2
      rw [mul_inv_rev, mul_smul, smul_inv_smul]
    have h2 : shapiroCocycle g₂ (g₂⁻¹ • (g₁⁻¹ • p)) = b₂ := by
      congr 1; rw [mul_inv_rev, mul_smul]
    rw [h12, h2, mul_inv_rev]

/-- Inclusion of Borel chains into `D20` and `D30` at basepoint `none`. -/
noncomputable def shapiroI2 : (Chains (Borel K)).E (-2) →+ D20 K :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 2, _ =>
      let b₁ := (v 1 * (v 0)⁻¹)⁻¹
      let b₂ := (v 2 * (v 1)⁻¹)⁻¹
      LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ (D20 K) (t20 b₁.1 b₂.1 none))

noncomputable def shapiroI3 : (Chains (Borel K)).E (-3) →+ D30 K :=
  Tuple.desc fun {n} hn v =>
    match n, hn with
    | 3, _ =>
      let b₁ := (v 1 * (v 0)⁻¹)⁻¹
      let b₂ := (v 2 * (v 1)⁻¹)⁻¹
      let b₃ := (v 3 * (v 2)⁻¹)⁻¹
      LinearMap.toAddMonoidHom (LinearMap.toSpanSingleton ℚ (D30 K) (t30 b₁.1 b₂.1 b₃.1 none))

private lemma shapiroI2_barTuple2 (b₁ b₂ : Borel K) :
    shapiroI2 (barTuple2 ![1, b₁⁻¹, (b₁ * b₂)⁻¹] 1) = t20 b₁.1 b₂.1 none := by
  unfold shapiroI2
  rw [barTuple2, Tuple.desc_single _ rfl ![1, b₁⁻¹, (b₁ * b₂)⁻¹] (1 : ℚ) fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, mul_one, mul_inv_rev, inv_inv,
    inv_mul_cancel_left, LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, one_smul]

private lemma shapiroI3_barTuple3 (b₁ b₂ b₃ : Borel K) :
    shapiroI3 (barTuple3 ![1, b₁⁻¹, (b₁ * b₂)⁻¹, (b₁ * b₂ * b₃)⁻¹] 1) = t30 b₁.1 b₂.1 b₃.1 none := by
  unfold shapiroI3
  rw [barTuple3, Tuple.desc_single _ rfl ![1, b₁⁻¹, (b₁ * b₂)⁻¹, (b₁ * b₂ * b₃)⁻¹] (1 : ℚ) fun g => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, mul_one, inv_inv,
    LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, one_smul]
  have e2 : ((b₁ * b₂)⁻¹ * b₁)⁻¹ = b₂ := by group
  have e3 : ((![1, b₁⁻¹, (b₁ * b₂)⁻¹, (b₁ * b₂ * b₃)⁻¹] 3) * (b₁ * b₂))⁻¹ = b₃ := by
    change ((b₁ * b₂ * b₃)⁻¹ * (b₁ * b₂))⁻¹ = b₃; group
  rw [e2, e3]

lemma dv30_shapiroI3 (w : (Chains (Borel K)).E (-3)) :
    dv30 (shapiroI3 w) = shapiroI2 ((Chains (Borel K)).d (by decide : (-3 : ℤ) + 1 = -2) w) := by
  induction w using Tuple.induction with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single n hn v q =>
    obtain rfl : n = 3 := by omega
    set b₁ := (v 1 * (v 0)⁻¹)⁻¹
    set b₂ := (v 2 * (v 1)⁻¹)⁻¹
    set b₃ := (v 3 * (v 2)⁻¹)⁻¹
    have hv_eq : Tuple.single rfl v q = q • barTuple3 ![1, b₁⁻¹, (b₁ * b₂)⁻¹, (b₁ * b₂ * b₃)⁻¹] 1 := by
      have hm := congrArg (fun f => f q) (Tuple.single_mul (n := 3) (G := Borel K) rfl v (v 0)⁻¹)
      rw [← hm]
      have heq : (fun i => v i * (v 0)⁻¹) = ![1, b₁⁻¹, (b₁ * b₂)⁻¹, (b₁ * b₂ * b₃)⁻¹] := by
        funext i; fin_cases i
        · exact mul_inv_cancel (v 0)
        · simp [b₁]
        · change v 2 * (v 0)⁻¹ = (b₁ * b₂)⁻¹
          simp only [b₁, b₂, mul_inv_rev, inv_inv]; group
        · change v 3 * (v 0)⁻¹ = (b₁ * b₂ * b₃)⁻¹
          simp only [b₁, b₂, b₃, mul_inv_rev, inv_inv]; group
      rw [heq]
      change SC.single _ rfl _ q = q • SC.single _ rfl _ 1
      rw [← SC.single_smul]; simp
    rw [hv_eq, map_rat_smul, map_rat_smul, (Chains (Borel K)).d_smul, map_rat_smul]
    congr 1
    rw [shapiroI3_barTuple3, dv30_t30, d_barTuple3]
    have e0 : (![1, b₁⁻¹, (b₁ * b₂)⁻¹, (b₁ * b₂ * b₃)⁻¹] ∘ (0 : Fin 4).succAbove) =
        fun i => (![1, b₂⁻¹, (b₂ * b₃)⁻¹] i) * b₁⁻¹ := by
      funext i; fin_cases i
      · simp
      · simp [mul_inv_rev]
      · simp [mul_inv_rev, mul_assoc]
    have e1 : (![1, b₁⁻¹, (b₁ * b₂)⁻¹, (b₁ * b₂ * b₃)⁻¹] ∘ (1 : Fin 4).succAbove) =
        ![1, (b₁ * b₂)⁻¹, ((b₁ * b₂) * b₃)⁻¹] := by funext i; fin_cases i <;> rfl
    have e2 : (![1, b₁⁻¹, (b₁ * b₂)⁻¹, (b₁ * b₂ * b₃)⁻¹] ∘ (2 : Fin 4).succAbove) =
        ![1, b₁⁻¹, (b₁ * (b₂ * b₃))⁻¹] := by
      funext i; fin_cases i
      · rfl
      · rfl
      · change (b₁ * b₂ * b₃)⁻¹ = (b₁ * (b₂ * b₃))⁻¹; rw [mul_assoc]
    have e3 : (![1, b₁⁻¹, (b₁ * b₂)⁻¹, (b₁ * b₂ * b₃)⁻¹] ∘ (3 : Fin 4).succAbove) =
        ![1, b₁⁻¹, (b₁ * b₂)⁻¹] := by funext i; fin_cases i <;> rfl
    rw [e0, e1, e2, e3]
    have hm := congrArg (fun f => f (1 : ℚ))
      (Tuple.single_mul (n := 2) (G := Borel K) rfl ![1, b₂⁻¹, (b₂ * b₃)⁻¹] b₁⁻¹)
    change _ = shapiroI2 (barTuple2 (fun i => ![1, b₂⁻¹, (b₂ * b₃)⁻¹] i * b₁⁻¹) 1 - _ + _ - _)
    rw [barTuple2, hm]
    simp only [map_sub, map_add]
    change _ = shapiroI2 (barTuple2 ![1, b₂⁻¹, (b₂ * b₃)⁻¹] 1) -
      shapiroI2 (barTuple2 ![1, (b₁ * b₂)⁻¹, ((b₁ * b₂) * b₃)⁻¹] 1) +
      shapiroI2 (barTuple2 ![1, b₁⁻¹, (b₁ * (b₂ * b₃))⁻¹] 1) -
      shapiroI2 (barTuple2 ![1, b₁⁻¹, (b₁ * b₂)⁻¹] 1)
    rw [shapiroI2_barTuple2, shapiroI2_barTuple2, shapiroI2_barTuple2, shapiroI2_barTuple2]
    have hnone : b₁.1⁻¹ • (none : P1 K) = none := (mem_borelSub_iff b₁.1⁻¹).mp (inv_mem b₁.2)
    rw [hnone]; rfl

/-- 3-term prism homotopy `D20 → D30` and 2-term homotopy `D10 → D20`. -/
noncomputable def shapiroH : D20 K →ₗ[ℚ] D30 K :=
  Finsupp.lsum ℚ fun ⟨g₁, g₂, p⟩ =>
    let s₀ := shapiroSec p
    let s₁ := shapiroSec (g₁⁻¹ • p)
    let s₂ := shapiroSec ((g₁ * g₂)⁻¹ • p)
    let b₁ := (shapiroCocycle g₁ (g₁⁻¹ • p) : GL2 K)
    let b₂ := (shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p) : GL2 K)
    LinearMap.toSpanSingleton ℚ (D30 K)
      (t30 s₀ b₁ b₂ p - t30 g₁ s₁ b₂ p + t30 g₁ g₂ s₂ p)

noncomputable def shapiroH1 : D10 K →ₗ[ℚ] D20 K :=
  Finsupp.lsum ℚ fun ⟨g, p⟩ =>
    let s₀ := shapiroSec p
    let s₁ := shapiroSec (g⁻¹ • p)
    let b := (shapiroCocycle g (g⁻¹ • p) : GL2 K)
    LinearMap.toSpanSingleton ℚ (D20 K) (t20 s₀ b p - t20 g s₁ p)

@[simp] lemma shapiroH_t20 (g₁ g₂ : GL2 K) (p : P1 K) :
    shapiroH (t20 g₁ g₂ p) =
      t30 (shapiroSec p) (shapiroCocycle g₁ (g₁⁻¹ • p) : GL2 K)
          (shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p) : GL2 K) p -
        t30 g₁ (shapiroSec (g₁⁻¹ • p)) (shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p) : GL2 K) p +
        t30 g₁ g₂ (shapiroSec ((g₁ * g₂)⁻¹ • p)) p := by
  simp [shapiroH, t20]

@[simp] lemma shapiroH1_t10 (g : GL2 K) (p : P1 K) :
    shapiroH1 (t10 g p) =
      t20 (shapiroSec p) (shapiroCocycle g (g⁻¹ • p) : GL2 K) p -
        t20 g (shapiroSec (g⁻¹ • p)) p := by
  simp [shapiroH1, t10]

lemma dv30_shapiroH (u : D20 K) :
    dv30 (shapiroH u) = shapiroI2 (shapiroR u) - u - shapiroH1 (dv20 u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]; abel
  | single v q =>
    rcases v with ⟨g₁, g₂, p⟩
    have h1 : Finsupp.single (g₁, g₂, p) q = q • t20 g₁ g₂ p := by simp [t20]
    rw [h1, map_smul, map_smul, map_smul, map_rat_smul, map_smul, map_smul,
      ← smul_sub, ← smul_sub, shapiroH_t20, shapiroR_t20, dv20_t20]
    congr 1
    rw [shapiroI2_barTuple2]
    simp only [map_add, map_sub, dv30_t30, shapiroH1_t10]
    have hs0p : (shapiroSec p)⁻¹ • p = none := by
      rw [inv_smul_eq_iff, shapiroSec_smul_none]
    have hsb1 : shapiroSec p * (shapiroCocycle g₁ (g₁⁻¹ • p) : GL2 K) =
        g₁ * shapiroSec (g₁⁻¹ • p) := by
      rw [shapiroCocycle_coe, smul_inv_smul]; group
    have hsb2 : shapiroSec (g₁⁻¹ • p) * (shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p) : GL2 K) =
        g₂ * shapiroSec ((g₁ * g₂)⁻¹ • p) := by
      rw [shapiroCocycle_coe]
      have hgp : g₂ • ((g₁ * g₂)⁻¹ • p) = g₁⁻¹ • p := by
        rw [mul_inv_rev, mul_smul, smul_inv_smul]
      rw [hgp]; group
    have h12 : (shapiroCocycle (g₁ * g₂) ((g₁ * g₂)⁻¹ • p) : GL2 K) =
        (shapiroCocycle g₁ (g₁⁻¹ • p) : GL2 K) * (shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p) : GL2 K) := by
      have hm := congrArg Subtype.val (shapiroCocycle_mul g₁ g₂ ((g₁ * g₂)⁻¹ • p))
      have hgp : g₂ • ((g₁ * g₂)⁻¹ • p) = g₁⁻¹ • p := by
        rw [mul_inv_rev, mul_smul, smul_inv_smul]
      rw [hgp] at hm; exact hm
    have h2 : shapiroCocycle g₂ (g₂⁻¹ • (g₁⁻¹ • p)) = shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p) := by
      congr 1; rw [mul_inv_rev, mul_smul]
    have h2s : shapiroSec (g₂⁻¹ • (g₁⁻¹ • p)) = shapiroSec ((g₁ * g₂)⁻¹ • p) := by
      congr 1; rw [mul_inv_rev, mul_smul]
    rw [hs0p, hsb1, hsb2, h12, h2, h2s]
    abel

/-- **Shapiro Lift Theorem**:
If `u ∈ D20 K` satisfies `dv20 u = 0` and `(Chains (Borel K)).cl (shapiroR u) = 0`,
then `u` lifts to some `x3 ∈ D30 K` with `dv30 x3 = u`! -/
theorem shapiro_lift (u : D20 K) (hu : dv20 u = 0)
    (h0 : (Chains (Borel K)).cl (shapiroR u) = 0) :
    ∃ x3 : D30 K, dv30 x3 = u := by
  have hcyc : (Chains (Borel K)).Cycle (shapiroR u) := by
    rw [Cx.cycle_iff (j := -1) (by decide), d_shapiroR, hu, map_zero]
  obtain ⟨w, hw⟩ := (cl_eq_zero hcyc).mp h0
  refine ⟨shapiroI3 w - shapiroH u, ?_⟩
  rw [map_sub, dv30_shapiroI3, hw, dv30_shapiroH, hu, map_zero, sub_zero]
  abel

end DoubleComplex

/-! ## Section 5: Explicit Dupont–Sah Lift for `z : Punc K` and Wedge Computation -/

section ExplicitLift

variable {K : Type} [Field K]

/-- Diagonal `GL₂(K)` matrix `diag(t.1, t.2)`. -/
def diagGL2 (t : Torus K) : GL2 K := (torusToBorel t).1

@[simp] lemma diagGL2_one : diagGL2 (1 : Torus K) = 1 :=
  congrArg Subtype.val (torusToBorel (K := K)).map_one

@[simp] lemma diagGL2_mul (a b : Torus K) : diagGL2 (a * b) = diagGL2 a * diagGL2 b :=
  congrArg Subtype.val ((torusToBorel (K := K)).map_mul a b)

@[simp] lemma diagGL2_inv (t : Torus K) : (diagGL2 t)⁻¹ = diagGL2 t⁻¹ :=
  (congrArg Subtype.val ((torusToBorel (K := K)).map_inv t)).symm

lemma diagGL2_smul_none (t : Torus K) : diagGL2 t • (none : P1 K) = none :=
  (mem_borelSub_iff (diagGL2 t)).mp (torusToBorel t).2

lemma diagGL2_smul_zero (t : Torus K) : diagGL2 t • (some (0 : K) : P1 K) = some 0 := by
  change p1Proj (gl2Mat (diagGL2 t) *ᵥ p1Vec (some (0 : K))) = some 0
  have hv : gl2Mat (diagGL2 t) *ᵥ p1Vec (some (0 : K)) = ![0, (t.2 : K)] := by
    ext i; fin_cases i <;>
      simp [diagGL2, torusToBorel, gl2Mat_mkGL2, p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv]; simp [p1Proj, t.2.ne_zero]

lemma shapiroCocycle_borel_none (b : Borel K) : shapiroCocycle b.1 none = b := by
  apply Subtype.ext
  have h1 : b.1 • (none : P1 K) = none := (mem_borelSub_iff b.1).mp b.2
  simp [shapiroCocycle_coe, h1, shapiroSec]

lemma shapiroCocycle_diag_none (t : Torus K) : shapiroCocycle (diagGL2 t) none = torusToBorel t :=
  shapiroCocycle_borel_none (torusToBorel t)

lemma shapiroCocycle_diag_zero (t : Torus K) :
    shapiroCocycle (diagGL2 t) (some 0) = torusToBorel (t.2, t.1) := by
  apply Subtype.ext; apply gl2_ext
  rw [shapiroCocycle_coe, diagGL2_smul_zero]
  have hinv : (shapiroSec (some (0 : K)))⁻¹ = shapiroSec (some (0 : K)) := by
    apply inv_eq_of_mul_eq_one_left; apply gl2_ext; ext i j
    simp only [gl2Mat_mul, gl2Mat_one]
    fin_cases i <;> fin_cases j <;>
      simp [shapiroSec, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv]
  ext i j
  simp only [gl2Mat_mul]
  fin_cases i <;> fin_cases j <;>
    simp [shapiroSec, diagGL2, torusToBorel, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma borelToTorus_torusToBorel (t : Torus K) : borelToTorus (torusToBorel t) = t := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
    simp [borelToTorus, torusToBorel, gl2Mat_mkGL2]

/-- Convenience helper: prove `borelToTorus (shapiroCocycle g p) = t` by checking the 2×2 matrix identity
`g * σ(p) = σ(q) * B` with `q = g • p` and `B` upper-triangular with diagonal `(t.1, t.2)`. -/
private lemma borelToTorus_shapiro_eq {g : GL2 K} {p q : P1 K} {t : Torus K}
    (hq : g • p = q)
    (h00 : (gl2Mat ((shapiroSec q)⁻¹) * gl2Mat g * gl2Mat (shapiroSec p)) 0 0 = (t.1 : K))
    (h11 : (gl2Mat ((shapiroSec q)⁻¹) * gl2Mat g * gl2Mat (shapiroSec p)) 1 1 = (t.2 : K)) :
    borelToTorus (shapiroCocycle g p) = t := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · change gl2Mat ((shapiroSec (g • p))⁻¹ * g * shapiroSec p) 0 0 = (t.1 : K)
    rw [hq]; exact h00
  · change gl2Mat ((shapiroSec (g • p))⁻¹ * g * shapiroSec p) 1 1 = (t.2 : K)
    rw [hq]; exact h11

/-- Helper: `gl2Mat (shapiroSec (some x))⁻¹ = !![0, 1; 1, -x]`. -/
private lemma gl2Mat_shapiroSec_inv_some (x : K) :
    gl2Mat (shapiroSec (some x))⁻¹ = !![0, 1; 1, -x] := by
  have hM : (!![0, 1; 1, -x] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp
  have hinv : (shapiroSec (some x))⁻¹ = mkGL2 !![0, 1; 1, -x] hM := by
    apply inv_eq_of_mul_eq_one_left; apply gl2_ext; ext i j
    simp only [gl2Mat_mul, gl2Mat_one]
    fin_cases i <;> fin_cases j <;>
      simp [shapiroSec, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv, gl2Mat_mkGL2]

/-- Helper: check `g • p = q` via `gl2Mat g *ᵥ p1Vec p = c • p1Vec q` for `c ≠ 0`. -/
private lemma gl2_smul_eq_of_mulVec {g : GL2 K} {p q : P1 K} {c : K} (hc : c ≠ 0)
    (h : gl2Mat g *ᵥ p1Vec p = c • p1Vec q) : g • p = q := by
  change p1Proj (gl2Mat g *ᵥ p1Vec p) = q
  rw [h]
  cases q with
  | none =>
    simp [p1Vec, p1Proj]
  | some y =>
    simp [p1Vec, p1Proj, hc, mul_div_cancel_left₀ y hc]

/-- Fixed `GL₂(K)` matrices `s` (`s⁻¹ = [[1, 1], [0, 1]]`) and `t` (`t⁻¹ = [[0, 1], [1, 1]]`). -/
def matS (K : Type) [Field K] : GL2 K :=
  mkGL2 !![1, -1; 0, 1] (by rw [Matrix.det_fin_two]; simp)

def matT (K : Type) [Field K] : GL2 K :=
  mkGL2 !![-1, 1; 1, 0] (by rw [Matrix.det_fin_two]; simp)

lemma gl2Mat_matS_inv : gl2Mat (matS K)⁻¹ = !![1, 1; 0, 1] := by
  have hM : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp
  have hinv : (matS K)⁻¹ = mkGL2 !![1, 1; 0, 1] hM := by
    apply inv_eq_of_mul_eq_one_left; apply gl2_ext; ext i j
    simp only [gl2Mat_mul, gl2Mat_one]
    fin_cases i <;> fin_cases j <;> simp [matS, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv, gl2Mat_mkGL2]

lemma gl2Mat_matT_inv : gl2Mat (matT K)⁻¹ = !![0, 1; 1, 1] := by
  have hM : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp
  have hinv : (matT K)⁻¹ = mkGL2 !![0, 1; 1, 1] hM := by
    apply inv_eq_of_mul_eq_one_left; apply gl2_ext; ext i j
    simp only [gl2Mat_mul, gl2Mat_one]
    fin_cases i <;> fin_cases j <;> simp [matT, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv, gl2Mat_mkGL2]

/-- Explicit `GL₂(K)` matrices `A_z, B_z, C_z` for `z : Punc K`. -/
def matA (z : Punc K) : GL2 K :=
  let zv : K := z.1
  let h1z : 1 - zv ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  let M : Matrix (Fin 2) (Fin 2) K := !![-(1 - zv)⁻¹, (1 - zv)⁻¹; zv⁻¹, 0]
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero (inv_ne_zero h1z) (inv_ne_zero z.2.1)
  mkGL2 M hM

def matB (z : Punc K) : GL2 K :=
  let zv : K := z.1
  let h1z : 1 - zv ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  let M : Matrix (Fin 2) (Fin 2) K := !![(1 - zv)⁻¹, -(1 - zv)⁻¹; 0, -1]
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, mul_one, mul_zero, sub_zero, neg_ne_zero]
    exact inv_ne_zero h1z
  mkGL2 M hM

def matC (z : Punc K) : GL2 K :=
  diagGL2 (1, Units.mk0 z.1 z.2.1)

lemma gl2Mat_matA_inv (z : Punc K) : gl2Mat (matA z)⁻¹ = !![0, z.1; 1 - z.1, z.1] := by
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  have hM : (!![0, z.1; 1 - z.1, z.1] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [z.2.1, h1z]
  have hinv : (matA z)⁻¹ = mkGL2 !![0, z.1; 1 - z.1, z.1] hM := by
    apply inv_eq_of_mul_eq_one_left; apply gl2_ext; ext i j
    simp only [gl2Mat_mul, gl2Mat_one]
    fin_cases i <;> fin_cases j <;>
      simp [matA, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two, z.2.1, h1z]
  rw [hinv, gl2Mat_mkGL2]

lemma gl2Mat_matB_inv (z : Punc K) : gl2Mat (matB z)⁻¹ = !![1 - z.1, -1; 0, -1] := by
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  have hM : (!![1 - z.1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_neg, mul_one, mul_zero, sub_zero, neg_ne_zero]
    exact h1z
  have hinv : (matB z)⁻¹ = mkGL2 !![1 - z.1, -1; 0, -1] hM := by
    apply inv_eq_of_mul_eq_one_left; apply gl2_ext; ext i j
    simp only [gl2Mat_mul, gl2Mat_one]
    fin_cases i <;> fin_cases j <;>
      simp [matB, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two, h1z]
  rw [hinv, gl2Mat_mkGL2]

lemma gl2Mat_matC_inv (z : Punc K) : gl2Mat (matC z)⁻¹ = !![1, 0; 0, z.1⁻¹] := by
  have hinv : (matC z)⁻¹ = diagGL2 (1, (Units.mk0 z.1 z.2.1)⁻¹) := by
    rw [matC, diagGL2_inv]; rfl
  rw [hinv]; simp [diagGL2, torusToBorel, gl2Mat_mkGL2]

/-- Actions of `s⁻¹, t⁻¹, A_z⁻¹, B_z⁻¹, C_z⁻¹` on `∞, 0, 1`. -/
lemma matS_inv_smul_none : (matS K)⁻¹ • (none : P1 K) = none :=
  gl2_smul_eq_of_mulVec one_ne_zero (by
    rw [gl2Mat_matS_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matS_inv_smul_zero : (matS K)⁻¹ • (some (0 : K)) = some 1 :=
  gl2_smul_eq_of_mulVec one_ne_zero (by
    rw [gl2Mat_matS_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matT_inv_smul_none : (matT K)⁻¹ • (none : P1 K) = some 0 :=
  gl2_smul_eq_of_mulVec one_ne_zero (by
    rw [gl2Mat_matT_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matT_inv_smul_zero : (matT K)⁻¹ • (some (0 : K)) = some 1 :=
  gl2_smul_eq_of_mulVec one_ne_zero (by
    rw [gl2Mat_matT_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matA_inv_smul_none (z : Punc K) : (matA z)⁻¹ • (none : P1 K) = some 0 :=
  gl2_smul_eq_of_mulVec (sub_ne_zero.mpr z.2.2.symm) (by
    rw [gl2Mat_matA_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matA_inv_smul_zero (z : Punc K) : (matA z)⁻¹ • (some (0 : K)) = some 1 :=
  gl2_smul_eq_of_mulVec z.2.1 (by
    rw [gl2Mat_matA_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matA_inv_smul_one (z : Punc K) : (matA z)⁻¹ • (some (1 : K)) = some z.1 :=
  gl2_smul_eq_of_mulVec one_ne_zero (by
    rw [gl2Mat_matA_inv]
    ext i; fin_cases i <;>
      simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matB_inv_smul_none (z : Punc K) : (matB z)⁻¹ • (none : P1 K) = none :=
  gl2_smul_eq_of_mulVec (sub_ne_zero.mpr z.2.2.symm) (by
    rw [gl2Mat_matB_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matB_inv_smul_zero (z : Punc K) : (matB z)⁻¹ • (some (0 : K)) = some 1 :=
  gl2_smul_eq_of_mulVec (neg_ne_zero.mpr one_ne_zero) (by
    rw [gl2Mat_matB_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matB_inv_smul_one (z : Punc K) : (matB z)⁻¹ • (some (1 : K)) = some z.1 :=
  gl2_smul_eq_of_mulVec (neg_ne_zero.mpr one_ne_zero) (by
    rw [gl2Mat_matB_inv]
    ext i; fin_cases i
    · simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matC_inv_smul_none (z : Punc K) : (matC z)⁻¹ • (none : P1 K) = none :=
  gl2_smul_eq_of_mulVec one_ne_zero (by
    rw [gl2Mat_matC_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matC_inv_smul_zero (z : Punc K) : (matC z)⁻¹ • (some (0 : K)) = some 0 :=
  gl2_smul_eq_of_mulVec (inv_ne_zero z.2.1) (by
    rw [gl2Mat_matC_inv]
    ext i; fin_cases i <;> simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

lemma matC_inv_smul_one (z : Punc K) : (matC z)⁻¹ • (some (1 : K)) = some z.1 :=
  gl2_smul_eq_of_mulVec (inv_ne_zero z.2.1) (by
    rw [gl2Mat_matC_inv]
    ext i; fin_cases i <;>
      simp [p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, z.2.1])

/-- The 5 torus elements `τ₁..τ₅` and `-I` for `z : Punc K`. -/
def uz (z : Punc K) : Kˣ := Units.mk0 z.1 z.2.1
def u1z (z : Punc K) : Kˣ := Units.mk0 (1 - z.1) (sub_ne_zero.mpr z.2.2.symm)

def tau1 (z : Punc K) : Torus K := (-uz z, -1)
def tau2 (z : Punc K) : Torus K := ((uz z * u1z z)⁻¹, (uz z)⁻¹)
def tau3 (z : Punc K) : Torus K := (u1z z, -uz z)
def tau4 (z : Punc K) : Torus K := (u1z z, uz z)
def tau5 (z : Punc K) : Torus K := ((u1z z)⁻¹, -1)
def negIT (K : Type) [Field K] : Torus K := (-1, -1)

/-- The 6 matrix identities linking `τ₁..τ₅` with `s, t, A_z, B_z, C_z`. -/
lemma tau1_mul_tA (z : Punc K) : diagGL2 (tau1 z) * (matT K * matA z) = matT K * matB z := by
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  apply gl2_ext; ext i j
  simp only [gl2Mat_mul]
  fin_cases i <;> fin_cases j <;>
    simp [diagGL2, torusToBorel, tau1, uz, matT, matA, matB, gl2Mat_mkGL2,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    (field_simp [z.2.1, h1z]; ring)

lemma tau2_mul_tC (z : Punc K) : diagGL2 (tau2 z) * (matT K * matC z) = matS K * matA z := by
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  apply gl2_ext; ext i j
  simp only [gl2Mat_mul]
  fin_cases i <;> fin_cases j <;>
    simp [diagGL2, torusToBorel, tau2, uz, u1z, matT, matS, matA, matC, gl2Mat_mkGL2,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    (field_simp [z.2.1, h1z]; try ring)

lemma tau3_mul_sB (z : Punc K) : diagGL2 (tau3 z) * (matS K * matB z) = matS K * matC z := by
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  apply gl2_ext; ext i j
  simp only [gl2Mat_mul]
  fin_cases i <;> fin_cases j <;>
    simp [diagGL2, torusToBorel, tau3, uz, u1z, matS, matB, matC, gl2Mat_mkGL2,
      Matrix.mul_apply, Fin.sum_univ_two, h1z]
  field_simp [h1z]; ring

lemma tau4_mul_A (z : Punc K) : diagGL2 (tau4 z) * matA z = matT K := by
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  apply gl2_ext; ext i j
  simp only [gl2Mat_mul]
  fin_cases i <;> fin_cases j <;>
    simp [diagGL2, torusToBorel, tau4, uz, u1z, matT, matA, gl2Mat_mkGL2,
      Matrix.mul_apply, Fin.sum_univ_two, z.2.1, h1z]

lemma tau5_mul_s (z : Punc K) : diagGL2 (tau5 z) * matS K = matB z := by
  apply gl2_ext; ext i j
  simp only [gl2Mat_mul]
  fin_cases i <;> fin_cases j <;>
    simp [diagGL2, torusToBorel, tau5, u1z, matS, matB, gl2Mat_mkGL2,
      Matrix.mul_apply, Fin.sum_univ_two]

lemma tau_prod_eq (z : Punc K) :
    tau1 z * tau2 z * tau3 z * tau4 z * tau5 z = negIT K * (1, uz z) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Units.val_neg, Units.val_one,
      Units.val_inv_eq_inv_val, tau1, tau2, tau3, tau4, tau5, negIT, uz, u1z, Units.val_mk0]
  · field_simp [z.2.1, sub_ne_zero.mpr z.2.2.symm]
  · field_simp [z.2.1]

lemma negIT_mul_self : negIT K * negIT K = 1 := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> simp [negIT]

/-- Standard tuples in `ℙ¹(K)`. -/
def std4 (z : Punc K) : Fin 4 → P1 K := ![none, some 0, some 1, some z.1]
def std3 (K : Type) [Field K] : Fin 3 → P1 K := ![none, some 0, some 1]
def std2 (K : Type) [Field K] : Fin 2 → P1 K := ![none, some 0]

/-- Explicit double-complex chains `x0 z ∈ D03`, `x1 z ∈ D12`, `x2 z ∈ D21` for `z : Punc K`. -/
noncomputable def liftX0 (z : Punc K) : D03 K := t03 (std4 z)

noncomputable def liftX1 (z : Punc K) : D12 K :=
  t12 (matA z) (std3 K) - t12 (matB z) (std3 K) + t12 (matC z) (std3 K)

noncomputable def pont21 (u v : Torus K) : D21 K :=
  t21 (diagGL2 u) (diagGL2 v) (std2 K) - t21 (diagGL2 v) (diagGL2 u) (std2 K)

noncomputable def liftYCore (z : Punc K) : D21 K :=
  let s := matS K
  let t := matT K
  let A := matA z
  let B := matB z
  let C := matC z
  let T1 := diagGL2 (tau1 z)
  let T2 := diagGL2 (tau2 z)
  let T3 := diagGL2 (tau3 z)
  let T4 := diagGL2 (tau4 z)
  let T5 := diagGL2 (tau5 z)
  let P2 := diagGL2 (tau1 z * tau2 z)
  let P3 := diagGL2 (tau1 z * tau2 z * tau3 z)
  let P4 := diagGL2 (tau1 z * tau2 z * tau3 z * tau4 z)
  let mI := diagGL2 (negIT K)
  let p := std2 K
  t21 t A p - t21 s A p - t21 t B p + t21 s B p + t21 t C p - t21 s C p +
    t21 T1 (t * A) p + t21 T2 (t * C) p + t21 T3 (s * B) p + t21 T4 A p + t21 T5 s p -
    t21 T1 T2 p - t21 P2 T3 p - t21 P3 T4 p - t21 P4 T5 p +
    t21 mI C p - (1 / 2 : ℚ) • t21 mI mI p - (1 / 2 : ℚ) • t21 1 1 p

noncomputable def liftYPont (z : Punc K) : D21 K :=
  (-1 / 2 : ℚ) • pont21 (uz z, 1) (1, uz z) +
    (1 / 4 : ℚ) • pont21 (uz z, 1) (1, u1z z) +
    (1 / 4 : ℚ) • pont21 (u1z z, 1) (1, uz z) +
    (-1 / 4 : ℚ) • pont21 (uz z, 1) (u1z z, 1) +
    (1 / 4 : ℚ) • pont21 (1, uz z) (1, u1z z)

noncomputable def liftX2 (z : Punc K) : D21 K := -(liftYCore z + liftYPont z)

lemma ev03_liftX0 [CharZero K] (z : Punc K) : ev03 (liftX0 z) = -preBlochMk z := by
  rw [liftX0, ev03_t03, std4, p1Cr_std]

/-- Step 1 identity: `dh03 (liftX0 z) = dv12 (liftX1 z)`. -/
lemma dh03_liftX0 (z : Punc K) : dh03 (liftX0 z) = dv12 (liftX1 z) := by
  rw [liftX0, liftX1, dh03_t03, map_add, map_sub, dv12_t12, dv12_t12, dv12_t12]
  have eA : (fun i => (matA z)⁻¹ • std3 K i) = std4 z ∘ (0 : Fin 4).succAbove := by
    funext i; fin_cases i
    · exact matA_inv_smul_none z
    · exact matA_inv_smul_zero z
    · exact matA_inv_smul_one z
  have eB : (fun i => (matB z)⁻¹ • std3 K i) = std4 z ∘ (1 : Fin 4).succAbove := by
    funext i; fin_cases i
    · exact matB_inv_smul_none z
    · exact matB_inv_smul_zero z
    · exact matB_inv_smul_one z
  have eC : (fun i => (matC z)⁻¹ • std3 K i) = std4 z ∘ (2 : Fin 4).succAbove := by
    funext i; fin_cases i
    · exact matC_inv_smul_none z
    · exact matC_inv_smul_zero z
    · exact matC_inv_smul_one z
  have e3 : std4 z ∘ (3 : Fin 4).succAbove = std3 K := by
    funext i; fin_cases i <;> rfl
  rw [eA, eB, eC, e3]; abel

lemma dv21_pont21 (u v : Torus K) : dv21 (pont21 u v) = 0 := by
  rw [pont21, map_sub, dv21_t21, dv21_t21]
  have hu : (fun i => (diagGL2 u)⁻¹ • std2 K i) = std2 K := by
    funext i; fin_cases i
    · rw [diagGL2_inv]; exact diagGL2_smul_none u⁻¹
    · rw [diagGL2_inv]; exact diagGL2_smul_zero u⁻¹
  have hv : (fun i => (diagGL2 v)⁻¹ • std2 K i) = std2 K := by
    funext i; fin_cases i
    · rw [diagGL2_inv]; exact diagGL2_smul_none v⁻¹
    · rw [diagGL2_inv]; exact diagGL2_smul_zero v⁻¹
  have hcomm : diagGL2 u * diagGL2 v = diagGL2 v * diagGL2 u := by
    rw [← diagGL2_mul, ← diagGL2_mul, mul_comm]
  rw [hu, hv, hcomm]; abel

/-- Step 2 identity: `dh12 (liftX1 z) = -dv21 (liftX2 z)`. -/
lemma dh12_liftX1 (z : Punc K) : dh12 (liftX1 z) = -dv21 (liftX2 z) := by
  rw [liftX2, map_neg, neg_neg, map_add]
  have hpont : dv21 (liftYPont z) = 0 := by
    simp [liftYPont, dv21_pont21]
  rw [hpont, add_zero]
  have hdiag_std2 : ∀ t : Torus K, (fun i => (diagGL2 t)⁻¹ • std2 K i) = std2 K := by
    intro t; funext i; fin_cases i
    · rw [diagGL2_inv]; exact diagGL2_smul_none t⁻¹
    · rw [diagGL2_inv]; exact diagGL2_smul_zero t⁻¹
  have hs_std2 : (fun i => (matS K)⁻¹ • std2 K i) = std3 K ∘ (1 : Fin 3).succAbove := by
    funext i; fin_cases i
    · exact matS_inv_smul_none
    · exact matS_inv_smul_zero
  have ht_std2 : (fun i => (matT K)⁻¹ • std2 K i) = std3 K ∘ (0 : Fin 3).succAbove := by
    funext i; fin_cases i
    · exact matT_inv_smul_none
    · exact matT_inv_smul_zero
  have h2_std2 : std3 K ∘ (2 : Fin 3).succAbove = std2 K := by
    funext i; fin_cases i <;> rfl
  have h1_std2 : (fun i => (1 : GL2 K)⁻¹ • std2 K i) = std2 K := by
    funext i; simp
  have hmI2 : diagGL2 (negIT K) * diagGL2 (negIT K) = 1 := by
    rw [← diagGL2_mul, negIT_mul_self, diagGL2_one]
  have hP45 : diagGL2 (tau1 z * tau2 z * tau3 z * tau4 z) * diagGL2 (tau5 z) =
      diagGL2 (negIT K) * matC z := by
    rw [← diagGL2_mul, tau_prod_eq, diagGL2_mul]; rfl
  rw [liftX1, liftYCore]
  simp only [map_add, map_sub, map_smul, dh12_t12, dv21_t21, hdiag_std2, hs_std2, ht_std2, h2_std2,
    h1_std2, tau1_mul_tA, tau2_mul_tC, tau3_mul_sB, tau4_mul_A, tau5_mul_s,
    hmI2, hP45, ← diagGL2_mul, mul_one]
  module

/-! ### Exact Wedge Evaluation of `shapiroR (dh21 (liftX2 z))` -/

/-- The map `Kˣ →* Torus K` sending `u ↦ (u, u⁻¹)`. -/
def diagAntiHom (K : Type) [Field K] : Kˣ →* Torus K where
  toFun u := (u, u⁻¹)
  map_one' := Prod.ext rfl inv_one
  map_mul' a b := Prod.ext rfl (mul_inv a b)

/-- Key vanishing: `uA (-1 : Kˣ) = 0` in `UA Kˣ` (and similarly for `(-1, 1)`, `(1, -1)`, `(-1, -1)` in `UA (Torus K)`). -/
lemma uA_neg_one_units : uA (-1 : Kˣ) = 0 := by
  have h2 : (2 : ℚ) • uA (-1 : Kˣ) = 0 := by
    rw [two_smul, ← uA_mul]
    have : (-1 : Kˣ) * (-1 : Kˣ) = 1 := by apply Units.ext; simp
    rw [this, uA_one]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Coordinate embeddings `inL u = uA (u, 1)` and `inR u = uA (1, u)` into `UA (Torus K)`. -/
private def inL (u : Kˣ) : UA (Torus K) := uA (u, 1)
private def inR (u : Kˣ) : UA (Torus K) := uA (1, u)

private lemma uA_torus_eq (a d : Kˣ) : uA (a, d) = inL a + inR d := by
  have h : (a, d) = (a, 1) * (1, d) := Prod.ext (mul_one a).symm (one_mul d).symm
  rw [h, uA_mul]; rfl

private lemma inL_mul (a b : Kˣ) : inL (a * b) = inL a + inL b := by
  unfold inL; rw [← uA_mul]; simp

private lemma inR_mul (a b : Kˣ) : inR (a * b) = inR a + inR b := by
  unfold inR; rw [← uA_mul]; simp

private lemma inL_inv (a : Kˣ) : inL a⁻¹ = -inL a := by
  unfold inL; rw [← uA_inv]; rfl

private lemma inR_inv (a : Kˣ) : inR a⁻¹ = -inR a := by
  unfold inR; rw [← uA_inv]; rfl

private lemma inL_one : inL (1 : Kˣ) = 0 := uA_one
private lemma inR_one : inR (1 : Kˣ) = 0 := uA_one

private lemma inL_neg_one : inL (-1 : Kˣ) = 0 := by
  have h2 : (2 : ℚ) • inL (-1 : Kˣ) = 0 := by
    rw [two_smul, ← inL_mul]
    have : (-1 : Kˣ) * (-1 : Kˣ) = 1 := by apply Units.ext; simp
    rw [this, inL_one]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma inR_neg_one : inR (-1 : Kˣ) = 0 := by
  have h2 : (2 : ℚ) • inR (-1 : Kˣ) = 0 := by
    rw [two_smul, ← inR_mul]
    have : (-1 : Kˣ) * (-1 : Kˣ) = 1 := by apply Units.ext; simp
    rw [this, inR_one]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma inL_neg (a : Kˣ) : inL (-a) = inL a := by
  have h : -a = (-1) * a := by apply Units.ext; simp
  rw [h, inL_mul, inL_neg_one, zero_add]

private lemma inR_neg (a : Kˣ) : inR (-a) = inR a := by
  have h : -a = (-1) * a := by apply Units.ext; simp
  rw [h, inR_mul, inR_neg_one, zero_add]

/-- Direct evaluation of `wedgeAbChain (Torus K)` on `borelToTorus (shapiroR (t20 g₁ g₂ p))`. -/
private def torusWedgeTerm (g₁ g₂ : GL2 K) (p : P1 K) : W2A (Torus K) :=
  wedgeUA (uA (borelToTorus (shapiroCocycle g₁ (g₁⁻¹ • p))))
    (uA (borelToTorus (shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p))))

private lemma wedgeAbChain_shapiroR_t20 (g₁ g₂ : GL2 K) (p : P1 K) :
    wedgeAbChain (Torus K)
      ((MixedTate.KTheory.Stable.chainsMap (borelToTorus (K := K))).f (-2) (shapiroR (t20 g₁ g₂ p))) =
      torusWedgeTerm g₁ g₂ p := by
  rw [shapiroR_t20]
  set b₁ := shapiroCocycle g₁ (g₁⁻¹ • p)
  set b₂ := shapiroCocycle g₂ ((g₁ * g₂)⁻¹ • p)
  have hbar : barTuple2 ![1, b₁⁻¹, (b₁ * b₂)⁻¹] 1 = bar2 b₁⁻¹ b₂⁻¹ 1 := by
    rw [bar2, mul_inv_rev]
  rw [hbar, chainsMap_bar2, bar2, wedgeAbChain_single]
  simp only [one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, mul_one, mul_inv_cancel_right,
    map_inv, uA_inv, torusWedgeTerm]
  simp only [wedgeUA, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, b₁, b₂]

private lemma wedgeAbChain_shapiroR_dh21_t21 (g₁ g₂ : GL2 K) :
    wedgeAbChain (Torus K)
      ((MixedTate.KTheory.Stable.chainsMap (borelToTorus (K := K))).f (-2)
        (shapiroR (dh21 (t21 g₁ g₂ (std2 K))))) =
      torusWedgeTerm g₁ g₂ (some 0) - torusWedgeTerm g₁ g₂ none := by
  rw [dh21_t21, map_sub, map_sub, map_sub, wedgeAbChain_shapiroR_t20, wedgeAbChain_shapiroR_t20]
  rfl

private lemma torusWedgeTerm_diag (u v : Torus K) :
    torusWedgeTerm (diagGL2 u) (diagGL2 v) none = wedgeUA (uA u) (uA v) ∧
    torusWedgeTerm (diagGL2 u) (diagGL2 v) (some 0) = wedgeUA (uA (u.2, u.1)) (uA (v.2, v.1)) := by
  have huv_inv : (diagGL2 u * diagGL2 v)⁻¹ = diagGL2 (u * v)⁻¹ := by
    rw [← diagGL2_mul, diagGL2_inv]
  constructor
  · simp only [torusWedgeTerm, diagGL2_inv, huv_inv, diagGL2_smul_none,
      shapiroCocycle_diag_none, borelToTorus_torusToBorel]
  · simp only [torusWedgeTerm, diagGL2_inv, huv_inv, diagGL2_smul_zero,
      shapiroCocycle_diag_zero, borelToTorus_torusToBorel]

private lemma torusWedgeTerm_matS_none (g : GL2 K) :
    torusWedgeTerm (matS K) g none = 0 := by
  unfold torusWedgeTerm
  have h1 : borelToTorus (shapiroCocycle (matS K) ((matS K)⁻¹ • none)) = (1, 1) := by
    rw [matS_inv_smul_none]
    refine borelToTorus_shapiro_eq (q := none)
      (inv_smul_eq_iff.mp matS_inv_smul_none).symm ?_ ?_ <;>
      (simp only [shapiroSec, inv_one, gl2Mat_one, Matrix.one_mul, Matrix.mul_one, matS, gl2Mat_mkGL2];
       simp)
  rw [h1]
  have : uA ((1 : Kˣ), (1 : Kˣ)) = 0 := uA_one
  rw [this]; simp [wedgeUA]

private lemma torusWedgeTerm_matS_zero (g : GL2 K) :
    torusWedgeTerm (matS K) g (some 0) = 0 := by
  unfold torusWedgeTerm
  have h1 : borelToTorus (shapiroCocycle (matS K) ((matS K)⁻¹ • some 0)) = (1, 1) := by
    rw [matS_inv_smul_zero]
    refine borelToTorus_shapiro_eq (q := some 0)
      (inv_smul_eq_iff.mp matS_inv_smul_zero).symm ?_ ?_ <;>
      (rw [gl2Mat_shapiroSec_inv_some];
       simp [shapiroSec, matS, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two])
  rw [h1]
  have : uA ((1 : Kˣ), (1 : Kˣ)) = 0 := uA_one
  rw [this]; simp [wedgeUA]

private lemma torusWedgeTerm_matT_none (g : GL2 K) :
    torusWedgeTerm (matT K) g none = 0 := by
  unfold torusWedgeTerm
  have h1 : borelToTorus (shapiroCocycle (matT K) ((matT K)⁻¹ • none)) = (1, 1) := by
    rw [matT_inv_smul_none]
    refine borelToTorus_shapiro_eq (q := none)
      (inv_smul_eq_iff.mp matT_inv_smul_none).symm ?_ ?_ <;>
      (simp only [shapiroSec, inv_one, gl2Mat_one, Matrix.one_mul, matT, gl2Mat_mkGL2];
       simp [Matrix.mul_apply, Fin.sum_univ_two])
  rw [h1]
  have : uA ((1 : Kˣ), (1 : Kˣ)) = 0 := uA_one
  rw [this]; simp [wedgeUA]

private lemma torusWedgeTerm_matT_zero (g : GL2 K) :
    torusWedgeTerm (matT K) g (some 0) = 0 := by
  unfold torusWedgeTerm
  have h1 : borelToTorus (shapiroCocycle (matT K) ((matT K)⁻¹ • some 0)) = (1, -1) := by
    rw [matT_inv_smul_zero]
    refine borelToTorus_shapiro_eq (q := some 0)
      (inv_smul_eq_iff.mp matT_inv_smul_zero).symm ?_ ?_ <;>
      (rw [gl2Mat_shapiroSec_inv_some];
       simp [shapiroSec, matT, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two])
  rw [h1, uA_torus_eq, inL_one, inR_neg_one, add_zero]; simp [wedgeUA]

private lemma torusWedgeTerm_tau5_matS (z : Punc K) :
    torusWedgeTerm (diagGL2 (tau5 z)) (matS K) none = 0 ∧
    torusWedgeTerm (diagGL2 (tau5 z)) (matS K) (some 0) = 0 := by
  constructor
  · unfold torusWedgeTerm
    rw [mul_inv_rev, mul_smul, diagGL2_inv, diagGL2_smul_none, matS_inv_smul_none]
    have h2 : borelToTorus (shapiroCocycle (matS K) none) = (1, 1) := by
      refine borelToTorus_shapiro_eq (q := none)
        (inv_smul_eq_iff.mp matS_inv_smul_none).symm ?_ ?_ <;>
        (simp only [shapiroSec, inv_one, gl2Mat_one, Matrix.one_mul, Matrix.mul_one, matS, gl2Mat_mkGL2];
         simp)
    rw [h2]; have : uA ((1 : Kˣ), (1 : Kˣ)) = 0 := uA_one; rw [this]; simp [wedgeUA]
  · unfold torusWedgeTerm
    rw [mul_inv_rev, mul_smul, diagGL2_inv, diagGL2_smul_zero, matS_inv_smul_zero]
    have h2 : borelToTorus (shapiroCocycle (matS K) (some 1)) = (1, 1) := by
      refine borelToTorus_shapiro_eq (q := some 0)
        (inv_smul_eq_iff.mp matS_inv_smul_zero).symm ?_ ?_ <;>
        (rw [gl2Mat_shapiroSec_inv_some];
         simp [shapiroSec, matS, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two])
    rw [h2]; have : uA ((1 : Kˣ), (1 : Kˣ)) = 0 := uA_one; rw [this]; simp [wedgeUA]

/-- The 4 non-diagonal nonzero terms: `(T1, tA)`, `(T2, tC)`, `(T3, sB)`, `(T4, A)`. -/
private lemma shapiro_tA (z : Punc K) :
    borelToTorus (shapiroCocycle (matT K * matA z) (some 1)) = ((uz z)⁻¹, -(u1z z)⁻¹) ∧
    borelToTorus (shapiroCocycle (matT K * matA z) (some z.1)) = (1, (uz z * u1z z)⁻¹) := by
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  have h1 : (matT K * matA z) • (some (1 : K)) = none := by
    rw [mul_smul, ← matA_inv_smul_zero z, smul_inv_smul, ← matT_inv_smul_none, smul_inv_smul]
  have h2 : (matT K * matA z) • (some z.1) = some 0 := by
    rw [mul_smul, ← matA_inv_smul_one z, smul_inv_smul, ← matT_inv_smul_zero, smul_inv_smul]
  constructor
  · refine borelToTorus_shapiro_eq h1 ?_ ?_ <;>
      (simp only [shapiroSec, inv_one, gl2Mat_one, Matrix.one_mul, gl2Mat_mul, matT, matA,
         gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two, uz, u1z, Units.val_inv_eq_inv_val,
         Units.val_neg, Units.val_mk0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one];
       field_simp [z.2.1, h1z]; ring)
  · refine borelToTorus_shapiro_eq h2 ?_ ?_ <;>
      (rw [gl2Mat_shapiroSec_inv_some];
       simp only [shapiroSec, gl2Mat_mul, matT, matA, gl2Mat_mkGL2, uz, u1z];
       simp [Matrix.mul_apply, Fin.sum_univ_two];
       field_simp [z.2.1, h1z]; ring)

private lemma shapiro_tC (z : Punc K) :
    borelToTorus (shapiroCocycle (matT K * matC z) (some 0)) = (uz z, 1) ∧
    borelToTorus (shapiroCocycle (matT K * matC z) (some z.1)) = (uz z, -1) := by
  have h1 : (matT K * matC z) • (some (0 : K)) = none := by
    rw [mul_smul, ← matC_inv_smul_zero z, smul_inv_smul, ← matT_inv_smul_none, smul_inv_smul]
  have h2 : (matT K * matC z) • (some z.1) = some 0 := by
    rw [mul_smul, ← matC_inv_smul_one z, smul_inv_smul, ← matT_inv_smul_zero, smul_inv_smul]
  constructor
  · refine borelToTorus_shapiro_eq h1 ?_ ?_ <;>
      (simp only [shapiroSec, inv_one, gl2Mat_one, Matrix.one_mul, gl2Mat_mul, matT, matC, diagGL2,
         torusToBorel, MonoidHom.coe_mk, OneHom.coe_mk, gl2Mat_mkGL2, Matrix.mul_apply,
         Fin.sum_univ_two, uz, Units.val_one, Units.val_mk0, Matrix.of_apply, Matrix.cons_val',
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
       ring)
  · refine borelToTorus_shapiro_eq h2 ?_ ?_ <;>
      (rw [gl2Mat_shapiroSec_inv_some];
       simp only [shapiroSec, gl2Mat_mul, matT, matC, diagGL2, torusToBorel, MonoidHom.coe_mk,
         OneHom.coe_mk, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two, uz, Units.val_neg,
         Units.val_one, Units.val_mk0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one];
       ring)

private lemma shapiro_sB (z : Punc K) :
    borelToTorus (shapiroCocycle (matS K * matB z) none) = ((u1z z)⁻¹, -1) ∧
    borelToTorus (shapiroCocycle (matS K * matB z) (some z.1)) = (-1, (u1z z)⁻¹) := by
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  have h1 : (matS K * matB z) • (none : P1 K) = none := by
    rw [mul_smul, (inv_smul_eq_iff.mp (matB_inv_smul_none z)).symm,
      (inv_smul_eq_iff.mp matS_inv_smul_none).symm]
  have h2 : (matS K * matB z) • (some z.1) = some 0 := by
    rw [mul_smul, ← matB_inv_smul_one z, smul_inv_smul, ← matS_inv_smul_zero, smul_inv_smul]
  constructor
  · refine borelToTorus_shapiro_eq h1 ?_ ?_ <;>
      (simp only [shapiroSec, inv_one, gl2Mat_one, Matrix.one_mul, Matrix.mul_one, gl2Mat_mul,
         matS, matB, gl2Mat_mkGL2, u1z];
       simp [Matrix.mul_apply, Fin.sum_univ_two])
  · refine borelToTorus_shapiro_eq h2 ?_ ?_ <;>
      (rw [gl2Mat_shapiroSec_inv_some];
       simp only [shapiroSec, gl2Mat_mul, matS, matB, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two,
         u1z, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, Units.val_mk0, Matrix.of_apply,
         Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
       field_simp [h1z]; ring)

private lemma shapiro_A (z : Punc K) :
    borelToTorus (shapiroCocycle (matA z) (some 0)) = ((u1z z)⁻¹, (uz z)⁻¹) ∧
    borelToTorus (shapiroCocycle (matA z) (some 1)) = ((uz z)⁻¹, -(u1z z)⁻¹) := by
  have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr z.2.2.symm
  have h1 : (matA z) • (some (0 : K)) = none := by
    rw [← matA_inv_smul_none z, smul_inv_smul]
  have h2 : (matA z) • (some (1 : K)) = some 0 := by
    rw [← matA_inv_smul_zero z, smul_inv_smul]
  constructor
  · refine borelToTorus_shapiro_eq h1 ?_ ?_ <;>
      (simp only [shapiroSec, inv_one, gl2Mat_one, Matrix.one_mul, matA, gl2Mat_mkGL2,
         Matrix.mul_apply, Fin.sum_univ_two, uz, u1z, Units.val_inv_eq_inv_val, Units.val_mk0,
         Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_fin_one];
       ring)
  · refine borelToTorus_shapiro_eq h2 ?_ ?_ <;>
      (rw [gl2Mat_shapiroSec_inv_some];
       simp only [shapiroSec, matA, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two, uz, u1z,
         Units.val_inv_eq_inv_val, Units.val_neg, Units.val_mk0, Matrix.of_apply, Matrix.cons_val',
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
       field_simp [z.2.1, h1z]; ring)

/-- **Main Wedge Identity of Section 5**:
`wedgeAbChain (Torus K) (borelToTorus (shapiroR (dh21 (liftX2 z)))) = mapW2A (diagAntiHom K) (wedgeTerm z)`! -/
theorem wedge_shapiroR_dh21_liftX2 (z : Punc K) :
    wedgeAbChain (Torus K)
      ((MixedTate.KTheory.Stable.chainsMap (borelToTorus (K := K))).f (-2)
        (shapiroR (dh21 (liftX2 z)))) =
      wedgeUA (inL (uz z) - inR (uz z)) (inL (u1z z) - inR (u1z z)) := by
  -- Helper for diag terms:
  have hdiag_diff : ∀ u v : Torus K,
      torusWedgeTerm (diagGL2 u) (diagGL2 v) (some 0) - torusWedgeTerm (diagGL2 u) (diagGL2 v) none =
        wedgeUA (uA (u.2, u.1)) (uA (v.2, v.1)) - wedgeUA (uA u) (uA v) := by
    intro u v; rw [(torusWedgeTerm_diag u v).1, (torusWedgeTerm_diag u v).2]
  have hpont_eval : ∀ u v : Torus K,
      wedgeAbChain (Torus K)
        ((MixedTate.KTheory.Stable.chainsMap (borelToTorus (K := K))).f (-2)
          (shapiroR (dh21 (pont21 u v)))) =
      (2 : ℚ) • (wedgeUA (uA (u.2, u.1)) (uA (v.2, v.1)) - wedgeUA (uA u) (uA v)) := by
    intro u v
    rw [pont21, map_sub, map_sub, map_sub, map_sub,
      wedgeAbChain_shapiroR_dh21_t21, wedgeAbChain_shapiroR_dh21_t21,
      hdiag_diff u v, hdiag_diff v u]
    simp only [wedgeUA]
    module
  -- Evaluate the 4 non-diagonal nonzero terms:
  have hT1_inf : torusWedgeTerm (diagGL2 (tau1 z)) (matT K * matA z) none =
      wedgeUA (uA (tau1 z)) (uA ((uz z)⁻¹, -(u1z z)⁻¹)) := by
    unfold torusWedgeTerm
    have h1 : (diagGL2 (tau1 z))⁻¹ • (none : P1 K) = none := by rw [diagGL2_inv, diagGL2_smul_none]
    have h2 : (diagGL2 (tau1 z) * (matT K * matA z))⁻¹ • (none : P1 K) = some 1 := by
      rw [mul_inv_rev, mul_smul, h1, mul_inv_rev, mul_smul, matT_inv_smul_none, matA_inv_smul_zero]
    rw [h1, h2, shapiroCocycle_diag_none, borelToTorus_torusToBorel, (shapiro_tA z).1]
  have hT1_0 : torusWedgeTerm (diagGL2 (tau1 z)) (matT K * matA z) (some 0) =
      wedgeUA (uA ((tau1 z).2, (tau1 z).1)) (uA (1, (uz z * u1z z)⁻¹)) := by
    unfold torusWedgeTerm
    have h1 : (diagGL2 (tau1 z))⁻¹ • (some (0 : K)) = some 0 := by rw [diagGL2_inv, diagGL2_smul_zero]
    have h2 : (diagGL2 (tau1 z) * (matT K * matA z))⁻¹ • (some (0 : K)) = some z.1 := by
      rw [mul_inv_rev, mul_smul, h1, mul_inv_rev, mul_smul, matT_inv_smul_zero, matA_inv_smul_one]
    rw [h1, h2, shapiroCocycle_diag_zero, borelToTorus_torusToBorel, (shapiro_tA z).2]
  have hT2_inf : torusWedgeTerm (diagGL2 (tau2 z)) (matT K * matC z) none =
      wedgeUA (uA (tau2 z)) (uA (uz z, 1)) := by
    unfold torusWedgeTerm
    have h1 : (diagGL2 (tau2 z))⁻¹ • (none : P1 K) = none := by rw [diagGL2_inv, diagGL2_smul_none]
    have h2 : (diagGL2 (tau2 z) * (matT K * matC z))⁻¹ • (none : P1 K) = some 0 := by
      rw [mul_inv_rev, mul_smul, h1, mul_inv_rev, mul_smul, matT_inv_smul_none, matC_inv_smul_zero]
    rw [h1, h2, shapiroCocycle_diag_none, borelToTorus_torusToBorel, (shapiro_tC z).1]
  have hT2_0 : torusWedgeTerm (diagGL2 (tau2 z)) (matT K * matC z) (some 0) =
      wedgeUA (uA ((tau2 z).2, (tau2 z).1)) (uA (uz z, -1)) := by
    unfold torusWedgeTerm
    have h1 : (diagGL2 (tau2 z))⁻¹ • (some (0 : K)) = some 0 := by rw [diagGL2_inv, diagGL2_smul_zero]
    have h2 : (diagGL2 (tau2 z) * (matT K * matC z))⁻¹ • (some (0 : K)) = some z.1 := by
      rw [mul_inv_rev, mul_smul, h1, mul_inv_rev, mul_smul, matT_inv_smul_zero, matC_inv_smul_one]
    rw [h1, h2, shapiroCocycle_diag_zero, borelToTorus_torusToBorel, (shapiro_tC z).2]
  have hT3_inf : torusWedgeTerm (diagGL2 (tau3 z)) (matS K * matB z) none =
      wedgeUA (uA (tau3 z)) (uA ((u1z z)⁻¹, -1)) := by
    unfold torusWedgeTerm
    have h1 : (diagGL2 (tau3 z))⁻¹ • (none : P1 K) = none := by rw [diagGL2_inv, diagGL2_smul_none]
    have h2 : (diagGL2 (tau3 z) * (matS K * matB z))⁻¹ • (none : P1 K) = none := by
      rw [mul_inv_rev, mul_smul, h1, mul_inv_rev, mul_smul, matS_inv_smul_none, matB_inv_smul_none]
    rw [h1, h2, shapiroCocycle_diag_none, borelToTorus_torusToBorel, (shapiro_sB z).1]
  have hT3_0 : torusWedgeTerm (diagGL2 (tau3 z)) (matS K * matB z) (some 0) =
      wedgeUA (uA ((tau3 z).2, (tau3 z).1)) (uA (-1, (u1z z)⁻¹)) := by
    unfold torusWedgeTerm
    have h1 : (diagGL2 (tau3 z))⁻¹ • (some (0 : K)) = some 0 := by rw [diagGL2_inv, diagGL2_smul_zero]
    have h2 : (diagGL2 (tau3 z) * (matS K * matB z))⁻¹ • (some (0 : K)) = some z.1 := by
      rw [mul_inv_rev, mul_smul, h1, mul_inv_rev, mul_smul, matS_inv_smul_zero, matB_inv_smul_one]
    rw [h1, h2, shapiroCocycle_diag_zero, borelToTorus_torusToBorel, (shapiro_sB z).2]
  have hT4_inf : torusWedgeTerm (diagGL2 (tau4 z)) (matA z) none =
      wedgeUA (uA (tau4 z)) (uA ((u1z z)⁻¹, (uz z)⁻¹)) := by
    unfold torusWedgeTerm
    have h1 : (diagGL2 (tau4 z))⁻¹ • (none : P1 K) = none := by rw [diagGL2_inv, diagGL2_smul_none]
    have h2 : (diagGL2 (tau4 z) * matA z)⁻¹ • (none : P1 K) = some 0 := by
      rw [mul_inv_rev, mul_smul, h1, matA_inv_smul_none]
    rw [h1, h2, shapiroCocycle_diag_none, borelToTorus_torusToBorel, (shapiro_A z).1]
  have hT4_0 : torusWedgeTerm (diagGL2 (tau4 z)) (matA z) (some 0) =
      wedgeUA (uA ((tau4 z).2, (tau4 z).1)) (uA ((uz z)⁻¹, -(u1z z)⁻¹)) := by
    unfold torusWedgeTerm
    have h1 : (diagGL2 (tau4 z))⁻¹ • (some (0 : K)) = some 0 := by rw [diagGL2_inv, diagGL2_smul_zero]
    have h2 : (diagGL2 (tau4 z) * matA z)⁻¹ • (some (0 : K)) = some 1 := by
      rw [mul_inv_rev, mul_smul, h1, matA_inv_smul_zero]
    rw [h1, h2, shapiroCocycle_diag_zero, borelToTorus_torusToBorel, (shapiro_A z).2]
  -- Expand everything in the 4-element basis `e0 = inL (uz z)`, `e1 = inL (u1z z)`, `e2 = inR (uz z)`, `e3 = inR (u1z z)`!
  rw [liftX2, map_neg, map_neg, map_neg, map_neg, liftYCore, liftYPont]
  simp only [map_add, map_sub, map_smul, map_rat_smul,
    wedgeAbChain_shapiroR_dh21_t21, hpont_eval,
    torusWedgeTerm_matS_none, torusWedgeTerm_matS_zero,
    torusWedgeTerm_matT_none, torusWedgeTerm_matT_zero,
    (torusWedgeTerm_tau5_matS z).1, (torusWedgeTerm_tau5_matS z).2,
    hT1_inf, hT1_0, hT2_inf, hT2_0, hT3_inf, hT3_0, hT4_inf, hT4_0]
  simp only [matC, ← diagGL2_one, hdiag_diff]
  -- Express every `uA` in terms of `inL (uz z)`, `inL (u1z z)`, `inR (uz z)`, `inR (u1z z)`!
  simp only [uA_mul, tau1, tau2, tau3, tau4, tau5, negIT, Prod.fst_mul, Prod.snd_mul,
    uA_torus_eq, inL_mul, inR_mul, inL_inv, inR_inv, inL_neg, inR_neg,
    inL_one, inR_one, add_zero, zero_add, sub_zero]
  -- Expand all `wedgeUA` into `TensorProduct`s and close by `module`!
  simp only [wedgeUA, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  module

end ExplicitLift

/-! ## Section 6: Surjectivity of `crMap`, Identification with `gtzMap K 1`, and `NaturalBlochSurjection` -/

section MainSurjectivity

variable {K : Type} [Field K]

/-- On `wedgeTerm z`, `mapW2A (diagAntiHom K)` produces `wedgeUA (inL (uz z) - inR (uz z)) (inL (u1z z) - inR (u1z z))`. -/
private lemma mapW2A_diagAntiHom_wedgeTerm (z : Punc K) :
    mapW2A (diagAntiHom K) (wedgeTerm z) =
      wedgeUA (inL (uz z) - inR (uz z)) (inL (u1z z) - inR (u1z z)) := by
  have hdiag : ∀ u : Kˣ, mapUA (diagAntiHom K) (uA u) = inL u - inR u := by
    intro u
    rw [mapUA_uA]
    change uA (u, u⁻¹) = inL u - inR u
    rw [uA_torus_eq, inR_inv, sub_eq_add_neg]
  have hpos : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 z.1 z.2.1) = uA (uz z) := rfl
  have hneg : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (1 - z.1) (sub_ne_zero.mpr z.2.2.symm)) =
      uA (u1z z) := rfl
  change mapW2A (diagAntiHom K)
      (uA (uz z) ⊗ₜ[ℚ] uA (u1z z) - uA (u1z z) ⊗ₜ[ℚ] uA (uz z)) =
    wedgeUA (inL (uz z) - inR (uz z)) (inL (u1z z) - inR (u1z z))
  simp only [mapW2A, map_sub, TensorProduct.map_tmul, hdiag, wedgeUA]

/-- **Main Surjectivity Theorem (Dupont–Sah)**:
For any characteristic-`0` field `K`, `crMap K : GH (GL (Rows 1) K) (-3) →ₗ[ℚ] BlochGroup K` is surjective! -/
theorem crMap_surjective (K : Type) [Field K] [CharZero K] :
    Function.Surjective (crMap K) := by
  intro β
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ β
  -- Linearly sum the explicit lift chains over c.1 : PreBloch K!
  let X0 : D03 K := Finsupp.linearCombination ℚ (liftX0 (K := K)) c.1
  let X1 : D12 K := Finsupp.linearCombination ℚ (liftX1 (K := K)) c.1
  let X2 : D21 K := Finsupp.linearCombination ℚ (liftX2 (K := K)) c.1
  have h01 : dh03 X0 = dv12 X1 := by
    dsimp only [X0, X1]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, dh03_liftX0]
  have h12 : dh12 X1 = -dv21 X2 := by
    dsimp only [X1, X2]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      map_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, ← smul_neg, dh12_liftX1]
  have hdv20 : dv20 (dh21 X2) = 0 := by
    rw [dv20_dh21]
    have h12' : dv21 X2 = -dh12 X1 := by rw [h12, neg_neg]
    rw [h12', map_neg, dh11_dh12, neg_zero]
  have hR_cyc : (Chains (Borel K)).Cycle (shapiroR (dh21 X2)) := by
    rw [Cx.cycle_iff (j := -1) (by decide), d_shapiroR, hdv20, map_zero]
  -- Compute wedgeAb (Torus K) of the Borel 2-cycle: it equals mapW2A (diagAntiHom K) (wedgeMap K c.1) = 0!
  have hwedge_zero :
      wedgeAb (Torus K) (GH.push (borelToTorus (K := K)) ((Chains (Borel K)).cl (shapiroR (dh21 X2)))) = 0 := by
    rw [GH.push, Hom.H_cl _ hR_cyc, wedgeAb_cl (hR_cyc.map _)]
    have hsum :
        wedgeAbChain (Torus K)
          ((MixedTate.KTheory.Stable.chainsMap (borelToTorus (K := K))).f (-2) (shapiroR (dh21 X2))) =
        mapW2A (diagAntiHom K) (wedgeMap K c.1) := by
      dsimp only [X2]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
      conv_rhs => rw [← Finsupp.sum_single c.1, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, map_smul, map_rat_smul, map_rat_smul, wedge_shapiroR_dh21_liftX2,
        ← mapW2A_diagAntiHom_wedgeTerm z]
      have hws : wedgeMap K (Finsupp.single z (c.1 z)) = c.1 z • wedgeTerm z := by
        simp [wedgeMap]
      rw [hws, map_smul]
    rw [hsum, LinearMap.mem_ker.mp c.2, map_zero]
  have hT_zero : GH.push (borelToTorus (K := K)) ((Chains (Borel K)).cl (shapiroR (dh21 X2))) = 0 :=
    wedgeAb_injective (Torus K) (by rw [hwedge_zero, map_zero])
  have hB_zero : (Chains (Borel K)).cl (shapiroR (dh21 X2)) = 0 :=
    borelToTorus_H2_injective (by rw [hT_zero, map_zero])
  -- Lift dh21 X2 to X3 ∈ D30 K via Shapiro lift!
  obtain ⟨X3, h23⟩ := shapiro_lift (dh21 X2) hdv20 hB_zero
  -- Evaluate via the 4-step Join identity!
  obtain ⟨hz, heval⟩ := doubleComplex_eval X0 X1 X2 X3 h01 h12 h23.symm
  refine ⟨mkCycle3 (eps3 X3) hz, ?_⟩
  apply blochGroupToPreBlochQ_injective K
  rw [blochGroupToPreBlochQ_crMap, heval]
  -- Check -ev03 X0 = blochGroupToPreBlochQ K (Submodule.Quotient.mk c)!
  dsimp only [X0]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← Finset.sum_neg_distrib]
  have hmk : blochGroupToPreBlochQ K (Submodule.Quotient.mk c) = (fiveTermPre K).mkQ c.1 := rfl
  rw [hmk]
  conv_rhs => rw [← Finsupp.sum_single c.1, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, ev03_liftX0, smul_neg, neg_neg]
  change c.1 z • (fiveTermPre K).mkQ (Finsupp.single z (1 : ℚ)) =
    (fiveTermPre K).mkQ (Finsupp.single z (c.1 z))
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-! ### Identification `crMap K = gtzMap K 1` -/

/-- The trivial `AcyclicSub G` containing every tuple. -/
private def topAcyclicSub (G : Type) [Group G] : AcyclicSub G where
  mem _ := True
  mul_right _ _ _ := trivial
  face _ _ _ := trivial
  nonempty0 := ⟨1, trivial⟩
  cone _ _ := ⟨1, fun _ _ => trivial⟩

/-- The identity `AcyclicLift4 (topAcyclicSub G)` sending `v ↦ Finsupp.single v 1`. -/
private noncomputable def idAcyclicLift4 (G : Type) [Group G] : AcyclicLift4 (topAcyclicSub G) where
  f0 v := Finsupp.single v 1
  f1 v := Finsupp.single v 1
  f2 v := Finsupp.single v 1
  f3 v := Finsupp.single v 1
  f4 v := Finsupp.single v 1
  sub0 _ := inSub_single _ trivial 1
  sub1 _ := inSub_single _ trivial 1
  sub2 _ := inSub_single _ trivial 1
  sub3 _ := inSub_single _ trivial 1
  sub4 _ := inSub_single _ trivial 1
  eq0 v g := (rawAct_single g v 1).symm
  eq1 v g := (rawAct_single g v 1).symm
  eq2 v g := (rawAct_single g v 1).symm
  eq3 v g := (rawAct_single g v 1).symm
  eq4 v g := (rawAct_single g v 1).symm
  aug0 v := by simp [rawAug]
  d1 v := rawD_single v 1
  d2 v := rawD_single v 1
  d3 v := rawD_single v 1
  d4 v := rawD_single v 1

/-- Embed any `AcyclicLift4 P` into `AcyclicLift4 (topAcyclicSub G)`. -/
private def liftToTop {G : Type} [Group G] {P : AcyclicSub G} (L : AcyclicLift4 P) :
    AcyclicLift4 (topAcyclicSub G) where
  f0 := L.f0
  f1 := L.f1
  f2 := L.f2
  f3 := L.f3
  f4 := L.f4
  sub0 _ _ _ := trivial
  sub1 _ _ _ := trivial
  sub2 _ _ _ := trivial
  sub3 _ _ _ := trivial
  sub4 _ _ _ := trivial
  eq0 := L.eq0
  eq1 := L.eq1
  eq2 := L.eq2
  eq3 := L.eq3
  eq4 := L.eq4
  aug0 := L.aug0
  d1 := L.d1
  d2 := L.d2
  d3 := L.d3
  d4 := L.d4

/-- Pointwise identity on generic `GL₂(K)` 4-tuples: conjugating by `w = [[0, 1], [1, 0]]`
identifies `gl2CrFun` with `gtzJ3` at `n = 2`! -/
private lemma gl2CrFun_conj_w_eq_gtzJ3 [CharZero K] (v : Fin 4 → GL2 K) (hv : IsGeneric v) :
    gl2CrFun (fun i => shapiroSec (some (0 : K)) * v i * shapiroSec (some (0 : K))) =
      Submodule.Quotient.mk (gtzJ3 (n := 2) (by decide) v) := by
  let w : GL2 K := shapiroSec (some (0 : K))
  have hw_inv : w⁻¹ = w := by
    apply inv_eq_of_mul_eq_one_left; apply gl2_ext; ext i j
    simp only [gl2Mat_mul, gl2Mat_one]
    fin_cases i <;> fin_cases j <;>
      simp [w, shapiroSec, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  -- Unique element α₀ of LatticeIdx 3 0:
  let α0 : LatticeIdx 3 (2 - 2) := ⟨fun _ => ⟨0, by decide⟩, by simp⟩
  have hα_uniq : ∀ α : LatticeIdx 3 (2 - 2), α = α0 := by
    intro α; apply Subtype.ext; funext i; apply Fin.ext
    have := (α.1 i).isLt; omega
  have hgtz_gen : gtzJ3 (n := 2) (by decide) (v : Fin 4 → GL (Fin 2) K) =
      ∑ α : LatticeIdx 3 (2 - 2), Finsupp.single (gtzCrossRatio (by decide) v hv α) (1 : ℚ) :=
    gtzJ3_of_generic (by decide) v hv
  rw [hgtz_gen]
  have hsum : ∑ α : LatticeIdx 3 (2 - 2), Finsupp.single (gtzCrossRatio (by decide) v hv α) (1 : ℚ) =
      Finsupp.single (gtzCrossRatio (by decide) v hv α0) (1 : ℚ) := by
    rw [Finset.sum_eq_single α0]
    · intro b _ hne; exact absurd (hα_uniq b) hne
    · intro h; exact absurd (Finset.mem_univ α0) h
  rw [hsum]
  -- Compute rowPtolemyDet at α0 for any i < j: it is det !![(v i) 0 0, (v i) 0 1; (v j) 0 0, (v j) 0 1]!
  have hα0_sum : ∑ m, (α0.1 m).val + 2 = 2 := by simp [α0]
  have hc_det : ∀ (i j : Fin 4) (hij : i < j),
      rowPtolemyDet (fun m => gl2Mat (v m))
        (fun m => (α0.1 m).val + unitIdx i m + unitIdx j m)
        (sum_add_two_unitIdx (fun m => (α0.1 m).val) hα0_sum i j) =
      gl2Mat (v i) 0 0 * gl2Mat (v j) 0 1 - gl2Mat (v i) 0 1 * gl2Mat (v j) 0 0 := by
    intro i j hij
    let t : Fin 4 → ℕ := fun m => (α0.1 m).val + unitIdx i m + unitIdx j m
    have ht : ∑ m, t m = 2 := sum_add_two_unitIdx (fun m => (α0.1 m).val) hα0_sum i j
    have hti : t i = 1 := by
      simp [t, α0, unitIdx, Fin.ne_of_lt hij]
    have htj : t j = 1 := by
      simp [t, α0, unitIdx, (Fin.ne_of_lt hij).symm]
    have hto : ∀ m : Fin 4, m ≠ i → m ≠ j → t m = 0 := by
      intro m hmi hmj; simp [t, α0, unitIdx, hmi, hmj]
    -- Show sigmaFinEquiv t ht maps ⟨i, 0⟩ ↦ 0 and ⟨j, 0⟩ ↦ 1!
    have he0 : sigmaFinEquiv t ht ⟨i, ⟨0, by omega⟩⟩ = 0 := by
      apply Fin.ext
      change (Finset.univ.filter (fun m : Fin 4 => m < i)).sum t + 0 = 0
      rw [add_zero]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmlt : m < i := (Finset.mem_filter.mp hm).2
      exact hto m (Fin.ne_of_lt hmlt) (Fin.ne_of_lt (lt_trans hmlt hij))
    have he1 : sigmaFinEquiv t ht ⟨j, ⟨0, by omega⟩⟩ = 1 := by
      apply Fin.ext
      change (Finset.univ.filter (fun m : Fin 4 => m < j)).sum t + 0 = 1
      rw [add_zero, Finset.sum_eq_single i]
      · exact hti
      · intro m hm hmi
        have hmlt : m < j := (Finset.mem_filter.mp hm).2
        exact hto m hmi (Fin.ne_of_lt hmlt)
      · intro hi
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩) hi
    have hs0 : (sigmaFinEquiv t ht).symm 0 = ⟨i, ⟨0, by omega⟩⟩ :=
      (sigmaFinEquiv t ht).symm_apply_eq.mpr he0.symm
    have hs1 : (sigmaFinEquiv t ht).symm 1 = ⟨j, ⟨0, by omega⟩⟩ :=
      (sigmaFinEquiv t ht).symm_apply_eq.mpr he1.symm
    rw [rowPtolemyDet, Matrix.det_fin_two]
    have h00 := rowPtolemyMatrix_apply_of_symm (fun m => gl2Mat (v m)) t ht 0 0 _ hs0
    have h01 := rowPtolemyMatrix_apply_of_symm (fun m => gl2Mat (v m)) t ht 0 1 _ hs0
    have h10 := rowPtolemyMatrix_apply_of_symm (fun m => gl2Mat (v m)) t ht 1 0 _ hs1
    have h11 := rowPtolemyMatrix_apply_of_symm (fun m => gl2Mat (v m)) t ht 1 1 _ hs1
    rw [h00, h01, h10, h11]; rfl
  -- Compute (w * v i * w)⁻¹ • none = p1Proj ![gl2Mat (v i) 0 0, -gl2Mat (v i) 0 1]!
  let u (i : Fin 4) : Fin 2 → K := ![gl2Mat (v i) 0 0, -gl2Mat (v i) 0 1]
  have hu_ne : ∀ i : Fin 4, u i ≠ 0 := by
    intro i h0
    have h00 : gl2Mat (v i) 0 0 = 0 := congrFun h0 0
    have h01 : gl2Mat (v i) 0 1 = 0 := neg_eq_zero.mp (congrFun h0 1)
    have hdet : (gl2Mat (v i)).det ≠ 0 := (v i).det_ne_zero
    rw [Matrix.det_fin_two, h00, h01] at hdet; simp at hdet
  have hp_eq : ∀ i : Fin 4, (w * v i * w)⁻¹ • (none : P1 K) = p1Proj (u i) := by
    intro i
    change p1Proj (gl2Mat (w * v i * w)⁻¹ *ᵥ p1Vec (none : P1 K)) = p1Proj (u i)
    have hdet : (gl2Mat (v i)).det ≠ 0 := (v i).det_ne_zero
    have hdet' : gl2Mat (v i) 0 0 * gl2Mat (v i) 1 1 - gl2Mat (v i) 0 1 * gl2Mat (v i) 1 0 ≠ 0 := by
      rwa [Matrix.det_fin_two] at hdet
    have hvec : gl2Mat (w * v i * w)⁻¹ *ᵥ p1Vec (none : P1 K) = (gl2Mat (v i)).det⁻¹ • u i := by
      have hinv : gl2Mat (v i)⁻¹ = (gl2Mat (v i)).det⁻¹ • !![gl2Mat (v i) 1 1, -gl2Mat (v i) 0 1;
          -gl2Mat (v i) 1 0, gl2Mat (v i) 0 0] := by
        have hleft : gl2Mat (v i)⁻¹ * gl2Mat (v i) = 1 := (v i).inv_val
        have hmul' : gl2Mat (v i) * ((gl2Mat (v i)).det⁻¹ • !![gl2Mat (v i) 1 1, -gl2Mat (v i) 0 1;
            -gl2Mat (v i) 1 0, gl2Mat (v i) 0 0]) = 1 := by
          ext r c; fin_cases r <;> fin_cases c
          · rw [Matrix.mul_apply, Fin.sum_univ_two]
            change gl2Mat (v i) 0 0 * ((gl2Mat (v i)).det⁻¹ * gl2Mat (v i) 1 1) +
              gl2Mat (v i) 0 1 * ((gl2Mat (v i)).det⁻¹ * -gl2Mat (v i) 1 0) = 1
            rw [Matrix.det_fin_two]; field_simp [hdet']; ring
          · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring
          · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring
          · rw [Matrix.mul_apply, Fin.sum_univ_two]
            change gl2Mat (v i) 1 0 * ((gl2Mat (v i)).det⁻¹ * -gl2Mat (v i) 0 1) +
              gl2Mat (v i) 1 1 * ((gl2Mat (v i)).det⁻¹ * gl2Mat (v i) 0 0) = 1
            have h1 : (gl2Mat (v i)).det⁻¹ * (gl2Mat (v i) 0 0 * gl2Mat (v i) 1 1 -
                gl2Mat (v i) 0 1 * gl2Mat (v i) 1 0) = 1 := by
              rw [Matrix.det_fin_two]; exact inv_mul_cancel₀ hdet'
            rw [← h1]; ring
        calc gl2Mat (v i)⁻¹ = gl2Mat (v i)⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = gl2Mat (v i)⁻¹ * (gl2Mat (v i) * ((gl2Mat (v i)).det⁻¹ •
                !![gl2Mat (v i) 1 1, -gl2Mat (v i) 0 1; -gl2Mat (v i) 1 0, gl2Mat (v i) 0 0])) := by
                  rw [hmul']
          _ = (gl2Mat (v i)⁻¹ * gl2Mat (v i)) * _ := (Matrix.mul_assoc _ _ _).symm
          _ = _ := by rw [hleft, Matrix.one_mul]
      have hwinv : (w * v i * w)⁻¹ = w * (v i)⁻¹ * w := by
        rw [mul_inv_rev, mul_inv_rev, hw_inv, mul_assoc]
      rw [hwinv, gl2Mat_mul, gl2Mat_mul, hinv]
      ext r; fin_cases r <;>
        simp [w, shapiroSec, gl2Mat_mkGL2, u, p1Vec, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Fin.sum_univ_two]
    rw [hvec, p1Proj_smul (inv_ne_zero hdet)]
  -- Show det2 (u i) (u j) = -(rowPtolemyDet i j) for all i < j, hence injective!
  have hdet_u : ∀ (i j : Fin 4) (hij : i < j),
      det2 (u i) (u j) = -rowPtolemyDet (fun m => gl2Mat (v m))
        (fun m => (α0.1 m).val + unitIdx i m + unitIdx j m)
        (sum_add_two_unitIdx (fun m => (α0.1 m).val) hα0_sum i j) := by
    intro i j hij
    rw [hc_det i j hij]
    simp [det2, u]; ring
  have hdet_u_ne : ∀ i j : Fin 4, i ≠ j → det2 (u i) (u j) ≠ 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [hdet_u i j hlt]; exact neg_ne_zero.mpr (hv _ _)
    · have hsw : det2 (u i) (u j) = -det2 (u j) (u i) := by simp [det2]; ring
      rw [hsw, hdet_u j i hgt, neg_neg]; exact hv _ _
  have hinj : Function.Injective (fun i : Fin 4 => (w * v i * w)⁻¹ • (none : P1 K)) := by
    intro i j hij
    by_contra hne
    dsimp only at hij
    rw [hp_eq i, hp_eq j] at hij
    exact hdet_u_ne i j hne ((det2_eq_zero_iff_p1Proj_eq (hu_ne i) (hu_ne j)).mpr hij)
  -- Now evaluate gl2CrFun = p1Cr = preBlochMk (p1CrossRatio ...) and match gtzCrossRatio!
  unfold gl2CrFun p1Cr
  rw [dite_eq_left hinj]
  change preBlochMk _ = preBlochMk (gtzCrossRatio (by decide) v hv α0)
  congr 1
  apply Subtype.ext
  change (det2 (p1Vec ((w * v 0 * w)⁻¹ • none)) (p1Vec ((w * v 3 * w)⁻¹ • none)) *
          det2 (p1Vec ((w * v 1 * w)⁻¹ • none)) (p1Vec ((w * v 2 * w)⁻¹ • none))) /
         (det2 (p1Vec ((w * v 0 * w)⁻¹ • none)) (p1Vec ((w * v 2 * w)⁻¹ • none)) *
          det2 (p1Vec ((w * v 1 * w)⁻¹ • none)) (p1Vec ((w * v 3 * w)⁻¹ • none))) =
    (rowPtolemyDet (fun m => gl2Mat (v m)) _ _ * rowPtolemyDet (fun m => gl2Mat (v m)) _ _) /
    (rowPtolemyDet (fun m => gl2Mat (v m)) _ _ * rowPtolemyDet (fun m => gl2Mat (v m)) _ _)
  -- Rewrite each p1Vec (p1Proj (u i)) = c_i • u i with c_i ≠ 0, so the scalars cancel!
  have hscale : ∀ i : Fin 4, ∃ c : K, c ≠ 0 ∧ p1Vec ((w * v i * w)⁻¹ • (none : P1 K)) = c • u i := by
    intro i; rw [hp_eq i]
    by_cases h1 : u i 1 = 0
    · have h0 : u i 0 ≠ 0 := by
        intro h0; exact hu_ne i (by ext r; fin_cases r <;> assumption)
      refine ⟨(u i 0)⁻¹, inv_ne_zero h0, ?_⟩
      unfold p1Proj; rw [ite_eq_left h1]
      ext r; fin_cases r <;> simp [p1Vec, h0, h1]
    · refine ⟨(u i 1)⁻¹, inv_ne_zero h1, ?_⟩
      unfold p1Proj; rw [ite_eq_right h1]
      ext r; fin_cases r <;> simp [p1Vec, h1, div_eq_inv_mul]
  obtain ⟨c0, hc0, h0⟩ := hscale 0
  obtain ⟨c1, hc1, h1⟩ := hscale 1
  obtain ⟨c2, hc2, h2⟩ := hscale 2
  obtain ⟨c3, hc3, h3⟩ := hscale 3
  simp only [h0, h1, h2, h3, det2_smul_left, det2_smul_right,
    hdet_u 0 3 (by decide), hdet_u 1 2 (by decide), hdet_u 0 2 (by decide), hdet_u 1 3 (by decide)]
  have h02 : rowPtolemyDet (fun m => gl2Mat (v m)) (fun m => (α0.1 m).val + unitIdx 0 m + unitIdx 2 m)
      (sum_add_two_unitIdx (fun m => (α0.1 m).val) hα0_sum 0 2) ≠ 0 := hv _ _
  have h13 : rowPtolemyDet (fun m => gl2Mat (v m)) (fun m => (α0.1 m).val + unitIdx 1 m + unitIdx 3 m)
      (sum_add_two_unitIdx (fun m => (α0.1 m).val) hα0_sum 1 3) ≠ 0 := hv _ _
  field_simp [hc0, hc1, hc2, hc3, h02, h13]

/-- **Identification Theorem**:
For any characteristic-`0` field `K`, our `crMap K` is **identically equal** to Stream C1's `gtzMap K 1`! -/
theorem crMap_eq_gtzMap_one (K : Type) [Field K] [CharZero K] :
    crMap K = gtzMap K 1 := by
  let w : GL2 K := shapiroSec (some (0 : K))
  let φw : GL2 K →* GL2 K := MulAut.conj w
  have hw_inv : w⁻¹ = w := by
    apply inv_eq_of_mul_eq_one_left; apply gl2_ext; ext i j
    simp only [gl2Mat_mul, gl2Mat_one]
    fin_cases i <;> fin_cases j <;>
      simp [w, shapiroSec, gl2Mat_mkGL2, Matrix.mul_apply, Fin.sum_univ_two]
  have hφw_apply : ∀ g : GL2 K, φw g = w * g * w := fun g => by
    change w * g * w⁻¹ = w * g * w; rw [hw_inv]
  let L := Classical.choice (exists_acyclicLift4 (cgenSub K 2))
  -- Homotopy between L and id inside topAcyclicSub (GL2 K)!
  obtain ⟨h2, h3, _, _, eh2, dh3⟩ :=
    acyclicLift4_homotopy (topAcyclicSub (GL2 K)) (liftToTop L) (idAcyclicLift4 (GL2 K))
  -- Define the conjugated everywhere-defined 3-cocycle cw v = gl2CrFun (φw ∘ v)!
  let cw : (Fin 4 → GL2 K) → PreBlochQ K := fun v => gl2CrFun (fun i => φw (v i))
  have hcw_inv : ∀ v g, cw (fun i => v i * g) = cw v := fun v g => by
    dsimp only [cw]; simp only [map_mul]; exact gl2CrFun_mul (fun i => φw (v i)) (φw g)
  have hcw_coc : ∀ v : Fin 5 → GL2 K,
      cw (v ∘ (0 : Fin 5).succAbove) - cw (v ∘ (1 : Fin 5).succAbove) +
        cw (v ∘ (2 : Fin 5).succAbove) - cw (v ∘ (3 : Fin 5).succAbove) +
        cw (v ∘ (4 : Fin 5).succAbove) = 0 := fun v => gl2CrFun_cocycle (fun i => φw (v i))
  let evalCw : RawChain (GL2 K) 3 →ₗ[ℚ] PreBlochQ K := Finsupp.linearCombination ℚ cw
  have hevalCw_act : ∀ (c : RawChain (GL2 K) 3) (g : GL2 K), evalCw (rawAct g c) = evalCw c := by
    intro c g
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [rawAct_single]; simp [evalCw, hcw_inv]
  have hevalCw_rawD : ∀ c : RawChain (GL2 K) 4, evalCw (rawD c) = 0 := by
    intro c
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [rawD_single, map_sum]
    simp_rw [map_smul]
    rw [Fin.sum_univ_five]
    have s0 : Cx.sign (0 : Fin 5).val = 1 := by decide
    have s1 : Cx.sign (1 : Fin 5).val = -1 := by decide
    have s2 : Cx.sign (2 : Fin 5).val = 1 := by decide
    have s3 : Cx.sign (3 : Fin 5).val = -1 := by decide
    have s4 : Cx.sign (4 : Fin 5).val = 1 := by decide
    simp only [evalCw, Finsupp.linearCombination_single, s0, s1, s2, s3, s4,
      Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    have hc := congrArg (fun x : PreBlochQ K => c v • x) (hcw_coc v)
    simp only [smul_zero, smul_sub, smul_add] at hc
    rw [← hc]
    abel
  let cH : (Fin 3 → GL2 K) → PreBlochQ K := fun v => evalCw (h2 v)
  have hcH_inv : ∀ v g, cH (fun i => v i * g) = cH v := fun v g => by
    dsimp only [cH]; rw [eh2, hevalCw_act]
  let cL : (Fin 4 → GL2 K) → PreBlochQ K := fun v => evalCw (L.f3 v)
  have hcL_inv : ∀ v g, cL (fun i => v i * g) = cL v := fun v g => by
    dsimp only [cL]
    have hL : L.f3 (fun i => v i * g) = rawAct g (L.f3 v) := L.eq3 v g
    rw [hL]; exact hevalCw_act (L.f3 v) g
  -- On any 3-chain z, evalChain3 cL z - evalChain3 cw z = evalChain2 cH (d z)!
  have hchain_diff : ∀ z : (Chains (GL2 K)).E (-3),
      evalChain3 cL z - evalChain3 cw z =
        evalChain2 cH ((Chains (GL2 K)).d (by decide : (-3 : ℤ) + 1 = -2) z) := by
    intro z
    induction z using Tuple.induction with
    | zero => simp
    | add a b ha hb => simp only [map_add, ← ha, ← hb]; abel
    | single n hn v q =>
      obtain rfl : n = 3 := by omega
      change evalChain3 cL (barTuple3 v q) - evalChain3 cw (barTuple3 v q) =
        evalChain2 cH ((Chains (GL2 K)).d (by decide : (-3 : ℤ) + 1 = -2) (barTuple3 v q))
      rw [evalChain3_barTuple3 cL hcL_inv, evalChain3_barTuple3 cw hcw_inv, d_barTuple3,
        map_sub, map_add, map_sub, evalChain2_barTuple2 cH hcH_inv, evalChain2_barTuple2 cH hcH_inv,
        evalChain2_barTuple2 cH hcH_inv, evalChain2_barTuple2 cH hcH_inv, ← smul_sub]
      rw [← smul_sub, ← smul_add, ← smul_sub]
      congr 1
      have hd := congrArg evalCw (dh3 v)
      simp only [liftToTop, idAcyclicLift4, map_sub, map_add, map_smul, hevalCw_rawD,
        zero_add, Fin.sum_univ_four] at hd
      have s0 : Cx.sign (0 : Fin 4).val = 1 := by decide
      have s1 : Cx.sign (1 : Fin 4).val = -1 := by decide
      have s2 : Cx.sign (2 : Fin 4).val = 1 := by decide
      have s3 : Cx.sign (3 : Fin 4).val = -1 := by decide
      simp only [s0, s1, s2, s3, Int.cast_one, Int.cast_neg, one_smul, neg_smul] at hd
      have hsingle : evalCw (Finsupp.single v 1) = cw v := by simp [evalCw]
      rw [hsingle] at hd
      change evalCw (L.f3 v) - cw v =
        evalCw (h2 (v ∘ (0 : Fin 4).succAbove)) - evalCw (h2 (v ∘ (1 : Fin 4).succAbove)) +
        evalCw (h2 (v ∘ (2 : Fin 4).succAbove)) - evalCw (h2 (v ∘ (3 : Fin 4).succAbove))
      rw [hd]; abel
  -- Now compare crMap K and gtzMap K 1 on every x : GH (GL2 K) (-3)!
  ext x
  apply blochGroupToPreBlochQ_injective K
  have hx_conj : GH.push φw x = x := congrFun (congrArg DFunLike.coe (gh_push_conj w)) x
  obtain ⟨z, hz, rfl⟩ := cl_surj x
  have hz' : (Chains (GL2 K)).d (i := -3) (j := -2) (by decide) z = 0 :=
    (Cx.cycle_iff (X := Chains (GL2 K)) (i := -3) (j := -2) (by decide) z).mp hz
  -- RHS: gtzMap K 1 = evalBlochWithLift (gtzBlochCocycle K 2 _) L
  have hgtz : blochGroupToPreBlochQ K (gtzMap K 1 (mkCycle3 z hz')) =
      evalChain3 cL z := by
    have hgtz_eq : gtzMap K 1 = evalBlochOn (gtzBlochCocycle K 2 (by decide)) := by
      unfold gtzMap gtzMapN
      exact dite_eq_left (by decide : 2 ≤ size 1)
    rw [hgtz_eq, evalBlochOn_eq_withLift _ L]
    have hwl : blochGroupToPreBlochQ K
        (evalBlochWithLift (gtzBlochCocycle K 2 (by decide)) L (mkCycle3 z hz')) =
        (fiveTermPre K).mkQ
          (evalChain3 (fun v => Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) (L.f3 v)) z) :=
      evalBlochWithLift_mkCycle3 (gtzBlochCocycle K 2 (by decide)) L z hz'
    have hinv1 : ∀ (v : Fin 4 → GL (Fin 2) K) (g : GL (Fin 2) K),
        Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) (L.f3 (fun i => v i * g)) =
        Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) (L.f3 v) := fun v g => by
      rw [L.eq3 v g, ← Finsupp.sum_single (L.f3 v), Finsupp.sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [rawAct_single]
      simp only [Finsupp.linearCombination_single, gtzJ3_mul_right (by decide) u g (L.sub3 v u hu)]
    have hcL_eq : ∀ u : (Chains (GL (Fin 2) K)).E (-3),
        (fiveTermPre K).mkQ
          (evalChain3 (fun v => Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) (L.f3 v)) u) =
        evalChain3 cL u := by
      intro u
      induction u using Tuple.induction with
      | zero =>
        change (fiveTermPre K).mkQ (evalChain3 _ 0) = evalChain3 cL 0
        rw [map_zero, map_zero, map_zero]
      | add a b ha hb =>
        have h1 : evalChain3 (fun v => Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) (L.f3 v)) (a + b) =
            evalChain3 (fun v => Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) (L.f3 v)) a +
            evalChain3 (fun v => Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) (L.f3 v)) b :=
          map_add _ a b
        have h2 : evalChain3 cL (a + b) = evalChain3 cL a + evalChain3 cL b := map_add _ a b
        rw [h1, map_add, h2, ha, hb]
      | single n hn v q =>
        obtain rfl : n = 3 := by omega
        have he1 : evalChain3 (fun v => Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) (L.f3 v))
            (barTuple3 v q) = q • Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) (L.f3 v) :=
          evalChain3_barTuple3 _ hinv1 v q
        have he2 : evalChain3 cL (barTuple3 v q) = q • cL v :=
          evalChain3_barTuple3 cL hcL_inv v q
        change (fiveTermPre K).mkQ (evalChain3 _ (barTuple3 v q)) = evalChain3 cL (barTuple3 v q)
        rw [he1, he2, map_smul]
        congr 1
        dsimp only [cL, evalCw]
        have hrhs : (Finsupp.linearCombination ℚ cw) (L.f3 v) =
            Finsupp.sum (L.f3 v) fun u a => a • cw u :=
          Finsupp.linearCombination_apply ℚ (L.f3 v)
        rw [Finsupp.linearCombination_apply, hrhs, Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [map_smul]
        congr 1
        let u' : Fin 4 → GL2 K := u
        have hgen : IsGeneric u' := L.sub3 v u hu
        have hcw_u : cw u' = gl2CrFun (fun i => w * u' i * w) := by
          dsimp only [cw]; congr 1; funext i; exact hφw_apply (u' i)
        change (fiveTermPre K).mkQ (gtzJ3 (n := 2) (by decide) u') = cw u'
        rw [hcw_u]
        exact (gl2CrFun_conj_w_eq_gtzJ3 u' hgen).symm
    exact hwl.trans (hcL_eq z)
  -- LHS: crMap K (mkCycle3 z hz') = crMap K (GH.push φw (mkCycle3 z hz')) = evalChain3 cw z!
  have hcr : blochGroupToPreBlochQ K (crMap K (mkCycle3 z hz')) = evalChain3 cw z := by
    have h1 : crMap K (mkCycle3 z hz') = crMap K (GH.push φw (mkCycle3 z hz')) := by
      change crMap K ((Chains (GL2 K)).cl z) = crMap K (GH.push φw ((Chains (GL2 K)).cl z))
      rw [hx_conj]
    rw [h1, blochGroupToPreBlochQ_crMap]
    have hpush : GH.push φw (mkCycle3 z hz') =
        mkCycle3 ((MixedTate.KTheory.Stable.chainsMap φw).f (-3) z) (hz.map _) :=
      Hom.H_cl _ hz
    rw [hpush]
    have hgl : gl2CrPre K (mkCycle3 ((MixedTate.KTheory.Stable.chainsMap φw).f (-3) z) (hz.map _)) =
        evalChain3 (gl2CrFun (K := K)) ((MixedTate.KTheory.Stable.chainsMap φw).f (-3) z) :=
      evalCocycle3_mkCycle3 (gl2CrFun (K := K)) gl2CrFun_mul gl2CrFun_cocycle _ _
    rw [hgl]
    clear hz hz' h1 hpush hgl hx_conj hgtz
    induction z using Tuple.induction with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single n hn v q =>
      obtain rfl : n = 3 := by omega
      change evalChain3 (gl2CrFun (K := K)) ((MixedTate.KTheory.Stable.chainsMap φw).f (-3) (barTuple3 v q)) =
        evalChain3 cw (barTuple3 v q)
      rw [barTuple3, Tuple.map_single]
      change evalChain3 (gl2CrFun (K := K)) (barTuple3 (φw ∘ v) q) = evalChain3 cw (barTuple3 v q)
      rw [evalChain3_barTuple3 _ gl2CrFun_mul, evalChain3_barTuple3 cw hcw_inv]; rfl
  have hmk : (Chains (GL2 K)).cl z = mkCycle3 z hz' := rfl
  rw [hmk, hcr, hgtz]
  have hdiff := hchain_diff z
  rw [hz', map_zero] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

/-- **Surjectivity of Stream C1's `gtzMap K 1`**:
For every characteristic-`0` field `K`, `gtzMap K 1 : GH (GL (Rows 1) K) (-3) →ₗ[ℚ] BlochGroup K` is surjective! -/
theorem gtzMap_one_surjective (K : Type) [Field K] [CharZero K] :
    Function.Surjective (gtzMap K 1) := by
  rw [← crMap_eq_gtzMap_one K]
  exact crMap_surjective K

/-- **Final Surge Contract (`NaturalBlochSurjection`)**:
The GTZ stable cross-ratio family `gtzLimit K : Limit3 K →ₗ[ℚ] BlochGroup K` is a natural
`ℚ`-linear surjection for every number field `K`! -/
theorem naturalBlochSurjection : NaturalBlochSurjection := by
  refine ⟨⟨fun K _ _ => gtzLimit K, ?_, ?_⟩⟩
  · intro K _ _ β
    obtain ⟨x, hx⟩ := gtzMap_one_surjective K β
    exact ⟨stageGL3 K 1 x, by rw [gtzLimit_stage1, hx]⟩
  · intro F _ _ E _ _ f x
    exact gtzLimit_natural f x

end MainSurjectivity

end Ramakrishnan.BorelSurge
