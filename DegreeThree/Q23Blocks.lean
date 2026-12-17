module

public import DegreeThree.Q23Rogers
public import DegreeThree.Q23Transport

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate
open Matrix
open scoped ComplexConjugate

namespace Q23

attribute [local instance] FreeLine.assembled HComparisonTheorem.assembled


abbrev V := Fin 3 → ℂ
abbrev J := (Ix ⊕ Ix) ⊕ Ix
abbrev B := J → ℂ
def pos : Fin 3 → Ix → J :=
  ![fun w => .inl (.inl w), fun w => .inl (.inr w), fun w => .inr w]

def row (w : Ix) (v : B) : V := fun i => v (pos i w)
abbrev topRow (v : B) := row nilW v
abbrev u (v : B) := row (oneW false) v
abbrev h (v : B) := row (oneW true) v

def M (x : V) : V := ![x 0 - x 2, (x 1 - x 2)/2, (x 0 - x 1 + x 2)/2]
def weight (x : V) : ℂ := -x 0 + 2 * x 1 + 2 * x 2
def lastRow (v : B) : ℂ := (weight (row (twoW true false) v) -
                              weight (row (twoW false true) v))/2

lemma M_add (x y : V) : M (x+y) = M x + M y := by
  funext i; fin_cases i <;> simp [M] <;> ring

lemma M_smul (c : ℂ) (x : V) : M (c • x) = c • M x := by
  funext i; fin_cases i <;> simp [M] <;> ring

lemma symmetry (x y : V) : weight (M x * y) = weight (x * M y) := by
  simp [weight, M]; ring

lemma row_add (w : Ix) (v w' : B) : row w (v+w') = row w v + row w w' := rfl
lemma row_smul (w : Ix) (c : ℂ) (v : B) : row w (c • v) = c • row w v := rfl
lemma row_twist (w : Ix) (σ : GalC) (v : B) : row w (twist σ v) = twist σ (row w v) := rfl

lemma last_add (v w : B) : lastRow (v+w) = lastRow v + lastRow w := by
  simp only [lastRow, weight, row_add, Pi.add_apply]; ring
lemma last_smul (c : ℂ) (v : B) : lastRow (c • v) = c * lastRow v := by
  simp only [lastRow, weight, row_smul, Pi.smul_apply, smul_eq_mul]; ring
lemma last_twist (σ : GalC) (v : B) : lastRow (twist σ v) = σ (lastRow v) := by
  simp [lastRow, weight, row_twist, map_ofNat]
lemma M_twist (σ : GalC) (x : V) : M (twist σ x) = twist σ (M x) := by
  funext i; fin_cases i <;> simp [M, map_ofNat]

/-- The subspace is independent of the endpoint triple. -/
def D : Submodule ℂ B where
  carrier := {v | (∀ i, topRow v i = topRow v 0) ∧ h v = M (u v) ∧ lastRow v = 0}
  zero_mem' := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [M, h, u, row]
    · simp [lastRow, weight, row]
  add_mem' := by
    rintro v w ⟨ha,hb,hc⟩ ⟨ha',hb',hc'⟩
    refine ⟨fun i => congrArg₂ (· + ·) (ha i) (ha' i), ?_, ?_⟩
    · exact (congrArg₂ (· + ·) hb hb').trans (M_add (u v) (u w)).symm
    · rw [last_add,hc,hc',add_zero]
  smul_mem' := by
    rintro c v ⟨ha,hb,hc⟩
    refine ⟨fun i => congrArg (c * ·) (ha i), ?_, ?_⟩
    · exact (congrArg (c • ·) hb).trans (M_smul c (u v)).symm
    · rw [last_smul,hc,mul_zero]

lemma D_rat : DefinedOver ℚ (SetLike.coe D) := by
  rintro σ _ v ⟨ha,hb,hc⟩
  refine ⟨fun i => congrArg σ (ha i), ?_, ?_⟩
  · exact (congrArg (twist σ) hb).trans (M_twist σ (u v)).symm
  · rw [last_twist,hc,map_zero]

def blocks (z : V) (hz : ∀ i, Good (z i)) : TMatrix J :=
  ((P (z 0) (hz 0)).sum (P (z 1) (hz 1))).sum (P (z 2) (hz 2))

variable {z : V} (hz : ∀ i, Good (z i))

lemma deg_pos (w : Ix) (i : Fin 3) : (blocks z hz).deg (pos i w) = w.val.length := by
  fin_cases i <;> rfl

lemma grade_row (w : Ix) (c : ℂˣ) (v : B) :
    row w ((gradeUnit (blocks z hz).deg c).val *ᵥ v) =
      ((c : ℂ)^w.val.length) • row w v := by
  funext i
  simp [row, gradeUnit_val, mulVec_diagonal, deg_pos]

lemma D_grade (c : ℂˣ) : MatStable (gradeUnit (blocks z hz).deg c).val D := by
  rintro v ⟨ha,hb,hc⟩
  refine ⟨fun i => ?_, ?_, ?_⟩
  · unfold topRow
    rw [grade_row, Pi.smul_apply, Pi.smul_apply, show row nilW v i = row nilW v 0 from ha i]
  · unfold h u at *
    rw [grade_row, grade_row, M_smul, hb]
    rfl
  · unfold lastRow at *
    rw [grade_row, grade_row]
    have aux (x : V) (a : ℂ) : weight (a • x) = a * weight x := by
      simp [weight]; ring
    rw [aux, aux]
    change ((c : ℂ)^2 * _ - (c : ℂ)^2 * _) / 2 = 0
    rw [← mul_sub, mul_div_assoc, hc, mul_zero]

lemma blocks_conjugate (σ : GalC) (ha : ∀ i, z i ∈ qbar)
    (ht : ∀ i, Good (σ (z i))) :
    HConjugate σ (blocks z hz).toSys (blocks (σ ∘ z) ht).toSys := by
  simp only [blocks, TMatrix.sum_toSys]
  exact ((path_conjugate σ _ (ha 0) (hz 0) (ht 0)).sum
    (path_conjugate σ _ (ha 1) (hz 1) (ht 1))).sum (path_conjugate σ _ (ha 2) (hz 2) (ht 2))

lemma blocks_apply (i : Fin 3) (v : B) (w : Ix) :
    row w ((blocks z hz).P.val *ᵥ v) i =
      ((P (z i) (hz i)).P.val *ᵥ (v ∘ pos i)) w := by
  fin_cases i <;> simp [blocks, row, pos, TMatrix.sum_P, glSum_val, fromBlocks_mulVec,
    Function.comp_def]

end Q23
