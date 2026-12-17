module

public import DegreeThree.Q23Blocks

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


local notation "τ" => tatePeriod

def X (z : V) : V := fun i => Complex.log (z i)
def Y (z : V) : V := fun i => Complex.log (1-z i)
def F (z : V) : ℂ := weight (rogers ∘ z)
def cross (z : V) (v : B) : ℂ := weight (Y z * u v) - weight (X z * h v)

variable {z : V} (hz : ∀ i, Good (z i))

lemma top_image (v : B) : topRow ((blocks z hz).P.val *ᵥ v) = topRow v := by
  funext i
  rw [topRow, blocks_apply, P, row_zero]
  rfl

lemma mid_image (v : B) (a : ℂ) (ha : ∀ i, topRow v i = a) :
    u ((blocks z hz).P.val *ᵥ v) = a • X z + τ • u v ∧
    h ((blocks z hz).P.val *ᵥ v) = a • Y z + τ • h v := by
  constructor
  · funext i
    rw [u, blocks_apply, P, row_one, path_zero (hz i)]
    change topRow v i * X z i + τ * u v i = a * X z i + τ * u v i
    rw [ha]
  · funext i
    rw [h, blocks_apply, P, row_one, path_one (hz i)]
    change topRow v i * Y z i + τ * h v i = a * Y z i + τ * h v i
    rw [ha]

lemma alt_image (v : B) (a : ℂ) (ha : ∀ i, topRow v i = a) (i : Fin 3) :
    (row (twoW true false) ((blocks z hz).P.val *ᵥ v) i - row (twoW false true) ((blocks z hz).P.val *ᵥ v) i)/2 =
    a * rogers (z i) + τ/2 * (Y z i * u v i - X z i * h v i) +
      τ^2 * ((row (twoW true false) v i - row (twoW false true) v i)/2) := by
  rw [blocks_apply, blocks_apply, P, row_two, row_two, path_one (hz i),
    path_zero (hz i), ← rogers_eq (hz i)]
  have he : (v ∘ pos i) nilW = a := ha i
  rw [he]
  simp only [X, Y, u, h, row, Function.comp_apply]
  ring

lemma last_image (v : B) (a : ℂ) (ha : ∀ i, topRow v i = a) :
    lastRow ((blocks z hz).P.val *ᵥ v) = a * F z + τ/2 * cross z v + τ^2 * lastRow v := by
  simp only [lastRow, F, cross, weight, Function.comp_apply, Pi.mul_apply]
  linear_combination -(alt_image hz v a ha 0) + 2 * alt_image hz v a ha 1 +
    2 * alt_image hz v a ha 2

lemma criterion (v : B) :
    v ∈ pre (blocks z hz) D ↔
      (∀ i, topRow v i = topRow v 0) ∧
      topRow v 0 • Y z + τ • h v = M (topRow v 0 • X z + τ • u v) ∧
      topRow v 0 * F z + τ/2 * cross z v + τ^2 * lastRow v = 0 := by
  rw [mem_pre]
  change ((∀ i, topRow ((blocks z hz).P.val *ᵥ v) i = topRow ((blocks z hz).P.val *ᵥ v) 0) ∧
    h ((blocks z hz).P.val *ᵥ v) = M (u ((blocks z hz).P.val *ᵥ v)) ∧ lastRow ((blocks z hz).P.val *ᵥ v) = 0) ↔ _
  rw [top_image]
  exact and_congr_right (fun ha => by
    obtain ⟨hu,hh⟩ := mid_image hz v _ ha
    rw [hu,hh,last_image hz v _ ha])

lemma source_criterion (v : B) (q : ℚ) (hy : Y z = M (X z)) (hf : F z = τ^2 * (q:ℂ)) :
    v ∈ pre (blocks z hz) D ↔
      (∀ i, topRow v i = topRow v 0) ∧ h v = M (u v) ∧
      topRow v 0 * (q:ℂ) + lastRow v = 0 := by
  rw [criterion, hy, M_add, M_smul, M_smul, add_right_inj,
    smul_right_inj tatePeriod_ne_zero]
  refine and_congr_right fun _ => and_congr_right fun hh => ?_
  have e : cross z v = 0 := by rw [cross, hy, hh, symmetry, sub_self]
  rw [e, mul_zero, add_zero, hf, mul_left_comm, ← mul_add, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 tatePeriod_ne_zero)]

theorem source_rational (q : ℚ) (hy : Y z = M (X z)) (hf : F z = τ^2 * (q:ℂ)) :
    DefinedOver ℚ (SetLike.coe (pre (blocks z hz) D)) := by
  intro σ _ v hv
  obtain ⟨ha,hb,hc⟩ := (source_criterion hz v q hy hf).mp hv
  apply (source_criterion hz _ q hy hf).mpr
  refine ⟨fun i => congrArg σ (ha i), ?_, ?_⟩
  · exact (congrArg (twist σ) hb).trans (M_twist σ (u v)).symm
  · rw [last_twist]
    change σ (topRow v 0) * (q:ℂ) + σ (lastRow v) = 0
    simpa using congrArg σ hc

include hz in
theorem target_rational (σ : GalC) (ha : ∀ i, z i ∈ qbar)
    (ht : ∀ i, Good (σ (z i))) (q : ℚ) (hy : Y z = M (X z)) (hf : F z = τ^2 * (q:ℂ)) :
    DefinedOver ℚ (SetLike.coe (pre (blocks (σ ∘ z) ht) D)) :=
  transport_pre (blocks_conjugate hz σ ha ht) D D_rat (D_grade hz)
    (source_rational hz q hy hf)

end Q23
