module

public import DegreeThree.Q23Pullback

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

/-- A section for the selected coefficients. The unused rows are zero. -/
def entry (b c : ℂ) (w : Ix) : ℂ :=
  match w.val with
  | [] => 1
  | [true] => b
  | [true, false] => c
  | _ => 0

def sectionVec (b : V) (c : ℂ) : B :=
  Sum.elim (Sum.elim (entry (b 0) (-2*c)) (entry (b 1) 0)) (entry (b 2) 0)

lemma section_spec (b : V) (c : ℂ) :
    (∀ i, topRow (sectionVec b c) i = 1) ∧ u (sectionVec b c) = 0 ∧
    h (sectionVec b c) = b ∧ lastRow (sectionVec b c) = c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · change ((-(-2*c) + 2*0 + 2*0) - (-0 + 2*0 + 2*0))/2 = c
    ring

variable {z : V} (hz : ∀ i, Good (z i))

lemma special (v : B) (ha : ∀ i, topRow v i = 1) (hu : u v = 0) :
    v ∈ pre (blocks z hz) D ↔
      Y z + τ • h v = M (X z) ∧
      F z - τ/2 * weight (X z * h v) + τ^2 * lastRow v = 0 := by
  rw [criterion, and_iff_right (show ∀ i, topRow v i = topRow v 0 by intro i; rw [ha, ha]),
    ha, one_smul, one_smul, hu, smul_zero, add_zero, one_mul, cross, hu, mul_zero,
    show weight 0 = 0 by simp [weight], zero_sub, mul_neg, ← sub_eq_add_neg]

lemma exists_section : ∃ v ∈ pre (blocks z hz) D, (∀ i, topRow v i = 1) ∧ u v = 0 := by
  let b := τ⁻¹ • (M (X z) - Y z)
  let c := -(F z - τ/2 * weight (X z * b)) / τ^2
  obtain ⟨ha,hu,hh,hc⟩ := section_spec b c
  refine ⟨sectionVec b c, (special hz _ ha hu).mpr ?_, ha, hu⟩
  rw [hh, hc]
  constructor
  · rw [show τ • b = M (X z) - Y z from smul_inv_smul₀ tatePeriod_ne_zero _,
        add_sub_cancel]
  · unfold c
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 tatePeriod_ne_zero), add_neg_cancel]

/-- At the target place conjugation preserves the Betti subspace.
The prescribed zero and one coordinates force the remaining tested data to be real. -/
lemma real_section (hr : DefinedOver ℚ (SetLike.coe (pre (blocks z hz) D))) :
    ∃ (b : V) (c : ℂ), (∀ i, (b i).im = 0) ∧ c.im = 0 ∧
      Y z + τ • b = M (X z) ∧ F z - τ/2 * weight (X z * b) + τ^2 * c = 0 := by
  obtain ⟨v,hv,ha,hu⟩ := exists_section hz
  let σ : GalC := Complex.conjAe.toRingEquiv
  have hw := hr σ (Fixes.rat _) hv
  have hw₀ (i : Fin 3) : topRow (twist σ v) i = 1 :=
    (congrArg σ (ha i)).trans (map_one σ)
  have hw₁ : u (twist σ v) = 0 := by rw [u, row_twist, show row _ v = _ from hu]; simp
  obtain ⟨hm,hl⟩ := (special hz v ha hu).mp hv
  obtain ⟨hm',hl'⟩ := (special hz _ hw₀ hw₁).mp hw
  have he : h (twist σ v) = h v :=
    (smul_right_injective _ tatePeriod_ne_zero) (add_left_cancel (hm'.trans hm.symm))
  rw [he, last_twist] at hl'
  refine ⟨h v, lastRow v, fun i => Complex.conj_eq_iff_im.mp (congrFun he i),
    Complex.conj_eq_iff_im.mp ?_, hm, hl⟩
  exact mul_left_cancel₀ (pow_ne_zero 2 tatePeriod_ne_zero) (add_left_cancel (hl'.trans hl.symm))

def volume (z : V) : ℝ := -bw (z 0) + 2 * bw (z 1) + 2 * bw (z 2)

lemma F_im (z : V) :
    (F z).im = volume z +
      (-(X z 0).im * (Y z 0).re + (X z 0).re * (Y z 0).im +
        2*((X z 1).im * (Y z 1).re - (X z 1).re * (Y z 1).im) +
        2*((X z 2).im * (Y z 2).re - (X z 2).re * (Y z 2).im))/2 := by
  simp [volume, F, weight, rogers, bw, X, Y, Complex.log_re, Complex.log_im, div_eq_mul_inv]
  ring

lemma zero_volume (hr : DefinedOver ℚ (SetLike.coe (pre (blocks z hz) D))) :
    volume z = 0 := by
  obtain ⟨b,c,hb,hc,hm,hl⟩ := real_section hz hr
  have ey : Y z = M (X z) - τ • b := eq_sub_of_add_eq hm
  have e := congrArg Complex.im hl
  rw [Complex.add_im, Complex.sub_im, F_im, ey] at e
  simp [weight, M, tatePeriod, Complex.mul_re, Complex.mul_im, hb, hc, div_eq_mul_inv,
    sq] at e
  linear_combination e

include hz in
theorem not_rational (σ : GalC) (ha : ∀ i, z i ∈ qbar)
    (ht : ∀ i, Good (σ (z i))) (hy : Y z = M (X z))
    (hne : volume (σ ∘ z) ≠ 0) (q : ℚ) : F z ≠ τ^2 * (q:ℂ) := by
  intro he
  exact hne (zero_volume ht (target_rational hz σ ha ht q hy he))


end Q23
