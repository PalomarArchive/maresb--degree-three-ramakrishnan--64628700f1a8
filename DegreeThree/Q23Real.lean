module

public import DegreeThree.Q23Obstruction
public import Mathlib.NumberTheory.Real.Irrational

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


/-- The arithmetic target, using only real logarithms and a radial integral. -/
def R (x : ℝ) : ℝ :=
  -(∫ t : ℝ in 0..1, Real.log (1-t*x)/t) + Real.log x * Real.log (1-x)/2

lemma real_good {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) : Good (x : ℂ) :=
  ⟨Complex.ofReal_ne_zero.mpr hx.1.ne', Or.inl (by simp; exact hx.2)⟩

lemma rogers_real {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    rogers (x:ℂ) = (R x : ℂ) := by
  have he : li x = -((∫ t : ℝ in 0..1, Real.log (1-t*x)/t : ℝ) : ℂ) := by
    rw [li, ← intervalIntegral.integral_ofReal]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    have htx : 0 ≤ 1 - t*x :=
      sub_nonneg.mpr ((mul_le_of_le_one_left hx.1.le ht.2.le).trans hx.2.le)
    dsimp only
    rw [Complex.ofReal_div, Complex.ofReal_log htx]
    push_cast
    rfl
  rw [rogers, he, R]
  rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_log hx.1.le, Complex.ofReal_log (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

def sextic {K : Type} [CommRing K] (w : K) : K :=
  w^6 - w^5 - 4*w^4 + 3*w^3 + 3*w^2 - 2*w + 1
def vArg {K : Type} [CommRing K] (w : K) := w*(w^2-2)
def args {K : Type} [Field K] (w : K) : Fin 3 → K :=
  ![(w^2)⁻¹,(1+vArg w)⁻¹,(w^2-1)⁻¹]
def level (w : ℝ) : ℝ :=
  1/24 - (-R (args w 0) + 2*R (args w 1) + 2*R (args w 2))/(4*Real.pi^2)

lemma root_identity {w : ℝ} (hf : sextic w = 0) :
    (vArg w)^2 = (1 + vArg w)*(w^2-1) := by
  unfold sextic at hf
  unfold vArg
  linear_combination hf

lemma args_real (w : ℝ) (i : Fin 3) : args (w:ℂ) i = ↑(args w i) := by
  fin_cases i <;> simp [args,vArg]

lemma args_range {w : ℝ} (hw : 3/2 < w) (i : Fin 3) :
    args w i ∈ Set.Ioo (0:ℝ) 1 := by
  have hp : 0 < w := by linarith
  have h2 : 2 < w^2 := by nlinarith
  have hv : 0 < vArg w := mul_pos hp (by linarith)
  have aux (x : ℝ) (h : 1 < x) : x⁻¹ ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h⟩
  fin_cases i <;> simp only [args] <;> apply aux <;> linarith

lemma args_logs {w : ℝ} (hw : 3/2 < w) (hf : sextic w = 0) :
    Y (args (w:ℂ)) = M (X (args (w:ℂ))) := by
  have hp : 0 < w := by linarith
  have h2 : 2 < w^2 := by nlinarith
  have hv : 0 < vArg w := mul_pos hp (by linarith)
  have hk : 0 < 1 + vArg w := by linarith
  have hj : 0 < w^2-1 := by linarith
  have hr := congrArg Real.log (root_identity hf)
  rw [Real.log_pow, Real.log_mul hk.ne' hj.ne'] at hr
  norm_num at hr
  have e0 : 1 - args w 0 = (w^2-1) / w^2 := by
    change 1 - (w^2)⁻¹ = _; field_simp
  have e1 : 1 - args w 1 = vArg w / (1 + vArg w) := by
    change 1 - (1+vArg w)⁻¹ = _; field_simp; ring
  have e2 : 1 - args w 2 = vArg w / (w*(w^2-1)) := by
    change 1 - (w^2-1)⁻¹ = _; field_simp; unfold vArg; ring
  have hr' : (2:ℂ) * (Real.log (vArg w):ℂ) =
      (Real.log (1+vArg w):ℂ) + Real.log (w^2-1) := by exact_mod_cast hr
  have lx (i) : X (args (w:ℂ)) i = ↑(Real.log (args w i)) := by
    rw [X, args_real, Complex.ofReal_log (args_range hw i).1.le]
  have ly (i) : Y (args (w:ℂ)) i = ↑(Real.log (1-args w i)) := by
    rw [Y, args_real, Complex.ofReal_log (sub_nonneg.mpr (args_range hw i).2.le)]
    push_cast
    rfl
  funext i
  rw [ly]
  fin_cases i <;> simp [M, lx, e0, e1, e2, Real.log_div hj.ne' (pow_ne_zero 2 hp.ne'),
    Real.log_div hv.ne' hk.ne', Real.log_div hv.ne' (mul_ne_zero hp.ne' hj.ne'),
    Real.log_mul hp.ne' hj.ne', Real.log_pow]
  all_goals simp [args, Real.log_inv, Real.log_pow]
  all_goals first | ring1 | linear_combination hr' / 2

lemma args_alg {w : ℂ} (ha : w ∈ qbar) (i : Fin 3) : args w i ∈ qbar := by
  have hw := pow_mem ha 2
  have two : (2:ℂ) ∈ qbar := by rw [show (2:ℂ) = 1+1 by norm_num]; exact add_mem (one_mem _) (one_mem _)
  fin_cases i
  · exact inv_mem hw
  · exact inv_mem (add_mem (one_mem _) (mul_mem ha (sub_mem hw two)))
  · exact inv_mem (sub_mem hw (one_mem _))

lemma F_real {w : ℝ} (hw : 3/2 < w) :
    F (args (w:ℂ)) = tatePeriod^2 * ((level w : ℂ) - 1/24) := by
  simp only [F, weight, Function.comp_apply, args_real, rogers_real (args_range hw _)]
  rw [level, tatePeriod]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_pow, Complex.I_sq]
  field_simp
  ring

theorem irrational_of_volume {w : ℝ} (hw : 3/2 < w) (hf : sextic w = 0)
    (ha : (w:ℂ) ∈ qbar) (σ : GalC) (ht : ∀ i, Good (σ (args (w:ℂ) i)))
    (hne : volume (σ ∘ args (w:ℂ)) ≠ 0) : Irrational (level w) := by
  rintro ⟨q,hq⟩
  have hg (i : Fin 3) : Good (args (w:ℂ) i) := by
    rw [args_real]; exact real_good (args_range hw _)
  apply not_rational hg σ (args_alg ha) ht (args_logs hw hf) hne (q-1/24)
  rw [F_real hw, ← hq]
  push_cast
  rfl

end Q23
