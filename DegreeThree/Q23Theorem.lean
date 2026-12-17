module

public import DegreeThree.Q23Root
public import DegreeThree.Q23Volume

@[expose] public section

noncomputable section

open Q23Field
namespace Q23

/-- Rational estimates for the real and imaginary parts of the second denominator. -/
lemma box_B {a b : ℝ} (ha : 24/100 < a) (ha' : a < 25/100)
    (hb : 40/100 < b) (hb' : b < 41/100) :
    0 < 1-a*(2+3*b^2-a^2) ∧ 1-a*(2+3*b^2-a^2) < 9/20 ∧
    3/4 < b*(2+b^2-3*a^2) ∧ b*(2+b^2-3*a^2) < 5/6 := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have a0 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 24/100) ha.le
  have a1 := mul_self_le_mul_self hp.le ha'.le
  have b0 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 40/100) hb.le
  have b1 := mul_self_le_mul_self hq.le hb'.le
  have l : 2+3*(40/100:ℝ)^2-(25/100)^2 ≤ 2+3*b^2-a^2 := by nlinarith
  have u : 2+3*b^2-a^2 ≤ 2+3*(41/100:ℝ)^2-(24/100)^2 := by nlinarith
  have l' : 2+(40/100:ℝ)^2-3*(25/100)^2 ≤ 2+b^2-3*a^2 := by nlinarith
  have u' : 2+b^2-3*a^2 ≤ 2+(41/100:ℝ)^2-3*(24/100)^2 := by nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_le_mul ha'.le u (by linarith) (by norm_num)]
  · linarith only [mul_le_mul ha.le l (by norm_num) hp.le]
  · linarith only [mul_le_mul hb.le l' (by norm_num) hq.le]
  · linarith only [mul_le_mul hb'.le u' (by linarith) (by norm_num)]

theorem box_estimate (z : ℂ) (hb : Box z) :
    (∀ i, Good (args z i)) ∧ 1/4 < volume (args z) := by
  obtain ⟨ha,ha',hb,hb'⟩ := hb
  obtain ⟨hx,hx',hi,hi'⟩ := box_B ha ha' hb hb'
  have hp : 0 < z.re := by linarith
  have hq : 0 < z.im := by linarith
  have first : 0 < (z^2).im := by
    rw [sq, Complex.mul_im]; positivity
  have ex : (1+vArg z).re = 1-z.re*(2+3*z.im^2-z.re^2) := by
    simp [vArg, sq]; ring
  have ei : -(1+vArg z).im = z.im*(2+z.im^2-3*z.re^2) := by
    simp [vArg, sq]; ring
  rw [← ex] at hx hx'
  rw [← ei] at hi hi'
  have he : (1+vArg z).im ≠ 0 := by linarith
  have hn : ‖1+vArg z‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1)
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_self_le_mul_self hx.le hx'.le,
      mul_self_le_mul_self (show 0 ≤ -(1+vArg z).im by linarith) hi'.le]
  have third : (z^2-1).re < -1 := by
    simp [sq]
    nlinarith
  have third' : 0 < (z^2-1).im := by simpa using first
  have third'' : (z^2-1).im < 1/4 := by
    simp [sq]
    nlinarith [mul_le_mul ha'.le hb'.le hq.le (by norm_num)]
  constructor
  · intro i
    fin_cases i
    · exact good_inv first.ne'
    · exact good_inv he
    · exact good_inv third'.ne'
  · change 1/4 < -bw (z^2)⁻¹ + 2*bw (1+vArg z)⁻¹ + 2*bw (z^2-1)⁻¹
    linarith only [first_bound first, second_bound hx hi hn, third_bound third third' third'']

/-- Irrationality of the explicit real arithmetic expression in the half-surgery formula. -/
theorem irrational_level {w : ℝ} (hw : 3/2 < w) (hf : sextic w = 0) :
    Irrational (level w) := by
  refine Q23Field.reduce (fun z hz => ?_) hw hf
  obtain ⟨hg,hv⟩ := box_estimate z hz
  exact ⟨hg, (show 0 < volume (args z) by linarith).ne'⟩


end Q23
