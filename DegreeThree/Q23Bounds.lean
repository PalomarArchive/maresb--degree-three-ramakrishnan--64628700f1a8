module

public import DegreeThree.Q23Ray

@[expose] public section

noncomputable section
open Set
namespace Q23

/-- Apply the derivative test up to a possibly singular endpoint at zero. -/
lemma compare_zero {f d : ℝ → ℝ} (hc : ContinuousAt f 0)
    (hd : ∀ t, 0 < t → HasDerivAt f (d t) t)
    (hsg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ d t)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) : f 0 ≤ f r := by
  have hc' : ContinuousOn f (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with he | h
    · exact he ▸ hc.continuousWithinAt
    · exact (hd x h).continuousAt.continuousWithinAt
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hc' (f' := d)
    (by rw [interior_Icc]; exact fun x hx => (hd x hx.1).hasDerivWithinAt)
    (by rwa [interior_Icc])
  exact h ⟨le_rfl, zero_le_one⟩ ⟨hr.le, hle⟩ hr.le

variable {z : ℂ} (hz : z.im ≠ 0) (hn : ‖z‖ = 1)
include hz hn

/-- Reflection of the radius in the unit circle, with the direction fixed. -/
lemma ray_reciprocal {r : ℝ} (hr : 0 < r) : ray z r = ray z r⁻¹ := by
  let f (t : ℝ) := ray z t - ray z t⁻¹
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f 0 t := by
    have h := (ray_deriv hz hn ht).sub
      ((ray_deriv hz hn (inv_pos.mpr ht)).comp t ((hasDerivAt_id' t).inv ht.ne'))
    have e : den z t⁻¹ = den z t / t^2 := by
      unfold den
      field_simp
      ring
    rw [Real.log_inv, e] at h
    convert h using 1
    · rfl
    · have hp := den_pos hz hn t
      field_simp
      ring
  have he : f r = f 1 := isOpen_Ioi.is_const_of_deriv_eq_zero
    isPreconnected_Ioi (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hr (show (1:ℝ) ∈ Ioi 0 by norm_num)
  simpa [f, sub_eq_zero] using he

lemma ray_nonpos (hi : z.im < 0) {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) :
    ray z r ≤ 0 := by
  have ht := compare_zero (ray_cont_zero hz hn).neg
    (d := fun t => -(-Real.log t * (z.im / den z t)))
    (fun t ht => (ray_deriv hz hn ht).neg)
    (fun t ht => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le))
      (div_nonpos_of_nonpos_of_nonneg hi.le (den_pos hz hn t).le))) hr hle
  simpa [ray_zero] using ht

lemma ray_lower (k : ℝ) (hk : ∀ t ∈ Ioo (0:ℝ) 1, k ≤ z.im / den z t)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) :
    k * (r - r * Real.log r) ≤ ray z r := by
  let f : ℝ → ℝ := fun t => ray z t - k * (t - t * Real.log t)
  let d : ℝ → ℝ := fun t => -Real.log t * (z.im / den z t - k)
  have hc : ContinuousAt f 0 := (ray_cont_zero hz hn).sub
    (continuousAt_const.mul (continuousAt_id.sub Real.continuous_mul_log.continuousAt))
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt f (d t) t := by
    intro t ht
    have h := (ray_deriv hz hn ht).sub
      (((hasDerivAt_id' t).sub ((hasDerivAt_id' t).mul
        (Real.hasDerivAt_log ht.ne'))).const_mul k)
    convert h using 1
    unfold d
    rw [mul_inv_cancel₀ ht.ne']
    ring
  have hp := compare_zero hc hd (fun t ht =>
    mul_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le))
      (sub_nonneg.mpr (hk t ht))) hr hle
  simpa [f, ray_zero, sub_nonneg] using hp

lemma ray_pos_bound (hi : 0 < z.im) (hx : 0 ≤ z.re)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) : z.im*r/2 ≤ ray z r := by
  have hk (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : z.im/2 ≤ z.im / den z t := by
    apply div_le_div_of_nonneg_left hi.le (den_pos hz hn t)
    unfold den
    nlinarith [mul_nonneg ht.1.le hx, mul_self_le_mul_self ht.1.le ht.2.le]
  refine le_trans ?_ (ray_lower hz hn _ hk hr hle)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hi.le hr.le)
    (Real.log_nonpos hr.le hle)]

lemma ray_neg_bound (hi : z.im < 0) (hx : z.re ≤ 0)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) : z.im ≤ ray z r := by
  have hk (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : z.im ≤ z.im / den z t := by
    rw [le_div_iff₀ (den_pos hz hn t)]
    have hd : 1 ≤ den z t := by
      unfold den
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1.le hx, sq_nonneg t]
    simpa only [mul_one] using mul_le_mul_of_nonpos_left hd hi.le
  refine le_trans ?_ (ray_lower hz hn _ hk hr hle)
  have hu : r - r * Real.log r ≤ 1 := by
    have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at ha
    nlinarith [mul_le_mul_of_nonneg_left ha hr.le, mul_inv_cancel₀ hr.ne']
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hi.le (sub_nonpos.mpr hu)]

end Q23
