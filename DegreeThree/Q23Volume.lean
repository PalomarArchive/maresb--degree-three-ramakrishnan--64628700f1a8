module

public import DegreeThree.Q23Bounds

@[expose] public section

noncomputable section
namespace Q23

/-- Write a reciprocal on a ray. Both radii are available because the radial
function takes the same value at reciprocal distances from the origin. -/
lemma direction (p : ℂ) (hp : p.im ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = p.re / ‖p‖ ∧ z.im = -p.im / ‖p‖ ∧
      bw p⁻¹ = ray z ‖p‖⁻¹ ∧ bw p⁻¹ = ray z ‖p‖ := by
  have hn := (good_im hp).1
  have hr := norm_pos_iff.mpr hn
  let z := (‖p‖:ℂ) * p⁻¹
  have hu : ‖z‖ = 1 := by
    rw [show z = _ from rfl, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_inv_cancel₀ hr.ne']
  have hx : z.re = p.re / ‖p‖ := by
    simp [z, Complex.inv_re, Complex.normSq_eq_norm_sq]
    field_simp
  have hy : z.im = -p.im / ‖p‖ := by
    simp [z, Complex.inv_im, Complex.normSq_eq_norm_sq]
    field_simp
  have hi : z.im ≠ 0 := by rw [hy]; exact div_ne_zero (neg_ne_zero.mpr hp) hr.ne'
  have he : bw p⁻¹ = ray z ‖p‖⁻¹ := by
    rw [ray_bw hi hu (inv_pos.mpr hr), Complex.ofReal_inv]
    unfold z
    rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
  exact ⟨z,hu,hx,hy,he,he.trans (ray_reciprocal hi hu hr).symm⟩

lemma good_inv {p : ℂ} (hp : p.im ≠ 0) : Good p⁻¹ := by
  apply good_im
  rw [Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr hp) (Complex.normSq_pos.mpr (good_im hp).1).ne'

lemma first_bound {p : ℂ} (hi : 0 < p.im) : bw p⁻¹ ≤ 0 := by
  have hr := norm_pos_iff.mpr (good_im hi.ne').1
  obtain ⟨z,hu,_,hy,he,he'⟩ := direction p hi.ne'
  have hx : z.im < 0 := by rw [hy]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hi) hr
  rcases le_total ‖p‖ 1 with h | h
  · rw [he']
    exact ray_nonpos hx.ne hu hx hr h
  · rw [he]
    exact ray_nonpos hx.ne hu hx (inv_pos.mpr hr) (inv_le_one_of_one_le₀ h)

lemma second_bound {p : ℂ} (hx : 0 < p.re) (hi : 3/4 < -p.im) (h : ‖p‖ ≤ 1) :
    3/8 < bw p⁻¹ := by
  have hp : p.im < 0 := by linarith
  have hr := norm_pos_iff.mpr (good_im hp.ne).1
  obtain ⟨z,hu,he,hy,_,he'⟩ := direction p hp.ne
  have hz : 0 < z.im := by rw [hy]; exact div_pos (neg_pos.mpr hp) hr
  have hz' : 0 < z.re := by rw [he]; exact div_pos hx hr
  rw [he']
  refine lt_of_lt_of_le ?_ (ray_pos_bound hz.ne' hu hz hz'.le hr h)
  rw [hy, div_mul_cancel₀ _ hr.ne']
  linarith

lemma third_bound {p : ℂ} (hx : p.re < -1) (hi : 0 < p.im) (hu : p.im < 1/4) :
    -(1/4) < bw p⁻¹ := by
  have hr : 1 < ‖p‖ := lt_of_lt_of_le (by linarith : 1 < -p.re)
    ((neg_le_abs _).trans (Complex.abs_re_le_norm p))
  obtain ⟨z,hn,he,hy,he',_⟩ := direction p hi.ne'
  have hp := zero_lt_one.trans hr
  have hz : z.im < 0 := by rw [hy]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hi) hp
  have hz' : z.re < 0 := by rw [he]; exact div_neg_of_neg_of_pos (by linarith) hp
  rw [he']
  refine lt_of_lt_of_le ?_ (ray_neg_bound hz.ne hn hz hz'.le (inv_pos.mpr hp)
    (inv_le_one_of_one_le₀ hr.le))
  rw [hy, lt_div_iff₀ hp]
  linarith

end Q23
