module

public import DegreeThree.Q23Rogers
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A radial derivative for the Bloch–Wigner function on a nonreal ray.
The direction is a unit complex number, so its radial variable is the norm. -/

@[expose] public section

noncomputable section

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Curves
namespace Q23

def angle (z : ℂ) (t : ℝ) : ℝ := (Complex.log (1 - (t:ℂ)*z)).im
def den (z : ℂ) (t : ℝ) : ℝ := 1 - 2*t*z.re + t^2
def ray (z : ℂ) (t : ℝ) : ℝ := -(g ((t:ℂ)*z)).im + Real.log t * angle z t

lemma good_im {z : ℂ} (hz : z.im ≠ 0) : Good z :=
  ⟨fun e => hz (by rw [e]; rfl), Or.inr (by simpa using hz)⟩

lemma ray_good {z : ℂ} (hz : z.im ≠ 0) {t : ℝ} (ht : t ≠ 0) : Good ((t:ℂ)*z) :=
  good_im (by simpa using mul_ne_zero ht hz)

lemma ray_slit {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) :
    1 - (t:ℂ)*z ∈ Complex.slitPlane := by
  by_cases ht : t = 0
  · simp [ht]
  exact (ray_good hz ht).2

lemma den_eq {z : ℂ} (hn : ‖z‖ = 1) (t : ℝ) :
    Complex.normSq (1 - (t:ℂ)*z) = den z t := by
  have he : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
  simp [Complex.normSq_apply, den]
  linear_combination t^2 * he

lemma den_pos {z : ℂ} (hz : z.im ≠ 0) (hn : ‖z‖ = 1) (t : ℝ) : 0 < den z t := by
  rw [← den_eq hn]
  exact Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (ray_slit hz t))

lemma im_deriv {f : ℝ → ℂ} {a : ℂ} {t : ℝ} (hf : HasDerivAt f a t) :
    HasDerivAt (fun x => (f x).im) a.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

lemma angle_deriv {z : ℂ} (hz : z.im ≠ 0) (hn : ‖z‖ = 1) (t : ℝ) :
    HasDerivAt (angle z) (-z.im / den z t) t := by
  have ho : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
    exact (hasDerivAt_id' (t:ℂ)).comp_ofReal
  have hd : HasDerivAt (fun x : ℝ => 1 - (x:ℂ) * z) (-z) t := by
    simpa using (ho.mul_const z).const_sub 1
  have hi := im_deriv (hd.clog_real (ray_slit hz t))
  have eq : (-z / (1 - (t:ℂ)*z)).im = -z.im / den z t := by
    rw [Complex.div_im, den_eq hn]
    simp
    ring
  rw [eq] at hi
  exact hi

lemma ray_zero (z : ℂ) : ray z 0 = 0 := by
  simp [ray, g, Series.one_apply]

lemma ray_bw {z : ℂ} (hz : z.im ≠ 0) (hn : ‖z‖ = 1) {t : ℝ} (ht : 0 < t) :
    ray z t = bw ((t:ℂ)*z) := by
  rw [ray, gauge_integral (ray_good hz ht.ne'), bw, norm_mul, hn, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, angle, Complex.log_im]
  simp

lemma ray_deriv {z : ℂ} (hz : z.im ≠ 0) (hn : ‖z‖ = 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ray z) (-Real.log t * (z.im / den z t)) t := by
  have hs := ray_good hz ht.ne'
  have hg : AnalyticOnNhd ℂ g (Tangent.slit pole 0) :=
    Tangent.analytic_gauge _ _ [false,true]
  have hc : HasDerivAt (fun x : ℂ => g (x * z)) (deriv g ((t:ℂ)*z) * z) (t:ℂ) := by
    simpa [Function.comp_def] using
      (hg _ (slit hs)).differentiableAt.hasDerivAt.comp (t:ℂ)
        ((hasDerivAt_id' (t:ℂ)).mul_const z)
  have he : (deriv g ((t:ℂ)*z) * z).im = (t:ℝ)⁻¹ * angle z t := by
    rw [dg _ (slit hs) hs.1]
    have hz0 := (good_im hz).1
    have e : ((t:ℂ) * z)⁻¹ * Complex.log (1-(t:ℂ)*z) * z =
        ((t⁻¹:ℝ):ℂ) * Complex.log (1-(t:ℂ)*z) := by
      rw [Complex.ofReal_inv, mul_inv]
      field_simp
    rw [e]
    simp [angle]
  have h := (im_deriv hc.comp_ofReal).neg.add
    ((Real.hasDerivAt_log ht.ne').mul (angle_deriv hz hn t))
  rw [he] at h
  convert h using 1
  · rfl
  · ring

lemma ray_cont_zero {z : ℂ} (hz : z.im ≠ 0) (hn : ‖z‖ = 1) :
    ContinuousAt (ray z) 0 := by
  have hg : AnalyticOnNhd ℂ g (Tangent.slit pole 0) :=
    Tangent.analytic_gauge _ _ [false,true]
  have hc : ContinuousAt (fun t : ℝ => g ((t:ℂ)*z)) 0 :=
    (hg _ (by simpa using Tangent.mem_slit pole 0)).continuousAt.comp
      (f := fun t : ℝ => (t:ℂ) * z) (by fun_prop)
  have ha : angle z 0 = 0 := by simp [angle]
  have hlog : ContinuousAt (fun t => Real.log t * angle z t) 0 := by
    rw [← continuousWithinAt_compl_self]
    have hm := (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    have ht := hm.mul (angle_deriv hz hn 0).tendsto_slope_zero
    simp only [zero_mul, zero_add, ha, sub_zero, smul_eq_mul] at ht
    change Tendsto _ _ _
    simp only [Real.log_zero, zero_mul]
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    field_simp
  exact (Complex.continuous_im.continuousAt.comp hc).neg.add hlog

end Q23
