module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.ZetaValues
public import DegreeThree.Q23Rogers
public import DegreeThree.Q23Bounds
public import DegreeThree.Q23Volume
public import DegreeThree.Q23Real
public import DegreeThree.RamakrishnanStatement

/-!
# Analytic Properties of Dilogarithms, Bloch–Wigner, and Neumann–Yang Wedge

This file proves:
1. Bridges between `Ramakrishnan` definitions and `Q23`.
2. 3-cycle orbit `orbit3C` and slit-avoidance pigeonhole `exists_both_good`.
3. Bloch–Wigner identities on all of `ℂ`.
4. Euler's reflection identity `complexRogers_add_one_sub` and 3-cycle invariance `nyWedgeGen_orbit3`.
5. Five-term identities `blochWigner_fiveTerm` and `nyWedgeGen_fiveTerm` on all of `ℂ \ {0, 1}`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct ComplexConjugate
open Set Filter Topology

namespace Ramakrishnan

/-! ## Section 1: Bridges to `Q23` -/

lemma complexLi2_eq_li (z : ℂ) : complexLi2 z = Q23.li z := rfl

lemma complexRogers_eq_rogers (z : ℂ) : complexRogers z = Q23.rogers z := rfl

lemma blochWigner_eq_bw (z : ℂ) : blochWigner z = Q23.bw z := rfl

lemma realRogers_eq_R (x : ℝ) : realRogers x = Q23.R x := rfl

/-! ## Section 2: 3-Cycle Orbit & Slit-Avoidance Pigeonhole -/

/-- The 3-cycle Möbius orbit `z ↦ 1 - z⁻¹ ↦ (1 - z)⁻¹` on `ℂ \ {0, 1}`. -/
def orbit3C (z : ℂ) : Fin 3 → ℂ
  | 0 => z
  | 1 => 1 - z⁻¹
  | 2 => (1 - z)⁻¹

lemma orbit3C_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (c : Fin 3) :
    orbit3C z c ≠ 0 := by
  fin_cases c
  · exact hz0
  · exact sub_ne_zero.mpr (fun h => hz1 (inv_eq_one.mp h.symm))
  · exact inv_ne_zero (sub_ne_zero.mpr hz1.symm)

lemma orbit3C_ne_one {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (c : Fin 3) :
    orbit3C z c ≠ 1 := by
  fin_cases c
  · exact hz1
  · simp [orbit3C, inv_eq_zero, hz0]
  · intro h
    have h1 : 1 - z = 1 := inv_eq_one.mp h
    exact hz0 (by linear_combination -h1)

lemma not_good_iff {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ¬ Q23.Good z ↔ z.im = 0 ∧ 1 < z.re := by
  unfold Q23.Good
  rw [Complex.mem_slitPlane_iff]
  constructor
  · intro h
    have hns : ¬ (0 < (1 - z).re ∨ (1 - z).im ≠ 0) := fun hs => h ⟨hz0, hs⟩
    push Not at hns
    have him : z.im = 0 := by simpa using hns.2
    have hre : 1 ≤ z.re := by simp at hns; linarith
    refine ⟨him, lt_of_le_of_ne hre ?_⟩
    intro heq
    apply hz1
    apply Complex.ext
    · simpa using heq.symm
    · simpa using him
  · rintro ⟨him, hre⟩ ⟨_, hs⟩
    rcases hs with h1 | h2
    · simp at h1; linarith
    · simp [him] at h2

lemma orbit3C_at_most_one_bad {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    {c₁ c₂ : Fin 3} (h₁ : ¬ Q23.Good (orbit3C z c₁)) (h₂ : ¬ Q23.Good (orbit3C z c₂)) :
    c₁ = c₂ := by
  have hbad1 := (not_good_iff (orbit3C_ne_zero hz0 hz1 c₁) (orbit3C_ne_one hz0 hz1 c₁)).mp h₁
  have hbad2 := (not_good_iff (orbit3C_ne_zero hz0 hz1 c₂) (orbit3C_ne_one hz0 hz1 c₂)).mp h₂
  -- First show z.im = 0 from hbad1
  have hzim : z.im = 0 := by
    by_contra hne
    fin_cases c₁
    · exact hne hbad1.1
    · have h1 : (1 - z⁻¹).im = 0 := hbad1.1
      have h2 : (1 - z⁻¹).im = z.im / Complex.normSq z := by
        simp [Complex.inv_im]; ring
      rw [h2, div_eq_zero_iff] at h1
      rcases h1 with h | h
      · exact hne h
      · exact (Complex.normSq_pos.mpr hz0).ne' h
    · have h1 : ((1 - z)⁻¹).im = 0 := hbad1.1
      have h2 : ((1 - z)⁻¹).im = z.im / Complex.normSq (1 - z) := by
        simp [Complex.inv_im]
      rw [h2, div_eq_zero_iff] at h1
      rcases h1 with h | h
      · exact hne h
      · exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm)).ne' h
  -- Write z = (x : ℂ) for x : ℝ
  have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
  set x : ℝ := z.re
  have hre0 : (orbit3C z 0).re = x := rfl
  have hre1 : (orbit3C z 1).re = 1 - x⁻¹ := by
    change (1 - z⁻¹).re = 1 - x⁻¹
    rw [hzx]; norm_cast
  have hre2 : (orbit3C z 2).re = (1 - x)⁻¹ := by
    change ((1 - z)⁻¹).re = (1 - x)⁻¹
    rw [hzx]; norm_cast
  have hlt1 : 1 < (orbit3C z c₁).re := hbad1.2
  have hlt2 : 1 < (orbit3C z c₂).re := hbad2.2
  fin_cases c₁ <;> fin_cases c₂ <;> try rfl
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hre0, hre1, hre2] at hlt1 hlt2
  · -- c₁ = 0 (1 < x), c₂ = 1 (1 < 1 - x⁻¹)
    have : 0 < x⁻¹ := inv_pos.mpr (by linarith)
    linarith
  · -- c₁ = 0 (1 < x), c₂ = 2 (1 < (1 - x)⁻¹)
    have : (1 - x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    linarith
  · -- c₁ = 1 (1 < 1 - x⁻¹), c₂ = 0 (1 < x)
    have : 0 < x⁻¹ := inv_pos.mpr (by linarith)
    linarith
  · -- c₁ = 1 (1 < 1 - x⁻¹), c₂ = 2 (1 < (1 - x)⁻¹)
    have hxn : x < 0 := inv_lt_zero.mp (by linarith)
    have : (1 - x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  · -- c₁ = 2 (1 < (1 - x)⁻¹), c₂ = 0 (1 < x)
    have : (1 - x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    linarith
  · -- c₁ = 2 (1 < (1 - x)⁻¹), c₂ = 1 (1 < 1 - x⁻¹)
    have hxn : x < 0 := inv_lt_zero.mp (by linarith)
    have : (1 - x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith

theorem exists_both_good {z₁ z₂ : ℂ} (h10 : z₁ ≠ 0) (h11 : z₁ ≠ 1)
    (h20 : z₂ ≠ 0) (h21 : z₂ ≠ 1) :
    ∃ c : Fin 3, Q23.Good (orbit3C z₁ c) ∧ Q23.Good (orbit3C z₂ c) := by
  by_contra h
  push Not at h
  by_cases hg0 : Q23.Good (orbit3C z₁ 0)
  · have hb0 : ¬ Q23.Good (orbit3C z₂ 0) := h 0 hg0
    by_cases hg1 : Q23.Good (orbit3C z₁ 1)
    · have hb1 : ¬ Q23.Good (orbit3C z₂ 1) := h 1 hg1
      exact absurd (orbit3C_at_most_one_bad h20 h21 hb0 hb1) (by decide)
    · by_cases hg2 : Q23.Good (orbit3C z₁ 2)
      · have hb2 : ¬ Q23.Good (orbit3C z₂ 2) := h 2 hg2
        exact absurd (orbit3C_at_most_one_bad h20 h21 hb0 hb2) (by decide)
      · exact absurd (orbit3C_at_most_one_bad h10 h11 hg1 hg2) (by decide)
  · by_cases hg1 : Q23.Good (orbit3C z₁ 1)
    · have hb1 : ¬ Q23.Good (orbit3C z₂ 1) := h 1 hg1
      by_cases hg2 : Q23.Good (orbit3C z₁ 2)
      · have hb2 : ¬ Q23.Good (orbit3C z₂ 2) := h 2 hg2
        exact absurd (orbit3C_at_most_one_bad h20 h21 hb1 hb2) (by decide)
      · exact absurd (orbit3C_at_most_one_bad h10 h11 hg0 hg2) (by decide)
    · exact absurd (orbit3C_at_most_one_bad h10 h11 hg0 hg1) (by decide)

/-! ## Section 3: Bloch–Wigner Identities on `ℂ` -/

private lemma intervalIntegrable_real_log_div_of_gt_one {x : ℝ} (hx : 1 < x) :
    IntervalIntegrable (fun t : ℝ => Real.log (1 - t * x) / t) MeasureTheory.volume 0 1 := by
  have hxpos : 0 < x := by linarith
  set c : ℝ := (2 * x)⁻¹
  have hc0 : 0 < c := inv_pos.mpr (by linarith)
  have hcx : c < x⁻¹ := inv_strictAnti₀ hxpos (by linarith)
  have hc1 : c < 1 := hcx.trans (inv_lt_one_of_one_lt₀ hx)
  have h1 : IntervalIntegrable (fun t : ℝ => Real.log (1 - t * x) / t) MeasureTheory.volume 0 c := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc0.le]
    refine MeasureTheory.IntegrableOn.mono_set (t := Ioo 0 c) ?_ Subset.rfl
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ => Real.log (1 - t * x) / t) (MeasureTheory.volume.restrict (Ioo 0 c)) := by
      have hm : Measurable (fun t : ℝ => Real.log (1 - t * x) / t) := by fun_prop
      exact hm.aestronglyMeasurable
    refine MeasureTheory.IntegrableOn.of_bound (measure_Ioo_lt_top) hmeas (2 * x) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have htx : t * x < 1 / 2 := by
      have h1' : t * x < c * x := mul_lt_mul_of_pos_right ht.2 hxpos
      have h2' : c * x = 1 / 2 := by simp [c]; field_simp
      linarith
    have hpos : 0 < 1 - t * x := by linarith
    have hle0 : Real.log (1 - t * x) ≤ 0 :=
      Real.log_nonpos hpos.le (by nlinarith [ht.1, hxpos])
    have hge : -(2 * (t * x)) ≤ Real.log (1 - t * x) := by
      have hlb := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : (1 - t * x)⁻¹ ≤ 1 + 2 * (t * x) := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith [mul_pos ht.1 hxpos, htx]
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, abs_of_nonpos hle0, div_le_iff₀ ht.1]
    linarith
  have h2 : IntervalIntegrable (fun t : ℝ => Real.log (1 - t * x) / t) MeasureTheory.volume c 1 := by
    have hlog : IntervalIntegrable (fun t : ℝ => Real.log (1 - t * x)) MeasureTheory.volume c 1 := by
      have h1' : IntervalIntegrable (fun u : ℝ => Real.log (1 - u)) MeasureTheory.volume (c * x) (1 * x) := by
        simpa [sub_sub_cancel] using
          (intervalIntegral.intervalIntegrable_log' (a := 1 - 1 * x) (b := 1 - c * x)).symm.comp_sub_left 1
      have h2' : IntervalIntegrable (fun t : ℝ => Real.log (1 - x * t)) MeasureTheory.volume c 1 := by
        simpa [mul_comm, mul_div_cancel_left₀ _ hxpos.ne', div_self hxpos.ne'] using
          h1'.comp_mul_left (c := x)
      simpa [mul_comm] using h2'
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc c 1) := by
      rw [Set.uIcc_of_le hc1.le]
      intro t ht
      exact (continuousAt_inv₀ (lt_of_lt_of_le hc0 ht.1).ne').continuousWithinAt
    simpa [div_eq_mul_inv] using hlog.mul_continuousOn hinv
  exact h1.trans h2

theorem blochWigner_ofReal (x : ℝ) : blochWigner (x : ℂ) = 0 := by
  by_cases hx : x ≤ 1
  · have hli : complexLi2 (x : ℂ) = -((∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * x) / t : ℝ) : ℂ) := by
      rw [complexLi2, ← intervalIntegral.integral_ofReal]
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      have hpos : 0 ≤ 1 - t * x := by
        by_cases hx0 : x ≤ 0
        · nlinarith [ht.1]
        · push Not at hx0
          nlinarith [ht.2]
      dsimp only
      rw [Complex.ofReal_div, Complex.ofReal_log hpos]
      push_cast
      rfl
    rw [blochWigner, hli]
    have h1x : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    rw [h1x, Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr hx)]
    simp
  · push Not at hx
    have hxpos : 0 < x := by linarith
    have hxi0 : 0 < x⁻¹ := inv_pos.mpr hxpos
    have hxi1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    let rePart : ℝ → ℂ := fun t => ((Real.log (1 - t * x) / t : ℝ) : ℂ)
    let imPart : ℝ → ℂ := fun t => if x⁻¹ < t then ((Real.pi / t : ℝ) : ℂ) * Complex.I else 0
    have hre_int : IntervalIntegrable rePart MeasureTheory.volume 0 1 :=
      ⟨Complex.ofRealCLM.integrable_comp (intervalIntegrable_real_log_div_of_gt_one hx).1,
       Complex.ofRealCLM.integrable_comp (intervalIntegrable_real_log_div_of_gt_one hx).2⟩
    have him_int1 : IntervalIntegrable imPart MeasureTheory.volume 0 x⁻¹ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxi0.le]
      refine (MeasureTheory.integrableOn_const (C := (0 : ℂ)) (hs := measure_Ioc_lt_top.ne)).congr_fun ?_ measurableSet_Ioc
      intro t ht
      simp [imPart, not_lt.mpr ht.2]
    have him_int2 : IntervalIntegrable imPart MeasureTheory.volume x⁻¹ 1 := by
      have hcont : ContinuousOn (fun t : ℝ => ((Real.pi / t : ℝ) : ℂ) * Complex.I) (Set.uIcc x⁻¹ 1) := by
        rw [Set.uIcc_of_le hxi1.le]
        intro t ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hxi0 ht.1).ne'
        have h1 : ContinuousAt (fun u : ℝ => Real.pi / u) t := continuousAt_const.div continuousAt_id ht0
        have h2 : ContinuousAt (fun u : ℝ => ((Real.pi / u : ℝ) : ℂ)) t :=
          Complex.continuous_ofReal.continuousAt.comp h1
        exact (h2.mul continuousAt_const).continuousWithinAt
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxi1.le]
      have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxi1.le).mp
        (hcont.intervalIntegrable (μ := MeasureTheory.volume))
      refine hint.congr_fun ?_ measurableSet_Ioc
      intro t ht
      simp [imPart, ht.1]
    have him_int : IntervalIntegrable imPart MeasureTheory.volume 0 1 := him_int1.trans him_int2
    have hcongr : (∫ t : ℝ in (0 : ℝ)..1, Complex.log (1 - (t : ℂ) * (x : ℂ)) / (t : ℂ)) =
        ∫ t : ℝ in (0 : ℝ)..1, (rePart t + imPart t) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      dsimp only
      have hcast : 1 - (t : ℂ) * (x : ℂ) = ((1 - t * x : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      by_cases htx : x⁻¹ < t
      · have hneg : 1 - t * x < 0 := by
          have : 1 < t * x := by
            have := mul_lt_mul_of_pos_right htx hxpos
            rwa [inv_mul_cancel₀ hxpos.ne'] at this
          linarith
        have hlog : Complex.log ((1 - t * x : ℝ) : ℂ) =
            (Real.log (1 - t * x) : ℂ) + (Real.pi : ℂ) * Complex.I := by
          apply Complex.ext
          · rw [Complex.log_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg,
              Real.log_neg_eq_log]
            simp
          · rw [Complex.log_im, Complex.arg_ofReal_of_neg hneg]
            simp
        simp only [rePart, imPart, htx, ↓reduceIte, hlog]
        push_cast
        ring
      · push Not at htx
        have hnonneg : 0 ≤ 1 - t * x := by
          have : t * x ≤ 1 := by
            have := mul_le_mul_of_nonneg_right htx hxpos.le
            rwa [inv_mul_cancel₀ hxpos.ne'] at this
          linarith
        have hlog : Complex.log ((1 - t * x : ℝ) : ℂ) = (Real.log (1 - t * x) : ℂ) :=
          (Complex.ofReal_log hnonneg).symm
        simp only [rePart, imPart, not_lt.mpr htx, ↓reduceIte, add_zero, hlog]
        push_cast
        rfl
    have him_val : (∫ t : ℝ in (0 : ℝ)..1, imPart t) = ((Real.pi * Real.log x : ℝ) : ℂ) * Complex.I := by
      rw [← intervalIntegral.integral_add_adjacent_intervals him_int1 him_int2]
      have hpart1 : (∫ t : ℝ in (0 : ℝ)..x⁻¹, imPart t) = 0 := by
        have h0 : (∫ t : ℝ in (0 : ℝ)..x⁻¹, imPart t) = ∫ _ : ℝ in (0 : ℝ)..x⁻¹, (0 : ℂ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hxi0.le
          intro t ht
          simp [imPart, not_lt.mpr ht.2.le]
        rw [h0, intervalIntegral.integral_zero]
      have hpart2 : (∫ t : ℝ in x⁻¹..1, imPart t) = ((Real.pi * Real.log x : ℝ) : ℂ) * Complex.I := by
        have h2a : (∫ t : ℝ in x⁻¹..1, imPart t) =
            ∫ t : ℝ in x⁻¹..1, ((Real.pi / t : ℝ) : ℂ) * Complex.I := by
          apply intervalIntegral.integral_congr_Ioo_of_le hxi1.le
          intro t ht
          simp [imPart, ht.1]
        rw [h2a, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
        congr 1
        have hreal : (∫ t : ℝ in x⁻¹..1, Real.pi / t) = Real.pi * Real.log x := by
          simp_rw [div_eq_mul_inv]
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hxi0 zero_lt_one]
          rw [div_inv_eq_mul, one_mul]
        exact_mod_cast hreal
      rw [hpart1, zero_add, hpart2]
    have hli_im : (complexLi2 (x : ℂ)).im = -(Real.pi * Real.log x) := by
      rw [complexLi2, hcongr, intervalIntegral.integral_add hre_int him_int, him_val]
      rw [show (∫ t : ℝ in (0 : ℝ)..1, rePart t) = ((∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * x) / t : ℝ) : ℂ)
        from intervalIntegral.integral_ofReal]
      simp
    have h1x : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    rw [blochWigner, hli_im, h1x, Complex.arg_ofReal_of_neg (by linarith),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
    ring

private lemma intervalIntegrable_complexLi2_of_good {z : ℂ} (hz : Q23.Good z) :
    IntervalIntegrable (fun t : ℝ => Complex.log (1 - (t : ℂ) * z) / (t : ℂ)) MeasureTheory.volume 0 1 := by
  have inc : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ OAI.NumberTheory.Transcendence.Curves.Tangent.slit Q23.pole 0 := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    simpa [Complex.real_smul] using
      (OAI.NumberTheory.Transcendence.Curves.Tangent.starConvex_slit Q23.pole 0 (Q23.slit hz)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  have an : AnalyticOnNhd ℂ Q23.g (OAI.NumberTheory.Transcendence.Curves.Tangent.slit Q23.pole 0) :=
    OAI.NumberTheory.Transcendence.Curves.Tangent.analytic_gauge _ _ [false, true]
  let d : ℝ → ℂ := fun t => deriv Q23.g ((t : ℂ) * z) * z
  have dc : ContinuousOn d (Set.uIcc 0 1) :=
    (an.deriv.continuousOn.comp (f := fun t : ℝ => (t : ℂ) * z) (by fun_prop) inc).mul
      continuousOn_const
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hd_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (dc.intervalIntegrable (μ := MeasureTheory.volume))
  refine hd_int.congr_fun ?_ measurableSet_Ioo
  intro t ht
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hn := hz.1
  dsimp only [d]
  rw [Q23.dg _ (inc t (by rw [Set.uIcc_of_le zero_le_one]; exact Set.Ioo_subset_Icc_self ht))
    (mul_ne_zero ht' hn)]
  field_simp

lemma complexLi2_conj_of_good {z : ℂ} (hz : Q23.Good z) :
    complexLi2 (starRingEnd ℂ z) = starRingEnd ℂ (complexLi2 z) := by
  rw [complexLi2, complexLi2, map_neg]
  congr 1
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (intervalIntegrable_complexLi2_of_good hz)
  change (∫ t : ℝ in (0 : ℝ)..1, Complex.log (1 - (t : ℂ) * starRingEnd ℂ z) / (t : ℂ)) =
    Complex.conjCLE.toContinuousLinearMap (∫ t : ℝ in (0 : ℝ)..1, Complex.log (1 - (t : ℂ) * z) / (t : ℂ))
  rw [← hcomm]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  dsimp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  rw [map_div₀, Complex.conj_ofReal]
  congr 1
  have hslit : 1 - (t : ℂ) * z ∈ Complex.slitPlane := by
    have hmem := Q23.slit hz
    have hsc := OAI.NumberTheory.Transcendence.Curves.Tangent.starConvex_slit Q23.pole 0 hmem
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have htz : (t : ℂ) * z ∈ OAI.NumberTheory.Transcendence.Curves.Tangent.slit Q23.pole 0 := by
      simpa [Complex.real_smul] using hsc
    simpa [Q23.pole, div_neg, sub_eq_add_neg, add_comm] using htz true (by simp [Q23.pole])
  have harg : (1 - (t : ℂ) * z).arg ≠ Real.pi := by
    intro hpi
    obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp hpi
    rcases Complex.mem_slitPlane_iff.mp hslit with h1 | h2
    · linarith
    · exact h2 him
  have h1 : 1 - (t : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (1 - (t : ℂ) * z) := by
    simp
  rw [h1, Complex.log_conj _ harg]

theorem blochWigner_conj (z : ℂ) : blochWigner (starRingEnd ℂ z) = - blochWigner z := by
  by_cases him : z.im = 0
  · have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hzx, Complex.conj_ofReal, blochWigner_ofReal, neg_zero]
  · have hz : Q23.Good z := Q23.good_im him
    rw [blochWigner, blochWigner, complexLi2_conj_of_good hz, Complex.conj_im, Complex.norm_conj]
    have h1 : 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) := by simp
    have harg : (1 - z).arg ≠ Real.pi := by
      intro hpi
      have him0 : (1 - z).im = 0 := (Complex.arg_eq_pi_iff.mp hpi).2
      simp at him0
      exact him him0
    rw [h1, Complex.arg_conj]
    simp [harg]
    ring

theorem blochWigner_inv {z : ℂ} (hz : z ≠ 0) : blochWigner z⁻¹ = - blochWigner z := by
  by_cases him : z.im = 0
  · have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hzx, ← Complex.ofReal_inv, blochWigner_ofReal, blochWigner_ofReal, neg_zero]
  · obtain ⟨u, hu, hux, huy, _, hbw2⟩ := Q23.direction z him
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hui : u.im ≠ 0 := by
      rw [huy]
      exact div_ne_zero (neg_ne_zero.mpr him) hr.ne'
    have hconj : starRingEnd ℂ ((‖z‖ : ℂ) * u) = z := by
      have h1 : starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have hu_eq : u = (‖z‖ : ℂ) * z⁻¹ := by
        have hre : u.re = ((‖z‖ : ℂ) * z⁻¹).re := by
          simp [Complex.inv_re, Complex.normSq_eq_norm_sq, hux]
          field_simp
        have him' : u.im = ((‖z‖ : ℂ) * z⁻¹).im := by
          simp [Complex.inv_im, Complex.normSq_eq_norm_sq, huy]
          field_simp
        exact Complex.ext hre him'
      rw [hu_eq, map_mul, map_mul, Complex.conj_ofReal, map_inv₀]
      have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hcz : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
      field_simp [hnorm, hcz]
      linear_combination -h1
    have hray := Q23.ray_bw hui hu hr
    rw [blochWigner_eq_bw, hbw2, hray, ← blochWigner_eq_bw]
    have hbc := blochWigner_conj ((‖z‖ : ℂ) * u)
    rw [hconj] at hbc
    linarith

/-! ## Section 4: Euler Reflection Identity & Bloch–Wigner 3-Cycle -/

private def slitDomain : Set ℂ := {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}

private lemma isOpen_slitDomain : IsOpen slitDomain :=
  Complex.isOpen_slitPlane.inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))

private lemma starConvex_slitDomain : StarConvex ℝ ((1 / 2 : ℝ) : ℂ) slitDomain := by
  intro z hz a b ha hb hab
  have ha_eq : a = 1 - b := by linarith
  have hval : (a • ((1 / 2 : ℝ) : ℂ) + b • z).re = a * (1 / 2) + b * z.re ∧
      (a • ((1 / 2 : ℝ) : ℂ) + b • z).im = b * z.im := by
    simp [Complex.real_smul]
  constructor
  · rw [Complex.mem_slitPlane_iff]
    by_cases hzim : z.im = 0
    · left
      have hzre : 0 < z.re := by
        rcases Complex.mem_slitPlane_iff.mp hz.1 with h | h
        · exact h
        · exact absurd hzim h
      rw [hval.1]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    · rcases hb.eq_or_lt with rfl | hb'
      · left; rw [hval.1]; linarith
      · right; rw [hval.2]; exact mul_ne_zero hb'.ne' hzim
  · rw [Complex.mem_slitPlane_iff]
    by_cases hzim : z.im = 0
    · left
      have hzre : z.re < 1 := by
        rcases Complex.mem_slitPlane_iff.mp hz.2 with h | h
        · simp at h; linarith
        · simp [hzim] at h
      simp only [Complex.sub_re, Complex.one_re, hval.1]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    · rcases hb.eq_or_lt with rfl | hb'
      · left; simp only [Complex.sub_re, Complex.one_re, hval.1]; linarith
      · right; simp only [Complex.sub_im, Complex.one_im, hval.2, zero_sub, neg_ne_zero]
        exact mul_ne_zero hb'.ne' hzim

private lemma isPreconnected_slitDomain : IsPreconnected slitDomain := by
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ slitDomain := by
    constructor <;> rw [Complex.mem_slitPlane_iff] <;> left <;> norm_num
  exact (starConvex_slitDomain.isPathConnected hhalf).isConnected.isPreconnected

lemma hasDerivAt_complexLi2 {z : ℂ} (hz : Q23.Good z) :
    HasDerivAt complexLi2 (-z⁻¹ * Complex.log (1 - z)) z := by
  have hopen : IsOpen {w : ℂ | Q23.Good w} :=
    isOpen_ne.inter (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))
  have heq : complexLi2 =ᶠ[𝓝 z] fun w => -Q23.g w := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [complexLi2_eq_li, Q23.gauge_integral hw, neg_neg]
  have han : AnalyticOnNhd ℂ Q23.g (OAI.NumberTheory.Transcendence.Curves.Tangent.slit Q23.pole 0) :=
    OAI.NumberTheory.Transcendence.Curves.Tangent.analytic_gauge _ _ [false, true]
  have hd : HasDerivAt Q23.g (z⁻¹ * Complex.log (1 - z)) z := by
    rw [← Q23.dg z (Q23.slit hz) hz.1]
    exact (han z (Q23.slit hz)).differentiableAt.hasDerivAt
  simpa using hd.neg.congr_of_eventuallyEq heq

lemma hasDerivAt_complexRogers {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (h1z : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt complexRogers (-(Complex.log (1 - z) / z + Complex.log z / (1 - z)) / 2) z := by
  have hgood : Q23.Good z := ⟨Complex.slitPlane_ne_zero hz, h1z⟩
  have hli := hasDerivAt_complexLi2 hgood
  have hlog1 : HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log hz
  have hlog2 : HasDerivAt (fun w : ℂ => Complex.log (1 - w)) (-(1 - z)⁻¹) z := by
    have h := (Complex.hasDerivAt_log h1z).comp z ((hasDerivAt_id z).const_sub 1)
    simpa [Function.comp_def] using h
  have hprod : HasDerivAt (fun w : ℂ => Complex.log w * Complex.log (1 - w) / 2)
      ((z⁻¹ * Complex.log (1 - z) + Complex.log z * -(1 - z)⁻¹) / 2) z :=
    (hlog1.mul hlog2).div_const 2
  have hsum : HasDerivAt complexRogers
      (-z⁻¹ * Complex.log (1 - z) + (z⁻¹ * Complex.log (1 - z) + Complex.log z * -(1 - z)⁻¹) / 2) z :=
    hli.add hprod
  convert hsum using 1
  ring

private lemma real_log_mul_log_one_sub_tendsto_zero :
    Tendsto (fun x : ℝ => Real.log x * Real.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_mul_log.tendsto 0
    simp only [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => Real.log (1 - x) / x) (𝓝[>] 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
      have h := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_sub 1)
      simpa [Function.comp_def] using h
    have hsl := hd.tendsto_slope_zero_right
    simp only [zero_add, sub_zero, Real.log_one, smul_eq_mul, inv_mul_eq_div] at hsl
    exact hsl
  have hprod : Tendsto (fun x : ℝ => (x * Real.log x) * (Real.log (1 - x) / x)) (𝓝[>] 0) (𝓝 (0 * (-1))) :=
    h1.mul h2
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp [hx0]

private lemma realRogers_tendsto_zero :
    Tendsto realRogers (𝓝[>] 0) (𝓝 0) := by
  have hint : Tendsto (fun x : ℝ => -(∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * x) / t)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / 2) (ε / 2))] with x hx
    have hx0 : 0 < x := hx.1
    have hx_half : x < 1 / 2 := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have hx_eps : x < ε / 2 := lt_of_lt_of_le hx.2 (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, abs_neg]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖Real.log (1 - t * x) / t‖ ≤ 2 * x := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht0 : 0 < t := ht.1
      have htx : t * x < 1 / 2 := by nlinarith [ht.2]
      have hpos : 0 < 1 - t * x := by linarith
      have hle0 : Real.log (1 - t * x) ≤ 0 :=
        Real.log_nonpos hpos.le (by nlinarith [ht0, hx0])
      have hge : -(2 * (t * x)) ≤ Real.log (1 - t * x) := by
        have hlb := Real.one_sub_inv_le_log_of_pos hpos
        have hinv : (1 - t * x)⁻¹ ≤ 1 + 2 * (t * x) := by
          rw [inv_le_iff_one_le_mul₀ hpos]
          nlinarith [mul_pos ht0 hx0, htx]
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, abs_of_nonpos hle0, div_le_iff₀ ht0]
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)] at hnorm
    linarith
  have hlog : Tendsto (fun x : ℝ => Real.log x * Real.log (1 - x) / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using real_log_mul_log_one_sub_tendsto_zero.div_const 2
  have hsum := hint.add hlog
  rw [add_zero] at hsum
  exact hsum

private lemma realLi2_eq_tsum {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    -(∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * y) / t) =
      ∑' n : ℕ, y ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
  symm
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  -- For each N, compare partial sum with the integral via finite geometric series
  have hdiff : ∀ N : ℕ,
      0 ≤ -(∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * y) / t) -
          ∑ k ∈ Finset.range N, y ^ (k + 1) / ((k + 1 : ℝ) ^ 2) ∧
      -(∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * y) / t) -
          ∑ k ∈ Finset.range N, y ^ (k + 1) / ((k + 1 : ℝ) ^ 2) ≤
          y ^ (N + 1) / (1 - y) := by
    intro N
    -- Step 1: express -Real.log (1 - t * y) / t for t ∈ (0, 1) using geometric sum
    have hgeom : ∀ t ∈ Ioo (0 : ℝ) 1,
        -Real.log (1 - t * y) / t =
          (∑ k ∈ Finset.range N, y ^ (k + 1) * t ^ k / (k + 1 : ℝ)) +
            (∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - s)) / t := by
      intro t ht
      have hty0 : 0 < t * y := mul_pos ht.1 hy0
      have hty1 : t * y < 1 := by nlinarith [ht.2]
      have hlog_eq : -Real.log (1 - t * y) = ∫ s : ℝ in (0 : ℝ)..(t * y), (1 - s)⁻¹ := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (t * y),
            HasDerivAt (fun u : ℝ => -Real.log (1 - u)) (1 - s)⁻¹ s := by
          intro s hs
          rw [Set.uIcc_of_le hty0.le] at hs
          have h1s : 1 - s ≠ 0 := by linarith [hs.2]
          have h := ((Real.hasDerivAt_log h1s).comp s ((hasDerivAt_id s).const_sub 1)).neg
          simpa [Function.comp_def, Pi.neg_def] using h
        have hc : ContinuousOn (fun s : ℝ => (1 - s)⁻¹) (Set.uIcc 0 (t * y)) := by
          rw [Set.uIcc_of_le hty0.le]
          intro s hs
          have h1s : 1 - s ≠ 0 := by linarith [hs.2]
          exact ((continuousAt_const.sub continuousAt_id).inv₀ h1s).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hc.intervalIntegrable (μ := MeasureTheory.volume))
        simpa using hftc.symm
      have hsplit : ∀ s ∈ Set.uIcc (0 : ℝ) (t * y),
          (1 - s)⁻¹ = (∑ k ∈ Finset.range N, s ^ k) + s ^ N / (1 - s) := by
        intro s hs
        rw [Set.uIcc_of_le hty0.le] at hs
        have h1s : 1 - s ≠ 0 := by linarith [hs.2]
        have hgs := geom_sum_mul_neg s N
        field_simp [h1s]
        linear_combination -hgs
      have hint1 : IntervalIntegrable (fun s : ℝ => ∑ k ∈ Finset.range N, s ^ k) MeasureTheory.volume 0 (t * y) :=
        (continuous_finsetSum _ fun k _ => continuous_pow k).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun s : ℝ => s ^ N / (1 - s)) MeasureTheory.volume 0 (t * y) := by
        have hc : ContinuousOn (fun s : ℝ => s ^ N / (1 - s)) (Set.uIcc 0 (t * y)) := by
          rw [Set.uIcc_of_le hty0.le]
          intro s hs
          have h1s : 1 - s ≠ 0 := by linarith [hs.2]
          exact (((continuous_pow N).continuousAt).div (continuousAt_const.sub continuousAt_id)
            h1s).continuousWithinAt
        exact hc.intervalIntegrable (μ := MeasureTheory.volume)
      have hsum_int : (∫ s : ℝ in (0 : ℝ)..(t * y), ∑ k ∈ Finset.range N, s ^ k) =
          ∑ k ∈ Finset.range N, (t * y) ^ (k + 1) / (k + 1 : ℝ) := by
        rw [intervalIntegral.integral_finsetSum (fun k _ => (continuous_pow k).intervalIntegrable _ _)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_pow]
        simp
      rw [hlog_eq, intervalIntegral.integral_congr hsplit,
        intervalIntegral.integral_add hint1 hint2, hsum_int, add_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have ht0 : t ≠ 0 := ht.1.ne'
      rw [mul_pow, pow_succ]
      field_simp [ht0]
    -- Step 2: integrate over t ∈ [0, 1]
    have hrem_int : IntervalIntegrable
        (fun t : ℝ => (∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - s)) / t) MeasureTheory.volume 0 1 := by
      -- Express as difference of two integrable functions on Ioo 0 1
      have hli_int : IntervalIntegrable (fun t : ℝ => -Real.log (1 - t * y) / t) MeasureTheory.volume 0 1 := by
        have hgood : Q23.Good (y : ℂ) := Q23.real_good ⟨hy0, hy1⟩
        have hc_int := intervalIntegrable_complexLi2_of_good hgood
        have hre : IntervalIntegrable (fun t : ℝ => (Complex.log (1 - (t : ℂ) * (y : ℂ)) / (t : ℂ)).re)
            MeasureTheory.volume 0 1 :=
          ⟨Complex.reCLM.integrable_comp hc_int.1, Complex.reCLM.integrable_comp hc_int.2⟩
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        have hre' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hre.neg
        refine hre'.congr_fun ?_ measurableSet_Ioo
        intro t ht
        have hpos : 0 ≤ 1 - t * y := by nlinarith [ht.2]
        have hcast : 1 - (t : ℂ) * (y : ℂ) = ((1 - t * y : ℝ) : ℂ) := by push_cast; rfl
        simp only [Pi.neg_apply, hcast, ← Complex.ofReal_log hpos, ← Complex.ofReal_div,
          Complex.ofReal_re, neg_div]
      have hpoly_int : IntervalIntegrable
          (fun t : ℝ => ∑ k ∈ Finset.range N, y ^ (k + 1) * t ^ k / (k + 1 : ℝ))
          MeasureTheory.volume 0 1 :=
        (continuous_finsetSum _ fun k _ =>
          (continuous_const.mul (continuous_pow k)).div_const _).intervalIntegrable _ _
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hsub := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hli_int.sub hpoly_int)
      refine hsub.congr_fun ?_ measurableSet_Ioo
      intro t ht
      have hg := hgeom t ht
      dsimp only [Pi.sub_apply]
      linarith
    have hpoly_int : IntervalIntegrable
        (fun t : ℝ => ∑ k ∈ Finset.range N, y ^ (k + 1) * t ^ k / (k + 1 : ℝ))
        MeasureTheory.volume 0 1 :=
      (continuous_finsetSum _ fun k _ =>
        (continuous_const.mul (continuous_pow k)).div_const _).intervalIntegrable _ _
    have hpoly_val : (∫ t : ℝ in (0 : ℝ)..1, ∑ k ∈ Finset.range N, y ^ (k + 1) * t ^ k / (k + 1 : ℝ)) =
        ∑ k ∈ Finset.range N, y ^ (k + 1) / ((k + 1 : ℝ) ^ 2) := by
      have hint_term : ∀ k ∈ Finset.range N,
          IntervalIntegrable (fun t : ℝ => y ^ (k + 1) * t ^ k / (k + 1 : ℝ)) MeasureTheory.volume 0 1 :=
        fun k _ => ((continuous_const.mul (continuous_pow k)).div_const _).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_term]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [div_eq_mul_inv, mul_right_comm _ _ ((k + 1 : ℝ)⁻¹)]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [sq]
      ring
    have hmain : -(∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * y) / t) =
        (∑ k ∈ Finset.range N, y ^ (k + 1) / ((k + 1 : ℝ) ^ 2)) +
          ∫ t : ℝ in (0 : ℝ)..1, (∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - s)) / t := by
      have hneg : -(∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * y) / t) =
          ∫ t : ℝ in (0 : ℝ)..1, -Real.log (1 - t * y) / t := by
        rw [← intervalIntegral.integral_neg]
        congr 1; funext t; ring
      rw [hneg, intervalIntegral.integral_congr_Ioo_of_le zero_le_one hgeom,
        intervalIntegral.integral_add hpoly_int hrem_int, hpoly_val]
    rw [hmain, add_sub_cancel_left]
    -- Step 3: bound the remainder integral between 0 and y^(N+1)/(1 - y)
    have hrem_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1,
        0 ≤ (∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - s)) / t := by
      intro t ht
      apply div_nonneg _ ht.1.le
      apply intervalIntegral.integral_nonneg (mul_pos ht.1 hy0).le
      intro s hs
      have h1s : 0 < 1 - s := by nlinarith [hs.2, ht.2]
      exact div_nonneg (pow_nonneg hs.1 N) h1s.le
    have hrem_upper : ∀ t ∈ Ioo (0 : ℝ) 1,
        (∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - s)) / t ≤ y ^ (N + 1) / (1 - y) := by
      intro t ht
      have hty0 : 0 < t * y := mul_pos ht.1 hy0
      have hint_s : IntervalIntegrable (fun s : ℝ => s ^ N / (1 - s)) MeasureTheory.volume 0 (t * y) := by
        have hc : ContinuousOn (fun s : ℝ => s ^ N / (1 - s)) (Set.uIcc 0 (t * y)) := by
          rw [Set.uIcc_of_le hty0.le]
          intro s hs
          have h1s : 1 - s ≠ 0 := by nlinarith [hs.2, ht.2]
          exact (((continuous_pow N).continuousAt).div (continuousAt_const.sub continuousAt_id)
            h1s).continuousWithinAt
        exact hc.intervalIntegrable (μ := MeasureTheory.volume)
      have hint_ub : IntervalIntegrable (fun s : ℝ => s ^ N / (1 - y)) MeasureTheory.volume 0 (t * y) :=
        ((continuous_pow N).div_const _).intervalIntegrable _ _
      have hle : (∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - s)) ≤
          ∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - y) := by
        apply intervalIntegral.integral_mono_on hty0.le hint_s hint_ub
        intro s hs
        have h1y : 0 < 1 - y := by linarith
        have hsy : s ≤ y := by nlinarith [hs.2, ht.2]
        exact div_le_div_of_nonneg_left (pow_nonneg hs.1 N) h1y (by linarith)
      have hub_val : (∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - y)) =
          (t * y) ^ (N + 1) / ((N + 1 : ℝ) * (1 - y)) := by
        rw [intervalIntegral.integral_div, integral_pow]
        simp [div_div]
      rw [hub_val] at hle
      have hdiv := div_le_div_of_nonneg_right hle ht.1.le
      refine hdiv.trans ?_
      have h1y : 0 < 1 - y := by linarith
      have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
      have htN : t ^ N ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      rw [mul_pow, pow_succ t N]
      have ht0 : t ≠ 0 := ht.1.ne'
      have hsimp : t ^ N * t * y ^ (N + 1) / ((N + 1 : ℝ) * (1 - y)) / t =
          (t ^ N / (N + 1 : ℝ)) * (y ^ (N + 1) / (1 - y)) := by
        field_simp [ht0]
      rw [hsimp]
      have hfrac : t ^ N / (N + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith [div_nonneg (pow_nonneg hy0.le (N + 1)) h1y.le]
    constructor
    · have h0 : (∫ _ : ℝ in (0 : ℝ)..1, (0 : ℝ)) ≤
          ∫ t : ℝ in (0 : ℝ)..1, (∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - s)) / t := by
        apply intervalIntegral.integral_mono_ae_restrict zero_le_one (intervalIntegrable_const) hrem_int
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
          MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr
            (MeasureTheory.measure_singleton (0 : ℝ))),
          MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr
            (MeasureTheory.measure_singleton (1 : ℝ)))] with t ht hne0 hne1
        exact hrem_nonneg t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne0), lt_of_le_of_ne ht.2 hne1⟩
      simpa using h0
    · have h1 : (∫ t : ℝ in (0 : ℝ)..1, (∫ s : ℝ in (0 : ℝ)..(t * y), s ^ N / (1 - s)) / t) ≤
          ∫ _ : ℝ in (0 : ℝ)..1, y ^ (N + 1) / (1 - y) := by
        apply intervalIntegral.integral_mono_ae_restrict zero_le_one hrem_int (intervalIntegrable_const)
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
          MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr
            (MeasureTheory.measure_singleton (0 : ℝ))),
          MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr
            (MeasureTheory.measure_singleton (1 : ℝ)))] with t ht hne0 hne1
        exact hrem_upper t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne0), lt_of_le_of_ne ht.2 hne1⟩
      simpa using h1
  -- Conclude via squeeze theorem as N → ∞
  have htend : Tendsto (fun N : ℕ => y ^ (N + 1) / (1 - y)) atTop (𝓝 0) := by
    have hp : Tendsto (fun N : ℕ => y ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hy0.le hy1).comp (tendsto_add_atTop_nat 1)
    simpa using hp.div_const (1 - y)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hdiff N
  have h2 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg hy0.le _) (by linarith))] at h2
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h1.1]
  linarith

private lemma realRogers_one_sub_tendsto :
    Tendsto (fun x : ℝ => realRogers (1 - x)) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  have hzeta : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := by
    have h0 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h0
    simpa using h0
  have htsum : Tendsto (fun x : ℝ => ∑' n : ℕ, (1 - x) ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    rw [← hzeta.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hzeta.summable (fun n => ?_) ?_
    · have h1 : Tendsto (fun x : ℝ => (1 - x) ^ (n + 1)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun x : ℝ => (1 - x) ^ (n + 1)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h1.div_const ((n + 1 : ℝ) ^ 2)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx n
      have h0 : 0 ≤ 1 - x := by linarith [hx.2]
      have h1 : 1 - x ≤ 1 := by linarith [hx.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (pow_le_one₀ h0 h1) (by positivity)
  have hint : Tendsto (fun x : ℝ => -(∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * (1 - x)) / t))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    refine htsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact (realLi2_eq_tsum (by linarith [hx.2]) (by linarith [hx.1])).symm
  have hlog : Tendsto (fun x : ℝ => Real.log (1 - x) * Real.log (1 - (1 - x)) / 2) (𝓝[>] 0) (𝓝 0) := by
    have h := real_log_mul_log_one_sub_tendsto_zero.div_const 2
    simp only [zero_div] at h
    refine h.congr (fun x => by simp [sub_sub_cancel, mul_comm])
  simpa [realRogers] using hint.add hlog

theorem complexRogers_add_one_sub {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (h1z : 1 - z ∈ Complex.slitPlane) :
    complexRogers z + complexRogers (1 - z) = (Real.pi : ℂ) ^ 2 / 6 := by
  let f : ℂ → ℂ := fun w => complexRogers w + complexRogers (1 - w)
  have hderiv : ∀ w ∈ slitDomain, HasDerivAt f 0 w := by
    intro w hw
    have h1 := hasDerivAt_complexRogers hw.1 hw.2
    have h2 : HasDerivAt (fun u : ℂ => complexRogers (1 - u))
        (-(Complex.log (1 - (1 - w)) / (1 - w) + Complex.log (1 - w) / (1 - (1 - w))) / 2 * (-1)) w := by
      have h := (hasDerivAt_complexRogers hw.2 (by simpa using hw.1)).comp w ((hasDerivAt_id w).const_sub 1)
      simpa [Function.comp_def] using h
    convert h1.add h2 using 1
    rw [sub_sub_cancel]
    ring
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ slitDomain := by
    constructor <;> rw [Complex.mem_slitPlane_iff] <;> left <;> norm_num
  have hconst : ∀ w ∈ slitDomain, f w = f ((1 / 2 : ℝ) : ℂ) := fun w hw =>
    isOpen_slitDomain.is_const_of_deriv_eq_zero isPreconnected_slitDomain
      (fun u hu => (hderiv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hderiv u hu).deriv) hw hhalf
  have hval : f ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by
    have ht1 : Tendsto (fun x : ℝ => f (x : ℂ)) (𝓝[>] 0) (𝓝 (f ((1 / 2 : ℝ) : ℂ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hmem : (x : ℂ) ∈ slitDomain := by
        constructor
        · rw [Complex.mem_slitPlane_iff]; left; simpa using hx.1
        · rw [Complex.mem_slitPlane_iff]; left; simp; linarith [hx.2]
      exact (hconst (x : ℂ) hmem).symm
    have ht2 : Tendsto (fun x : ℝ => f (x : ℂ)) (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
      have hreal : Tendsto (fun x : ℝ => realRogers x + realRogers (1 - x))
          (𝓝[>] 0) (𝓝 (0 + Real.pi ^ 2 / 6)) :=
        realRogers_tendsto_zero.add realRogers_one_sub_tendsto
      rw [zero_add] at hreal
      have hc : Tendsto (fun x : ℝ => ((realRogers x + realRogers (1 - x) : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (((Real.pi ^ 2 / 6 : ℝ) : ℂ))) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      have hcast : (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) = (Real.pi : ℂ) ^ 2 / 6 := by push_cast; rfl
      rw [hcast] at hc
      refine hc.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 := Q23.rogers_real hx
      have h2 := Q23.rogers_real h1x
      simp only [f, complexRogers_eq_rogers, realRogers_eq_R]
      rw [h1, show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl, h2]
      push_cast; rfl
    exact tendsto_nhds_unique ht1 ht2
  exact (hconst z ⟨hz, h1z⟩).trans hval

theorem blochWigner_one_sub {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    blochWigner (1 - z) = - blochWigner z := by
  have _ := hz0
  have _ := hz1
  by_cases him : z.im = 0
  · have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hzx, show (1 : ℂ) - (z.re : ℂ) = ((1 - z.re : ℝ) : ℂ) by push_cast; rfl,
      blochWigner_ofReal, blochWigner_ofReal, neg_zero]
  · have hz : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr him)
    have h1z : 1 - z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using him))
    have hsum := congrArg Complex.im (complexRogers_add_one_sub hz h1z)
    have hpi : ((Real.pi : ℂ) ^ 2 / 6).im = 0 := by
      have : ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [hpi] at hsum
    have hbw : (complexRogers z + complexRogers (1 - z)).im =
        blochWigner z + blochWigner (1 - z) := by
      simp only [complexRogers, blochWigner, Complex.add_im, Complex.div_ofNat_im,
        Complex.mul_im, Complex.log_re, Complex.log_im, sub_sub_cancel]
      ring
    rw [hbw] at hsum
    linarith

theorem blochWigner_orbit3 {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (c : Fin 3) :
    blochWigner (orbit3C z c) = blochWigner z := by
  fin_cases c
  · rfl
  · change blochWigner (1 - z⁻¹) = blochWigner z
    rw [blochWigner_one_sub (inv_ne_zero hz0) (fun h => hz1 (inv_eq_one.mp h)),
      blochWigner_inv hz0, neg_neg]
  · change blochWigner (1 - z)⁻¹ = blochWigner z
    rw [blochWigner_inv (sub_ne_zero.mpr hz1.symm), blochWigner_one_sub hz0 hz1, neg_neg]

/-! ## Section 5: `wedgeQ` Algebra & Neumann–Yang 3-Cycle Invariance -/

lemma wedgeQ_self (a : ℂ) : wedgeQ a a = 0 := by
  simp [wedgeQ]

lemma wedgeQ_swap (a b : ℂ) : wedgeQ b a = -wedgeQ a b := by
  simp [wedgeQ]

lemma wedgeQ_add_left (a₁ a₂ b : ℂ) : wedgeQ (a₁ + a₂) b = wedgeQ a₁ b + wedgeQ a₂ b := by
  simp only [wedgeQ, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

lemma wedgeQ_add_right (a b₁ b₂ : ℂ) : wedgeQ a (b₁ + b₂) = wedgeQ a b₁ + wedgeQ a b₂ := by
  simp only [wedgeQ, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

lemma wedgeQ_sub_left (a₁ a₂ b : ℂ) : wedgeQ (a₁ - a₂) b = wedgeQ a₁ b - wedgeQ a₂ b := by
  simp only [wedgeQ, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

lemma wedgeQ_sub_right (a b₁ b₂ : ℂ) : wedgeQ a (b₁ - b₂) = wedgeQ a b₁ - wedgeQ a b₂ := by
  simp only [wedgeQ, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

lemma wedgeQ_neg_left (a b : ℂ) : wedgeQ (-a) b = -wedgeQ a b := by
  simp only [wedgeQ, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

lemma wedgeQ_neg_right (a b : ℂ) : wedgeQ a (-b) = -wedgeQ a b := by
  simp only [wedgeQ, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

lemma wedgeQ_rat_left (q : ℚ) (b : ℂ) : wedgeQ (q : ℂ) b = wedgeQ 1 ((q : ℂ) * b) := by
  have hq : (q : ℂ) = q • (1 : ℂ) := by rw [Rat.smul_def, mul_one]
  have hqb : (q : ℂ) * b = q • b := by rw [Rat.smul_def]
  simp only [wedgeQ]
  rw [hqb, hq, TensorProduct.smul_tmul, ← TensorProduct.smul_tmul q b 1]

lemma wedgeQ_rat_right (a : ℂ) (q : ℚ) : wedgeQ a (q : ℂ) = -wedgeQ 1 ((q : ℂ) * a) := by
  rw [← neg_neg (wedgeQ a (q : ℂ)), ← wedgeQ_swap, wedgeQ_rat_left]

lemma wedgeQ_one_rat (q : ℚ) : wedgeQ 1 (q : ℂ) = 0 := by
  have hq : (q : ℂ) = q • (1 : ℂ) := by rw [Rat.smul_def, mul_one]
  simp only [wedgeQ]
  rw [hq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]

private lemma complex_arg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.arg w = Real.arccos (w.re / ‖w‖) := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  rw [← Complex.cos_arg hw0, Real.arccos_cos (Complex.arg_nonneg_iff.mpr hw.le) (Complex.arg_le_pi w)]

private lemma complex_log_tendsto_of_neg_upper {r : ℝ} (hr : r < 0) :
    Tendsto (fun ε : ℝ => Complex.log ((r : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (Complex.log (r : ℂ))) := by
  have hnorm_lim : Tendsto (fun ε : ℝ => ‖(r : ℂ) + (ε : ℂ) * Complex.I‖)
      (𝓝[>] 0) (𝓝 ‖(r : ℂ)‖) := by
    have hc : Continuous (fun ε : ℝ => ‖(r : ℂ) + (ε : ℂ) * Complex.I‖) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hre : Tendsto (fun ε : ℝ => (Complex.log ((r : ℂ) + (ε : ℂ) * Complex.I)).re)
      (𝓝[>] 0) (𝓝 (Complex.log (r : ℂ)).re) := by
    simp_rw [Complex.log_re]
    have hr0 : ‖(r : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hr.ne)
    exact (Real.continuousAt_log hr0).tendsto.comp hnorm_lim
  have him : Tendsto (fun ε : ℝ => (Complex.log ((r : ℂ) + (ε : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (Complex.log (r : ℂ)).im) := by
    simp_rw [Complex.log_im]
    rw [Complex.arg_ofReal_of_neg hr]
    have hdiv : Tendsto (fun ε : ℝ => r / ‖(r : ℂ) + (ε : ℂ) * Complex.I‖) (𝓝[>] 0) (𝓝 (-1)) := by
      have hr0 : ‖(r : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hr.ne)
      have h1 : Tendsto (fun ε : ℝ => r / ‖(r : ℂ) + (ε : ℂ) * Complex.I‖) (𝓝[>] 0) (𝓝 (r / ‖(r : ℂ)‖)) :=
        tendsto_const_nhds.div hnorm_lim hr0
      have hval : r / ‖(r : ℂ)‖ = -1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr]
        field_simp [hr.ne]
      rwa [hval] at h1
    have harccos : Tendsto (fun ε : ℝ => Real.arccos (r / ‖(r : ℂ) + (ε : ℂ) * Complex.I‖))
        (𝓝[>] 0) (𝓝 Real.pi) := by
      rw [← Real.arccos_neg_one]
      exact (Real.continuous_arccos.tendsto (-1)).comp hdiv
    refine harccos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have him_pos : 0 < ((r : ℂ) + (ε : ℂ) * Complex.I).im := by simpa using hε
    rw [complex_arg_of_im_pos him_pos]
    simp
  have hpair := hre.prodMk_nhds him
  have hmk : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
  have hcomp := (hmk.tendsto ((Complex.log (r : ℂ)).re, (Complex.log (r : ℂ)).im)).comp hpair
  simpa [Function.comp_def, Complex.re_add_im] using hcomp

private lemma norm_complex_log_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w)‖ ≤ 6 * ‖w‖ := by
  have hnorm_lo : 1 / 2 ≤ ‖1 - w‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at h1
    linarith
  have hnorm_hi : ‖1 - w‖ ≤ 1 + ‖w‖ := by
    simpa [norm_one] using norm_sub_le (1 : ℂ) w
  have hre_bound : |Real.log ‖1 - w‖| ≤ 2 * ‖w‖ := by
    rw [abs_le]
    constructor
    · have hpos : 0 < 1 - ‖w‖ := by linarith
      have h1 : Real.log (1 - ‖w‖) ≤ Real.log ‖1 - w‖ :=
        Real.log_le_log hpos (by
          have := norm_sub_norm_le (1 : ℂ) w
          rw [norm_one] at this; linarith)
      have hlb := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : (1 - ‖w‖)⁻¹ ≤ 1 + 2 * ‖w‖ := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith [norm_nonneg w]
      linarith
    · have hle := Real.log_le_sub_one_of_pos (by linarith [norm_nonneg w] : 0 < 1 + ‖w‖)
      exact (Real.log_le_log (by linarith) hnorm_hi).trans (by linarith [norm_nonneg w])
  have him_bound : |(1 - w).arg| ≤ 4 * ‖w‖ := by
    have hre_pos : 1 / 2 ≤ (1 - w).re := by
      have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have := (abs_le.mp habs).2
      simp; linarith
    have hsin : |Real.sin (1 - w).arg| ≤ 2 * ‖w‖ := by
      rw [Complex.sin_arg, abs_div, abs_of_pos (by linarith : 0 < ‖1 - w‖)]
      have him_le : |(1 - w).im| ≤ ‖w‖ := by
        simpa using Complex.abs_im_le_norm w
      rw [div_le_iff₀ (by linarith : 0 < ‖1 - w‖)]
      nlinarith [norm_nonneg w]
    have harg_half : |(1 - w).arg| ≤ Real.pi / 2 := by
      have hpos : 0 < (1 - w).re := by linarith
      exact Complex.abs_arg_le_pi_div_two_iff.mpr hpos.le
    have hpi_le : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hsin_ge : 2 / Real.pi * |(1 - w).arg| ≤ |Real.sin (1 - w).arg| := by
      have h0 : 0 ≤ |(1 - w).arg| := abs_nonneg _
      have h := Real.mul_le_sin h0 harg_half
      have heq : Real.sin |(1 - w).arg| = |Real.sin (1 - w).arg| := by
        rcases le_total 0 (1 - w).arg with hge | hle'
        · rw [abs_of_nonneg hge,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge
              (by linarith [Real.pi_pos, (abs_le.mp harg_half).2]))]
        · have hneg_sin : 0 ≤ Real.sin (-(1 - w).arg) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle')
              (by linarith [Real.pi_pos, (abs_le.mp harg_half).1])
          rw [abs_of_nonpos hle', ← abs_neg (Real.sin _), ← Real.sin_neg, abs_of_nonneg hneg_sin]
      rwa [← heq]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1 : |(1 - w).arg| ≤ Real.pi / 2 * |Real.sin (1 - w).arg| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have h2 := mul_le_mul_of_nonneg_left hsin_ge hpi_pos.le
      have h3 : Real.pi * (2 / Real.pi * |(1 - w).arg|) = 2 * |(1 - w).arg| := by
        field_simp [hpi_pos.ne']
      linarith
    nlinarith [abs_nonneg (Real.sin (1 - w).arg)]
  have hle : ‖Complex.log (1 - w)‖ ≤ |(Complex.log (1 - w)).re| + |(Complex.log (1 - w)).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  rw [Complex.log_re, Complex.log_im] at hle
  linarith

private lemma complexLi2_tendsto_of_gt_one {y : ℝ} (hy : 1 < y) :
    Tendsto (fun ε : ℝ => complexLi2 ((y : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (complexLi2 (y : ℂ))) := by
  rw [complexLi2]
  simp only [complexLi2]
  apply Tendsto.neg
  have hypos : 0 < y := by linarith
  set c : ℝ := (4 * (y + 1))⁻¹
  have hc0 : 0 < c := inv_pos.mpr (by linarith)
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let bound : ℝ → ℝ := fun t =>
    if t ≤ c then 6 * (y + 1)
    else 4 * (y + 1) * (|Real.log (1 - t * y)| + Real.log (y + 2) + Real.pi)
  have hbound_int : IntervalIntegrable bound MeasureTheory.volume 0 1 := by
    have hb1 : IntervalIntegrable bound MeasureTheory.volume 0 c := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le]
      refine (MeasureTheory.integrableOn_const (C := 6 * (y + 1))
        (hs := measure_Ioc_lt_top.ne)).congr_fun ?_ measurableSet_Ioc
      intro t ht
      simp [bound, ht.2]
    have hb2 : IntervalIntegrable bound MeasureTheory.volume c 1 := by
      have hlog : IntervalIntegrable (fun t : ℝ => Real.log (1 - t * y)) MeasureTheory.volume c 1 := by
        have h1' : IntervalIntegrable (fun u : ℝ => Real.log (1 - u)) MeasureTheory.volume (c * y) (1 * y) := by
          simpa [sub_sub_cancel] using
            (intervalIntegral.intervalIntegrable_log' (a := 1 - 1 * y) (b := 1 - c * y)).symm.comp_sub_left 1
        have h2' : IntervalIntegrable (fun t : ℝ => Real.log (1 - y * t)) MeasureTheory.volume c 1 := by
          simpa [mul_comm, mul_div_cancel_left₀ _ hypos.ne', div_self hypos.ne'] using
            h1'.comp_mul_left (c := y)
        simpa [mul_comm] using h2'
      have hint : IntervalIntegrable
          (fun t : ℝ => 4 * (y + 1) * (|Real.log (1 - t * y)| + Real.log (y + 2) + Real.pi))
          MeasureTheory.volume c 1 :=
        ((hlog.abs.add intervalIntegrable_const).add intervalIntegrable_const).const_mul _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc1.le]
      have hint' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc1.le).mp hint
      refine hint'.congr_fun ?_ measurableSet_Ioc
      intro t ht
      simp [bound, not_le.mpr ht.1]
    exact hb1.trans hb2
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := Set.mem_Ioi.mp hε
    have him_ne : ((y : ℂ) - (ε : ℂ) * Complex.I).im ≠ 0 := by simp; linarith
    have hint := intervalIntegrable_complexLi2_of_good (Q23.good_im him_ne)
    rw [Set.uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton y⁻¹)] with t hty_ne ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    have hwnorm : ‖(y : ℂ) - (ε : ℂ) * Complex.I‖ ≤ y + 1 := by
      calc ‖(y : ℂ) - (ε : ℂ) * Complex.I‖
          ≤ ‖(y : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = y + ε := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hypos, abs_of_pos hε.1]
        _ ≤ y + 1 := by linarith [hε.2]
    by_cases htc : t ≤ c
    · simp only [bound, htc, ↓reduceIte]
      have htw : ‖(t : ℂ) * ((y : ℂ) - (ε : ℂ) * Complex.I)‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        have h1 : t * ‖(y : ℂ) - (ε : ℂ) * Complex.I‖ ≤ c * (y + 1) :=
          mul_le_mul htc hwnorm (norm_nonneg _) hc0.le
        have h2 : c * (y + 1) = 1 / 4 := by simp [c]; field_simp
        linarith
      have hlog := norm_complex_log_one_sub_le htw
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, div_le_iff₀ ht0]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hlog
      nlinarith
    · simp only [bound, htc, ↓reduceIte]
      push Not at htc
      set z : ℂ := 1 - (t : ℂ) * ((y : ℂ) - (ε : ℂ) * Complex.I)
      have hz_re : z.re = 1 - t * y := by simp [z]
      have hz_norm_lo : |1 - t * y| ≤ ‖z‖ := by
        rw [← hz_re]; exact Complex.abs_re_le_norm z
      have hz_norm_hi : ‖z‖ ≤ y + 2 := by
        calc ‖z‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * ((y : ℂ) - (ε : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ = 1 + t * ‖(y : ℂ) - (ε : ℂ) * Complex.I‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
          _ ≤ 1 + 1 * (y + 1) := by
              have := mul_le_mul ht.2 hwnorm (norm_nonneg _) zero_le_one
              linarith
          _ = y + 2 := by ring
      have h1ty_ne : 1 - t * y ≠ 0 := by
        intro h0
        apply hty_ne
        have : t * y = 1 := by linarith
        exact eq_inv_of_mul_eq_one_left this
      have hre_le : |Real.log ‖z‖| ≤ |Real.log (1 - t * y)| + Real.log (y + 2) := by
        have hpos_lo : 0 < |1 - t * y| := abs_pos.mpr h1ty_ne
        have hpos_z : 0 < ‖z‖ := lt_of_lt_of_le hpos_lo hz_norm_lo
        by_cases h1 : 1 ≤ ‖z‖
        · rw [abs_of_nonneg (Real.log_nonneg h1)]
          have := Real.log_le_log hpos_z hz_norm_hi
          linarith [abs_nonneg (Real.log (1 - t * y))]
        · push Not at h1
          rw [abs_of_nonpos (Real.log_nonpos hpos_z.le h1.le)]
          have h2 : Real.log |1 - t * y| ≤ Real.log ‖z‖ := Real.log_le_log hpos_lo hz_norm_lo
          rw [Real.log_abs] at h2
          have h3 : -Real.log (1 - t * y) ≤ |Real.log (1 - t * y)| := neg_le_abs _
          have h4 : 0 ≤ Real.log (y + 2) := Real.log_nonneg (by linarith)
          linarith
      have hlog_le : ‖Complex.log z‖ ≤ |Real.log (1 - t * y)| + Real.log (y + 2) + Real.pi := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
        rw [Complex.log_re, Complex.log_im] at h1
        have h2 : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
        linarith
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      have ht_inv : t⁻¹ ≤ 4 * (y + 1) := by
        have : c⁻¹ = 4 * (y + 1) := by simp [c]
        rw [← this]
        exact inv_anti₀ hc0 htc.le
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul ht_inv hlog_le (norm_nonneg _) (by linarith)
  · filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton y⁻¹)] with t hty_ne ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    apply Tendsto.div_const
    have hrew : ∀ ε : ℝ, 1 - (t : ℂ) * ((y : ℂ) - (ε : ℂ) * Complex.I) =
        ((1 - t * y : ℝ) : ℂ) + ((t * ε : ℝ) : ℂ) * Complex.I := by
      intro ε; push_cast; ring
    simp_rw [hrew]
    have hcast : 1 - (t : ℂ) * (y : ℂ) = ((1 - t * y : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    rcases lt_or_gt_of_ne (show 1 - t * y ≠ 0 from fun h0 =>
        hty_ne (eq_inv_of_mul_eq_one_left (by linarith))) with hneg | hpos
    · have ht_tend : Tendsto (fun ε : ℝ => t * ε) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ => t * ε) := continuous_const.mul continuous_id
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact mul_pos ht0 hε
      exact (complex_log_tendsto_of_neg_upper hneg).comp ht_tend
    · have hslit : ((1 - t * y : ℝ) : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hpos))
      have hcont : ContinuousAt Complex.log ((1 - t * y : ℝ) : ℂ) :=
        (Complex.hasDerivAt_log hslit).continuousAt
      have hlim : Tendsto (fun ε : ℝ => ((1 - t * y : ℝ) : ℂ) + ((t * ε : ℝ) : ℂ) * Complex.I)
          (𝓝[>] 0) (𝓝 ((1 - t * y : ℝ) : ℂ)) := by
        have hc : Continuous (fun ε : ℝ => ((1 - t * y : ℝ) : ℂ) + ((t * ε : ℝ) : ℂ) * Complex.I) := by
          fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hcont.tendsto.comp hlim

private lemma complexRogers_tendsto_of_gt_one {y : ℝ} (hy : 1 < y) :
    Tendsto (fun ε : ℝ => complexRogers ((y : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (complexRogers (y : ℂ))) := by
  have hli := complexLi2_tendsto_of_gt_one hy
  have hlog1 : Tendsto (fun ε : ℝ => Complex.log ((y : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (Complex.log (y : ℂ))) := by
    have hslit : (y : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have hc : Continuous (fun ε : ℝ => (y : ℂ) - (ε : ℂ) * Complex.I) := by fun_prop
    exact (Complex.hasDerivAt_log hslit).continuousAt.tendsto.comp
      (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hlog2 : Tendsto (fun ε : ℝ => Complex.log (1 - ((y : ℂ) - (ε : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 (Complex.log (1 - (y : ℂ)))) := by
    have hrew : ∀ ε : ℝ, 1 - ((y : ℂ) - (ε : ℂ) * Complex.I) =
        ((1 - y : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by intro ε; push_cast; ring
    have hcast : 1 - (y : ℂ) = ((1 - y : ℝ) : ℂ) := by push_cast; rfl
    simp_rw [hrew, hcast]
    exact complex_log_tendsto_of_neg_upper (by linarith)
  exact hli.add ((hlog1.mul hlog2).div_const 2)

private lemma complexRogers_tendsto_of_neg {x : ℝ} (hx : x < 0) :
    Tendsto (fun ε : ℝ => complexRogers ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (complexRogers (x : ℂ))) := by
  have hgood : Q23.Good (x : ℂ) :=
    ⟨Complex.ofReal_ne_zero.mpr hx.ne, Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))⟩
  have hli : Tendsto (fun ε : ℝ => complexLi2 ((x : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (complexLi2 (x : ℂ))) := by
    have hcont : ContinuousAt complexLi2 (x : ℂ) :=
      (hasDerivAt_complexLi2 hgood).continuousAt
    have hc : Continuous (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
    exact hcont.tendsto.comp (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hlog1 := complex_log_tendsto_of_neg_upper hx
  have hlog2 : Tendsto (fun ε : ℝ => Complex.log (1 - ((x : ℂ) + (ε : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 (Complex.log (1 - (x : ℂ)))) := by
    have hslit : 1 - (x : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have hc : Continuous (fun ε : ℝ => 1 - ((x : ℂ) + (ε : ℂ) * Complex.I)) := by fun_prop
    exact (Complex.hasDerivAt_log hslit).continuousAt.tendsto.comp
      (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  exact hli.add ((hlog1.mul hlog2).div_const 2)

theorem complexRogers_add_one_sub_all {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    complexRogers z + complexRogers (1 - z) = (Real.pi : ℂ) ^ 2 / 6 := by
  by_cases him : z.im = 0
  · have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    set x : ℝ := z.re
    have hx0 : x ≠ 0 := fun h => hz0 (by rw [hzx, h]; simp)
    have hx1 : x ≠ 1 := fun h => hz1 (by rw [hzx, h]; simp)
    rw [hzx]
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have h1 : Tendsto (fun ε : ℝ =>
          complexRogers ((x : ℂ) + (ε : ℂ) * Complex.I) +
            complexRogers (1 - ((x : ℂ) + (ε : ℂ) * Complex.I)))
          (𝓝[>] 0) (𝓝 (complexRogers (x : ℂ) + complexRogers (1 - (x : ℂ)))) := by
        have ha := complexRogers_tendsto_of_neg hx_neg
        have hb := complexRogers_tendsto_of_gt_one (y := 1 - x) (by linarith)
        have hrew : ∀ ε : ℝ, 1 - ((x : ℂ) + (ε : ℂ) * Complex.I) =
            ((1 - x : ℝ) : ℂ) - (ε : ℂ) * Complex.I := by intro ε; push_cast; ring
        have hcast : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
        simp_rw [hrew, hcast]
        exact ha.add hb
      have h2 : Tendsto (fun ε : ℝ =>
          complexRogers ((x : ℂ) + (ε : ℂ) * Complex.I) +
            complexRogers (1 - ((x : ℂ) + (ε : ℂ) * Complex.I)))
          (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := Set.mem_Ioi.mp hε
        have hz' : (x : ℂ) + (ε : ℂ) * Complex.I ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
        have h1z' : 1 - ((x : ℂ) + (ε : ℂ) * Complex.I) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
        exact (complexRogers_add_one_sub hz' h1z').symm
      exact tendsto_nhds_unique h1 h2
    · rcases lt_or_gt_of_ne hx1 with hx_lt1 | hx_gt1
      · exact complexRogers_add_one_sub
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx_pos)))
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith)))
      · have h1 : Tendsto (fun ε : ℝ =>
            complexRogers ((x : ℂ) - (ε : ℂ) * Complex.I) +
              complexRogers (1 - ((x : ℂ) - (ε : ℂ) * Complex.I)))
            (𝓝[>] 0) (𝓝 (complexRogers (x : ℂ) + complexRogers (1 - (x : ℂ)))) := by
          have ha := complexRogers_tendsto_of_gt_one hx_gt1
          have hb := complexRogers_tendsto_of_neg (x := 1 - x) (by linarith)
          have hrew : ∀ ε : ℝ, 1 - ((x : ℂ) - (ε : ℂ) * Complex.I) =
              ((1 - x : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by intro ε; push_cast; ring
          have hcast : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
          simp_rw [hrew, hcast]
          exact ha.add hb
        have h2 : Tendsto (fun ε : ℝ =>
            complexRogers ((x : ℂ) - (ε : ℂ) * Complex.I) +
              complexRogers (1 - ((x : ℂ) - (ε : ℂ) * Complex.I)))
            (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε0 : 0 < ε := Set.mem_Ioi.mp hε
          have hz' : (x : ℂ) - (ε : ℂ) * Complex.I ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
          have h1z' : 1 - ((x : ℂ) - (ε : ℂ) * Complex.I) ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
          exact (complexRogers_add_one_sub hz' h1z').symm
        exact tendsto_nhds_unique h1 h2
  · exact complexRogers_add_one_sub
      (Complex.mem_slitPlane_iff.mpr (Or.inr him))
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using him)))

theorem nyWedgeGen_one_sub {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    nyWedgeGen (1 - z) = -nyWedgeGen z := by
  apply eq_neg_of_add_eq_zero_left
  simp only [nyWedgeGen, sub_sub_cancel]
  have h1 : wedgeQ (Complex.log (1 - z) / (2 * Real.pi * Complex.I))
      (Complex.log z / (2 * Real.pi * Complex.I)) +
      wedgeQ (Complex.log z / (2 * Real.pi * Complex.I))
      (Complex.log (1 - z) / (2 * Real.pi * Complex.I)) = 0 := by
    rw [wedgeQ_swap, neg_add_cancel]
  have h2 : wedgeQ 1 (complexRogers (1 - z) / (2 * (Real.pi : ℂ) ^ 2)) +
      wedgeQ 1 (complexRogers z / (2 * (Real.pi : ℂ) ^ 2)) = 0 := by
    rw [← wedgeQ_add_right, ← add_div, add_comm, complexRogers_add_one_sub_all hz0 hz1]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrat : ((Real.pi : ℂ) ^ 2 / 6) / (2 * (Real.pi : ℂ) ^ 2) = ((1 / 12 : ℚ) : ℂ) := by
      push_cast; field_simp [hpi]; ring
    rw [hrat, wedgeQ_one_rat]
  calc
    _ = (wedgeQ (Complex.log (1 - z) / (2 * Real.pi * Complex.I))
          (Complex.log z / (2 * Real.pi * Complex.I)) +
          wedgeQ (Complex.log z / (2 * Real.pi * Complex.I))
          (Complex.log (1 - z) / (2 * Real.pi * Complex.I))) +
        (wedgeQ 1 (complexRogers (1 - z) / (2 * (Real.pi : ℂ) ^ 2)) +
          wedgeQ 1 (complexRogers z / (2 * (Real.pi : ℂ) ^ 2))) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

private lemma complex_log_one_sub_inv_upper {z : ℂ} (hz : 0 < z.im) :
    Complex.log (1 - z⁻¹) = Complex.log (1 - z) - Complex.log z + (Real.pi : ℂ) * Complex.I := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h1z0 : 1 - z ≠ 0 := fun h => by
    have : z = 1 := sub_eq_zero.mp h |>.symm
    rw [this] at hz; simp at hz
  have hexp : Complex.exp (Complex.log (1 - z) - Complex.log z + (Real.pi : ℂ) * Complex.I) =
      1 - z⁻¹ := by
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log h1z0, Complex.exp_log hz0,
      Complex.exp_pi_mul_I]
    field_simp [hz0]
    ring
  rw [← hexp, Complex.log_exp]
  · simp only [Complex.add_im, Complex.sub_im, Complex.log_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    have hargz : 0 < z.arg ∧ z.arg < Real.pi :=
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) (fun h0 => by
        have := (Complex.arg_eq_zero_iff.mp h0.symm).2; linarith),
       lt_of_le_of_ne (Complex.arg_le_pi z) (fun hpi => by
        have := (Complex.arg_eq_pi_iff.mp hpi).2; linarith)⟩
    have harg1z : -Real.pi < (1 - z).arg ∧ (1 - z).arg < 0 := by
      have him_neg : (1 - z).im < 0 := by simp; linarith
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr him_neg⟩
    linarith
  · simp only [Complex.add_im, Complex.sub_im, Complex.log_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    have hargz : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) (fun h0 => by
      have := (Complex.arg_eq_zero_iff.mp h0.symm).2; linarith)
    have harg1z : (1 - z).arg < 0 := Complex.arg_neg_iff.mpr (by simp; linarith)
    linarith

private lemma complexRogers_add_inv_upper {z : ℂ} (hz : 0 < z.im) :
    complexRogers z + complexRogers z⁻¹ =
      (Real.pi : ℂ) * Complex.I / 2 * Complex.log z + (Real.pi : ℂ) ^ 2 / 3 := by
  let H : Set ℂ := {w : ℂ | 0 < w.im}
  have hopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hconv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    have hu' : 0 < u.im := hu
    have hv' : 0 < v.im := hv
    have : (a • u + b • v).im = a * u.im + b * v.im := by simp [Complex.real_smul]
    change 0 < (a • u + b • v).im
    rw [this]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  let f : ℂ → ℂ := fun w =>
    complexRogers w + complexRogers w⁻¹ - (Real.pi : ℂ) * Complex.I / 2 * Complex.log w
  have hderiv : ∀ w ∈ H, HasDerivAt f 0 w := by
    intro w hw
    have hw_im : 0 < w.im := hw
    have hw0 : w ≠ 0 := fun h => by rw [h] at hw_im; simp at hw_im
    have h1w0 : 1 - w ≠ 0 := fun h => by
      have : w = 1 := (sub_eq_zero.mp h).symm
      rw [this] at hw_im; simp at hw_im
    have hw_slit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hw_im.ne')
    have h1w_slit : 1 - w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    have hwinv_im : (w⁻¹).im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hw_im) (Complex.normSq_pos.mpr hw0)
    have hwinv_slit : w⁻¹ ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr hwinv_im.ne)
    have h1winv_slit : 1 - w⁻¹ ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; exact ⟨hw_im.ne', hw0⟩))
    have hd1 := hasDerivAt_complexRogers hw_slit h1w_slit
    have hd2 : HasDerivAt (fun u : ℂ => complexRogers u⁻¹)
        (-(Complex.log (1 - w⁻¹) / w⁻¹ + Complex.log w⁻¹ / (1 - w⁻¹)) / 2 * (-(w ^ 2)⁻¹)) w := by
      have h := (hasDerivAt_complexRogers hwinv_slit h1winv_slit).comp w (hasDerivAt_inv hw0)
      simpa [Function.comp_def] using h
    have hd3 : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) * Complex.I / 2 * Complex.log u)
        ((Real.pi : ℂ) * Complex.I / 2 * w⁻¹) w :=
      (Complex.hasDerivAt_log hw_slit).const_mul _
    have hlog_inv : Complex.log w⁻¹ = -Complex.log w :=
      Complex.log_inv w (fun hpi => by
        have := (Complex.arg_eq_pi_iff.mp hpi).2; linarith)
    have hlog_1inv := complex_log_one_sub_inv_upper hw_im
    convert (hd1.add hd2).sub hd3 using 1
    rw [hlog_inv, hlog_1inv]
    have h1winv_eq : 1 - w⁻¹ = -(1 - w) / w := by field_simp [hw0]; ring
    rw [h1winv_eq]
    field_simp [hw0, h1w0]
    ring
  -- Evaluate at ζ = 1/2 + i * √3 / 2 (satisfies ζ⁻¹ = 1 - ζ and log ζ = i * π / 3)
  let ζ : ℂ := ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  have hζ_mem : ζ ∈ H := by
    change 0 < ζ.im
    simp only [ζ, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    positivity
  have hζ_inv : ζ⁻¹ = 1 - ζ := by
    have hmul : ζ * (1 - ζ) = 1 := by
      apply Complex.ext
      · simp [ζ, Complex.mul_re]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · simp [ζ, Complex.mul_im]; ring
    exact inv_eq_of_mul_eq_one_right hmul
  have hζ_log : Complex.log ζ = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    have hexp : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ζ := by
      rw [Complex.exp_mul_I]
      have hc : Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
      have hs : Complex.sin ((Real.pi / 3 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sin, Real.sin_pi_div_three]
      rw [hc, hs]
    rw [← hexp, Complex.log_exp]
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  have hconst : f z = f ζ :=
    hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
      (fun u hu => (hderiv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hderiv u hu).deriv) hz hζ_mem
  have hfζ : f ζ = (Real.pi : ℂ) ^ 2 / 3 := by
    have hζ_im : 0 < ζ.im := hζ_mem
    simp only [f, hζ_inv, hζ_log]
    rw [complexRogers_add_one_sub
      (Complex.mem_slitPlane_iff.mpr (Or.inr hζ_im.ne'))
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith)))]
    push_cast
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -((Real.pi : ℂ) ^ 2 / 6) * hi2
  have hfz : f z = (Real.pi : ℂ) ^ 2 / 3 := hconst.trans hfζ
  simp only [f] at hfz
  linear_combination hfz

private lemma nyWedgeGen_inv_upper {z : ℂ} (hz : 0 < z.im) :
    nyWedgeGen z⁻¹ = -nyWedgeGen z := by
  apply eq_neg_of_add_eq_zero_left
  set τ : ℂ := 2 * Real.pi * Complex.I
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hτ : τ ≠ 0 := by
    simp only [τ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hlog_inv : Complex.log z⁻¹ = -Complex.log z :=
    Complex.log_inv z (fun hpi' => by have := (Complex.arg_eq_pi_iff.mp hpi').2; linarith)
  have hlog_1inv := complex_log_one_sub_inv_upper hz
  have hpi_div : (Real.pi : ℂ) * Complex.I / τ = ((1 / 2 : ℚ) : ℂ) := by
    simp only [τ]; push_cast; field_simp [hpi, Complex.I_ne_zero]
  have hw1 : wedgeQ (Complex.log z⁻¹ / τ) (Complex.log (1 - z⁻¹) / τ) =
      -wedgeQ (Complex.log z / τ) (Complex.log (1 - z) / τ) +
        wedgeQ 1 (Complex.log z / (2 * τ)) := by
    rw [hlog_inv, hlog_1inv, neg_div, add_div, sub_div, hpi_div, wedgeQ_neg_left,
      wedgeQ_add_right, wedgeQ_sub_right, wedgeQ_self, sub_zero,
      wedgeQ_rat_right, neg_add, neg_neg]
    congr 2
    push_cast; ring
  have hrog := complexRogers_add_inv_upper hz
  have hw2 : wedgeQ 1 (complexRogers z⁻¹ / (2 * (Real.pi : ℂ) ^ 2)) +
      wedgeQ 1 (complexRogers z / (2 * (Real.pi : ℂ) ^ 2)) =
      -wedgeQ 1 (Complex.log z / (2 * τ)) := by
    rw [← wedgeQ_add_right, ← add_div, add_comm, hrog, add_div, wedgeQ_add_right]
    have hrat : ((Real.pi : ℂ) ^ 2 / 3) / (2 * (Real.pi : ℂ) ^ 2) = ((1 / 6 : ℚ) : ℂ) := by
      push_cast; field_simp [hpi]; ring
    rw [hrat, wedgeQ_one_rat, add_zero, ← wedgeQ_neg_right]
    congr 1
    simp only [τ]
    field_simp [hpi, Complex.I_ne_zero]
    linear_combination Complex.log z * Complex.I_sq
  simp only [nyWedgeGen]
  change (wedgeQ (Complex.log z⁻¹ / τ) (Complex.log (1 - z⁻¹) / τ) +
      wedgeQ 1 (complexRogers z⁻¹ / (2 * (Real.pi : ℂ) ^ 2))) +
    (wedgeQ (Complex.log z / τ) (Complex.log (1 - z) / τ) +
      wedgeQ 1 (complexRogers z / (2 * (Real.pi : ℂ) ^ 2))) = 0
  rw [hw1]
  calc
    _ = (-wedgeQ (Complex.log z / τ) (Complex.log (1 - z) / τ) +
          wedgeQ (Complex.log z / τ) (Complex.log (1 - z) / τ)) +
        (wedgeQ 1 (Complex.log z / (2 * τ)) +
          (wedgeQ 1 (complexRogers z⁻¹ / (2 * (Real.pi : ℂ) ^ 2)) +
            wedgeQ 1 (complexRogers z / (2 * (Real.pi : ℂ) ^ 2)))) := by abel
    _ = 0 := by rw [neg_add_cancel, zero_add, hw2, add_neg_cancel]

private lemma nyWedgeGen_inv_lower {z : ℂ} (hz : z.im < 0) :
    nyWedgeGen z⁻¹ = -nyWedgeGen z := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hinv_im : 0 < (z⁻¹).im := by
    rw [Complex.inv_im]
    exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr hz0)
  have h := nyWedgeGen_inv_upper hinv_im
  rw [inv_inv] at h
  exact neg_eq_iff_eq_neg.mp h.symm

theorem nyWedgeGen_inv {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    nyWedgeGen z⁻¹ = -nyWedgeGen z := by
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · exact nyWedgeGen_inv_lower hlt
  · have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [heq])
    set x : ℝ := z.re
    have hx0 : x ≠ 0 := fun h => hz0 (by rw [hzx, h]; simp)
    have hx1 : x ≠ 1 := fun h => hz1 (by rw [hzx, h]; simp)
    rw [hzx]
    set τ : ℂ := 2 * Real.pi * Complex.I
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    -- Helper for x ∈ (0, 1)
    have hIoo : ∀ u : ℝ, 0 < u → u < 1 → nyWedgeGen ((u : ℂ)⁻¹) = -nyWedgeGen (u : ℂ) := by
      intro u hu0 hu1
      set y : ℝ := u⁻¹
      have hy1 : 1 < y := one_lt_inv₀ hu0 |>.mpr hu1
      have hrog_sum : complexRogers (u : ℂ) + complexRogers (y : ℂ) =
          (Real.pi : ℂ) * Complex.I / 2 * Complex.log (u : ℂ) + (Real.pi : ℂ) ^ 2 / 3 := by
        let w : ℝ → ℂ := fun ε => ((y : ℂ) - (ε : ℂ) * Complex.I)⁻¹
        have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 (u : ℂ)) := by
          have hc : ContinuousAt (fun ε : ℝ => ((y : ℂ) - (ε : ℂ) * Complex.I)⁻¹) 0 := by
            have hyne : (y : ℂ) - (0 : ℂ) * Complex.I ≠ 0 := by
              simp [y, Complex.ofReal_ne_zero.mpr hu0.ne']
            exact ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt).inv₀ hyne
          have hval : ((y : ℂ) - ((0 : ℝ) : ℂ) * Complex.I)⁻¹ = (u : ℂ) := by
            simp [y]
          rw [← hval]
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        have hu_slit : (u : ℂ) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hu0))
        have h1u_slit : 1 - (u : ℂ) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
        have h1 : Tendsto (fun ε : ℝ => complexRogers (w ε) + complexRogers (w ε)⁻¹)
            (𝓝[>] 0) (𝓝 (complexRogers (u : ℂ) + complexRogers (y : ℂ))) := by
          have ha := (hasDerivAt_complexRogers hu_slit h1u_slit).continuousAt.tendsto.comp hw_lim
          have hb := complexRogers_tendsto_of_gt_one hy1
          refine ha.add (hb.congr fun ε => by simp [w])
        have h2 : Tendsto (fun ε : ℝ => complexRogers (w ε) + complexRogers (w ε)⁻¹)
            (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * Complex.I / 2 * Complex.log (u : ℂ) + (Real.pi : ℂ) ^ 2 / 3)) := by
          have hlog_lim := (Complex.hasDerivAt_log hu_slit).continuousAt.tendsto.comp hw_lim
          have hrhs : Tendsto (fun ε : ℝ =>
              (Real.pi : ℂ) * Complex.I / 2 * Complex.log (w ε) + (Real.pi : ℂ) ^ 2 / 3)
              (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * Complex.I / 2 * Complex.log (u : ℂ) + (Real.pi : ℂ) ^ 2 / 3)) :=
            (hlog_lim.const_mul _).add tendsto_const_nhds
          refine hrhs.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε0 : 0 < ε := Set.mem_Ioi.mp hε
          have hw_im : 0 < (w ε).im := by
            simp only [w, Complex.inv_im]
            have hne : (y : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := by
              intro h0
              have := congrArg Complex.im h0
              simp at this; linarith
            have him_neg : ((y : ℂ) - (ε : ℂ) * Complex.I).im < 0 := by simp; linarith
            exact div_pos (neg_pos.mpr him_neg) (Complex.normSq_pos.mpr hne)
          exact (complexRogers_add_inv_upper hw_im).symm
        exact tendsto_nhds_unique h1 h2
      apply eq_neg_of_add_eq_zero_left
      have hcast_y : (u : ℂ)⁻¹ = (y : ℂ) := by simp [y]
      rw [hcast_y]
      have hlog_y : Complex.log (y : ℂ) = -Complex.log (u : ℂ) := by
        rw [← Complex.ofReal_log hu0.le, ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ y)]
        simp [y, Real.log_inv]
      have hlog_1y : Complex.log (1 - (y : ℂ)) =
          Complex.log (1 - (u : ℂ)) - Complex.log (u : ℂ) + (Real.pi : ℂ) * Complex.I := by
        have h1y_neg : 1 - y < 0 := by linarith
        have hcast1 : 1 - (y : ℂ) = ((1 - y : ℝ) : ℂ) := by push_cast; rfl
        have hcast2 : 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast1, hcast2, ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ 1 - u),
          ← Complex.ofReal_log hu0.le]
        apply Complex.ext
        · rw [Complex.log_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h1y_neg]
          have hrel : -(1 - y) = (1 - u) / u := by simp [y]; field_simp [hu0.ne']
          rw [hrel, Real.log_div (by linarith) hu0.ne']
          simp
        · rw [Complex.log_im, Complex.arg_ofReal_of_neg h1y_neg]
          simp
      have hpi_div : (Real.pi : ℂ) * Complex.I / τ = ((1 / 2 : ℚ) : ℂ) := by
        simp only [τ]; push_cast; field_simp [hpi, Complex.I_ne_zero]
      have hw1 : wedgeQ (Complex.log (y : ℂ) / τ) (Complex.log (1 - (y : ℂ)) / τ) =
          -wedgeQ (Complex.log (u : ℂ) / τ) (Complex.log (1 - (u : ℂ)) / τ) +
            wedgeQ 1 (Complex.log (u : ℂ) / (2 * τ)) := by
        rw [hlog_y, hlog_1y, neg_div, add_div, sub_div, hpi_div, wedgeQ_neg_left,
          wedgeQ_add_right, wedgeQ_sub_right, wedgeQ_self, sub_zero,
          wedgeQ_rat_right, neg_add, neg_neg]
        congr 2
        push_cast; ring
      have hw2 : wedgeQ 1 (complexRogers (y : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) +
          wedgeQ 1 (complexRogers (u : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) =
          -wedgeQ 1 (Complex.log (u : ℂ) / (2 * τ)) := by
        rw [← wedgeQ_add_right, ← add_div, add_comm, hrog_sum, add_div, wedgeQ_add_right]
        have hrat : ((Real.pi : ℂ) ^ 2 / 3) / (2 * (Real.pi : ℂ) ^ 2) = ((1 / 6 : ℚ) : ℂ) := by
          push_cast; field_simp [hpi]; ring
        rw [hrat, wedgeQ_one_rat, add_zero, ← wedgeQ_neg_right]
        congr 1
        simp only [τ]
        field_simp [hpi, Complex.I_ne_zero]
        linear_combination Complex.log (u : ℂ) * Complex.I_sq
      simp only [nyWedgeGen]
      change (wedgeQ (Complex.log (y : ℂ) / τ) (Complex.log (1 - (y : ℂ)) / τ) +
          wedgeQ 1 (complexRogers (y : ℂ) / (2 * (Real.pi : ℂ) ^ 2))) +
        (wedgeQ (Complex.log (u : ℂ) / τ) (Complex.log (1 - (u : ℂ)) / τ) +
          wedgeQ 1 (complexRogers (u : ℂ) / (2 * (Real.pi : ℂ) ^ 2))) = 0
      rw [hw1]
      calc
        _ = (-wedgeQ (Complex.log (u : ℂ) / τ) (Complex.log (1 - (u : ℂ)) / τ) +
              wedgeQ (Complex.log (u : ℂ) / τ) (Complex.log (1 - (u : ℂ)) / τ)) +
            (wedgeQ 1 (Complex.log (u : ℂ) / (2 * τ)) +
              (wedgeQ 1 (complexRogers (y : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) +
                wedgeQ 1 (complexRogers (u : ℂ) / (2 * (Real.pi : ℂ) ^ 2)))) := by abel
        _ = 0 := by rw [neg_add_cancel, zero_add, hw2, add_neg_cancel]
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · -- Case x < 0: take z_ε = x + i*ε ∈ H⁺, ε → 0⁺
      have hxi_neg : x⁻¹ < 0 := inv_lt_zero.mpr hx_neg
      have hrog_sum : complexRogers (x : ℂ) + complexRogers ((x : ℂ)⁻¹) =
          τ * Complex.log (1 - (x : ℂ)⁻¹) / 2 +
            (Real.pi : ℂ) * Complex.I / 2 * Complex.log (x : ℂ) + (Real.pi : ℂ) ^ 2 / 3 := by
        let w : ℝ → ℂ := fun ε => (x : ℂ) + (ε : ℂ) * Complex.I
        have hgood_inv : Q23.Good ((x : ℂ)⁻¹) :=
          ⟨inv_ne_zero (Complex.ofReal_ne_zero.mpr hx0),
           Complex.mem_slitPlane_iff.mpr (Or.inl (by
             have : (1 - (x : ℂ)⁻¹).re = 1 - x⁻¹ := by
               rw [← Complex.ofReal_inv]; simp
             linarith))⟩
        have hwinv_lim : Tendsto (fun ε : ℝ => (w ε)⁻¹) (𝓝[>] 0) (𝓝 ((x : ℂ)⁻¹)) := by
          have hc : ContinuousAt (fun ε : ℝ => ((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹) 0 :=
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).inv₀
              (by simp [hx0])
          simpa [w] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hli_inv : Tendsto (fun ε : ℝ => complexLi2 (w ε)⁻¹) (𝓝[>] 0) (𝓝 (complexLi2 (x : ℂ)⁻¹)) :=
          (hasDerivAt_complexLi2 hgood_inv).continuousAt.tendsto.comp hwinv_lim
        have hlog1_inv : Tendsto (fun ε : ℝ => Complex.log (w ε)⁻¹)
            (𝓝[>] 0) (𝓝 (-Complex.log (x : ℂ))) := by
          have h := (complex_log_tendsto_of_neg_upper hx_neg).neg
          refine h.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε0 : 0 < ε := Set.mem_Ioi.mp hε
          have him_pos : 0 < (w ε).im := by simp [w]; exact hε0
          exact (Complex.log_inv (w ε) (fun hpi' => by
            have := (Complex.arg_eq_pi_iff.mp hpi').2; linarith)).symm
        have hlog2_inv : Tendsto (fun ε : ℝ => Complex.log (1 - (w ε)⁻¹))
            (𝓝[>] 0) (𝓝 (Complex.log (1 - (x : ℂ)⁻¹))) := by
          have hcont : ContinuousAt (fun u : ℂ => Complex.log (1 - u)) ((x : ℂ)⁻¹) :=
            (Complex.hasDerivAt_log hgood_inv.2).continuousAt.comp
              (continuous_const.sub continuous_id).continuousAt
          exact hcont.tendsto.comp hwinv_lim
        have hlog_neg_eq : -Complex.log (x : ℂ) = Complex.log ((x : ℂ)⁻¹) - τ := by
          rw [← Complex.ofReal_inv]
          apply Complex.ext
          · simp only [Complex.neg_re, Complex.sub_re, Complex.log_re, Complex.norm_real,
              Real.norm_eq_abs, abs_of_neg hx_neg, abs_of_neg hxi_neg, τ]
            rw [show -(x⁻¹) = (-x)⁻¹ by ring, Real.log_inv]
            simp
          · simp only [Complex.neg_im, Complex.sub_im, Complex.log_im,
              Complex.arg_ofReal_of_neg hx_neg, Complex.arg_ofReal_of_neg hxi_neg, τ]
            simp; ring
        have hrog_inv_lim : Tendsto (fun ε : ℝ => complexRogers (w ε)⁻¹)
            (𝓝[>] 0) (𝓝 (complexRogers ((x : ℂ)⁻¹) - τ * Complex.log (1 - (x : ℂ)⁻¹) / 2)) := by
          have h := hli_inv.add ((hlog1_inv.mul hlog2_inv).div_const 2)
          rw [hlog_neg_eq] at h
          have heq : complexLi2 (x : ℂ)⁻¹ + (Complex.log (x : ℂ)⁻¹ - τ) * Complex.log (1 - (x : ℂ)⁻¹) / 2 =
              complexRogers (x : ℂ)⁻¹ - τ * Complex.log (1 - (x : ℂ)⁻¹) / 2 := by
            simp only [complexRogers]; ring
          rwa [heq] at h
        have h1 := (complexRogers_tendsto_of_neg hx_neg).add hrog_inv_lim
        have h2 : Tendsto (fun ε : ℝ => complexRogers (w ε) + complexRogers (w ε)⁻¹)
            (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * Complex.I / 2 * Complex.log (x : ℂ) + (Real.pi : ℂ) ^ 2 / 3)) := by
          have hrhs := ((complex_log_tendsto_of_neg_upper hx_neg).const_mul
            ((Real.pi : ℂ) * Complex.I / 2)).add (tendsto_const_nhds (x := (Real.pi : ℂ) ^ 2 / 3))
          refine hrhs.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε0 : 0 < ε := Set.mem_Ioi.mp hε
          exact (complexRogers_add_inv_upper (by simp; exact hε0)).symm
        have heq := tendsto_nhds_unique h1 h2
        linear_combination heq
      apply eq_neg_of_add_eq_zero_left
      have hlog_xi : Complex.log ((x : ℂ)⁻¹) = -Complex.log (x : ℂ) + τ := by
        rw [← Complex.ofReal_inv]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.neg_re, Complex.log_re, Complex.norm_real,
            Real.norm_eq_abs, abs_of_neg hx_neg, abs_of_neg hxi_neg, τ]
          rw [show -(x⁻¹) = (-x)⁻¹ by ring, Real.log_inv]
          simp
        · simp only [Complex.add_im, Complex.neg_im, Complex.log_im,
            Complex.arg_ofReal_of_neg hx_neg, Complex.arg_ofReal_of_neg hxi_neg, τ]
          simp; ring
      have hlog_1xi : Complex.log (1 - (x : ℂ)⁻¹) =
          Complex.log (1 - (x : ℂ)) - Complex.log (x : ℂ) + (Real.pi : ℂ) * Complex.I := by
        have hcast1 : 1 - (x : ℂ)⁻¹ = ((1 - x⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        have hcast2 : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast1, hcast2, ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ 1 - x⁻¹),
          ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ 1 - x)]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.log_re,
            Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx_neg, Complex.mul_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
          have hrel : 1 - x⁻¹ = (1 - x) / (-x) := by field_simp [hx0]; ring
          rw [hrel, Real.log_div (by linarith) (by linarith)]
          ring
        · simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.log_im,
            Complex.arg_ofReal_of_neg hx_neg, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_sub]
          ring
      have hpi_div : (Real.pi : ℂ) * Complex.I / τ = ((1 / 2 : ℚ) : ℂ) := by
        simp only [τ]; push_cast; field_simp [hpi, Complex.I_ne_zero]
      have hτ_ne : τ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hw1 : wedgeQ (Complex.log (x : ℂ)⁻¹ / τ) (Complex.log (1 - (x : ℂ)⁻¹) / τ) =
          -wedgeQ (Complex.log (x : ℂ) / τ) (Complex.log (1 - (x : ℂ)) / τ) +
            wedgeQ 1 (Complex.log (x : ℂ) / (2 * τ)) +
            wedgeQ 1 (Complex.log (1 - (x : ℂ)⁻¹) / τ) := by
        rw [hlog_xi, add_div, div_self hτ_ne, wedgeQ_add_left]
        congr 1
        rw [hlog_1xi, neg_div, add_div, sub_div, hpi_div, wedgeQ_neg_left,
          wedgeQ_add_right, wedgeQ_sub_right, wedgeQ_self, sub_zero,
          wedgeQ_rat_right, neg_add, neg_neg]
        congr 2
        push_cast; ring
      have hw2 : wedgeQ 1 (complexRogers (x : ℂ)⁻¹ / (2 * (Real.pi : ℂ) ^ 2)) +
          wedgeQ 1 (complexRogers (x : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) =
          -wedgeQ 1 (Complex.log (1 - (x : ℂ)⁻¹) / τ) -
            wedgeQ 1 (Complex.log (x : ℂ) / (2 * τ)) := by
        rw [← wedgeQ_add_right, ← add_div, add_comm, hrog_sum, add_div, add_div,
          wedgeQ_add_right, wedgeQ_add_right]
        have hrat : ((Real.pi : ℂ) ^ 2 / 3) / (2 * (Real.pi : ℂ) ^ 2) = ((1 / 6 : ℚ) : ℂ) := by
          push_cast; field_simp [hpi]; ring
        rw [hrat, wedgeQ_one_rat, add_zero,
          sub_eq_add_neg (-wedgeQ 1 (Complex.log (1 - (x : ℂ)⁻¹) / τ))]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [← wedgeQ_neg_right]
          congr 1
          set L : ℂ := Complex.log (1 - (x : ℂ)⁻¹)
          simp only [τ]
          field_simp [hpi, Complex.I_ne_zero]
          linear_combination L * Complex.I_sq
        · rw [← wedgeQ_neg_right]
          congr 1
          simp only [τ]
          field_simp [hpi, Complex.I_ne_zero]
          linear_combination Complex.log (x : ℂ) * Complex.I_sq
      simp only [nyWedgeGen]
      change (wedgeQ (Complex.log (x : ℂ)⁻¹ / τ) (Complex.log (1 - (x : ℂ)⁻¹) / τ) +
          wedgeQ 1 (complexRogers (x : ℂ)⁻¹ / (2 * (Real.pi : ℂ) ^ 2))) +
        (wedgeQ (Complex.log (x : ℂ) / τ) (Complex.log (1 - (x : ℂ)) / τ) +
          wedgeQ 1 (complexRogers (x : ℂ) / (2 * (Real.pi : ℂ) ^ 2))) = 0
      rw [hw1]
      calc
        _ = (-wedgeQ (Complex.log (x : ℂ) / τ) (Complex.log (1 - (x : ℂ)) / τ) +
              wedgeQ (Complex.log (x : ℂ) / τ) (Complex.log (1 - (x : ℂ)) / τ)) +
            (wedgeQ 1 (Complex.log (x : ℂ) / (2 * τ)) +
              wedgeQ 1 (Complex.log (1 - (x : ℂ)⁻¹) / τ) +
              (wedgeQ 1 (complexRogers (x : ℂ)⁻¹ / (2 * (Real.pi : ℂ) ^ 2)) +
                wedgeQ 1 (complexRogers (x : ℂ) / (2 * (Real.pi : ℂ) ^ 2)))) := by abel
        _ = 0 := by rw [neg_add_cancel, zero_add, hw2]; abel
    · rcases lt_or_gt_of_ne hx1 with hx_lt1 | hx_gt1
      · exact hIoo x hx_pos hx_lt1
      · have h := hIoo x⁻¹ (inv_pos.mpr hx_pos) (inv_lt_one_of_one_lt₀ hx_gt1)
        rw [Complex.ofReal_inv, inv_inv] at h
        exact neg_eq_iff_eq_neg.mp h.symm
  · exact nyWedgeGen_inv_upper hgt

theorem nyWedgeGen_orbit3 {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (c : Fin 3) :
    nyWedgeGen (orbit3C z c) = nyWedgeGen z := by
  fin_cases c
  · rfl
  · change nyWedgeGen (1 - z⁻¹) = nyWedgeGen z
    rw [nyWedgeGen_one_sub (inv_ne_zero hz0) (fun h => hz1 (inv_eq_one.mp h)),
      nyWedgeGen_inv hz0 hz1, neg_neg]
  · change nyWedgeGen (1 - z)⁻¹ = nyWedgeGen z
    rw [nyWedgeGen_inv (sub_ne_zero.mpr hz1.symm) (by
        intro h; exact hz0 (by linear_combination -h)),
      nyWedgeGen_one_sub hz0 hz1, neg_neg]

/-! ## Section 6: Five-Term Identities for `nyWedgeGen` and `blochWigner` -/

private lemma exists_orbit3C_mem_slitDomain {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ∃ c : Fin 3, orbit3C w c ∈ slitDomain := by
  by_cases him : w.im = 0
  · have hwx : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
    set r : ℝ := w.re
    have hr0 : r ≠ 0 := fun h => hw0 (by rw [hwx, h]; simp)
    have hr1 : r ≠ 1 := fun h => hw1 (by rw [hwx, h]; simp)
    rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
    · refine ⟨2, ?_⟩
      change (1 - w)⁻¹ ∈ slitDomain
      rw [hwx]
      have hcast : (1 - (r : ℂ))⁻¹ = (((1 - r)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      have hpos : 0 < (1 - r)⁻¹ := inv_pos.mpr (by linarith)
      have hlt1 : (1 - r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl ?_),
        Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
      · rw [Complex.ofReal_re]; exact hpos
      · rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith
    · rcases lt_or_gt_of_ne hr1 with hr_lt1 | hr_gt1
      · refine ⟨0, ?_⟩
        change w ∈ slitDomain
        rw [hwx]
        exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hr_pos)),
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))⟩
      · refine ⟨1, ?_⟩
        change 1 - w⁻¹ ∈ slitDomain
        rw [hwx]
        have hcast : 1 - (r : ℂ)⁻¹ = ((1 - r⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]
        have hpos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt1)
        have hlt1 : 1 - r⁻¹ < 1 := by linarith [inv_pos.mpr hr_pos]
        refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl ?_),
          Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
        · rw [Complex.ofReal_re]; exact hpos
        · rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith
  · refine ⟨0, ?_⟩
    change w ∈ slitDomain
    exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inr him),
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using him))⟩

private lemma isPreconnected_compl_three (y : ℂ) :
    IsPreconnected (({0, 1, y} : Set ℂ)ᶜ) := by
  let S : Set ℂ := ({0, 1, y} : Set ℂ)ᶜ
  -- Show any two points p, q ∈ S can be joined by two segments in S through a point r ∈ S
  have hjoin : ∀ p ∈ S, ∀ q ∈ S, ∃ r ∈ S, segment ℝ p r ⊆ S ∧ segment ℝ r q ⊆ S := by
    intro p hp q hq
    set M : ℝ := max (max 0 y.im) (max p.im q.im) + 1
    have hM0 : 0 < M := by dsimp only [M]; linarith [le_max_left (0 : ℝ) y.im, le_max_left (max (0 : ℝ) y.im) (max p.im q.im)]
    have hMy : y.im < M := by dsimp only [M]; linarith [le_max_right (0 : ℝ) y.im, le_max_left (max (0 : ℝ) y.im) (max p.im q.im)]
    have hMp : p.im < M := by dsimp only [M]; linarith [le_max_left p.im q.im, le_max_right (max (0 : ℝ) y.im) (max p.im q.im)]
    have hMq : q.im < M := by dsimp only [M]; linarith [le_max_right p.im q.im, le_max_right (max (0 : ℝ) y.im) (max p.im q.im)]
    -- For each (u, w) with u ∈ {p, q} and w ∈ {0, 1, y}, at most one real a puts w on segment u (a + iM)
    let bad (u w : ℂ) : Set ℝ := {a : ℝ | w ∈ segment ℝ u ((a : ℂ) + (M : ℂ) * Complex.I)}
    have hbad_sub : ∀ u w : ℂ, u ≠ w → u.im < M → (bad u w).Subsingleton := by
      intro u w huw huM a₁ ha₁ a₂ ha₂
      obtain ⟨s₁, t₁, hs₁, ht₁, hst₁, h1⟩ := ha₁
      obtain ⟨s₂, t₂, hs₂, ht₂, hst₂, h2⟩ := ha₂
      have ht1_pos : t₁ ≠ 0 := by
        intro h0; subst h0
        have hs1 : s₁ = 1 := by linarith
        subst hs1; simp at h1; exact huw h1
      have ht2_pos : t₂ ≠ 0 := by
        intro h0; subst h0
        have hs2 : s₂ = 1 := by linarith
        subst hs2; simp at h2; exact huw h2
      have him1 : s₁ * u.im + t₁ * M = w.im := by
        have := congrArg Complex.im h1
        simpa [Complex.real_smul] using this
      have him2 : s₂ * u.im + t₂ * M = w.im := by
        have := congrArg Complex.im h2
        simpa [Complex.real_smul] using this
      have ht_eq : t₁ = t₂ := by
        have h1' : (1 - t₁) * u.im + t₁ * M = w.im := by rwa [show s₁ = 1 - t₁ by linarith] at him1
        have h2' : (1 - t₂) * u.im + t₂ * M = w.im := by rwa [show s₂ = 1 - t₂ by linarith] at him2
        have hdiff : (t₁ - t₂) * (M - u.im) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with h | h
        · linarith
        · linarith
      have hs_eq : s₁ = s₂ := by linarith
      have hre1 : s₁ * u.re + t₁ * a₁ = w.re := by
        have := congrArg Complex.re h1
        simpa [Complex.real_smul] using this
      have hre2 : s₂ * u.re + t₂ * a₂ = w.re := by
        have := congrArg Complex.re h2
        simpa [Complex.real_smul] using this
      rw [hs_eq, ht_eq] at hre1
      have : t₂ * (a₁ - a₂) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ht2_pos
      · linarith
    have hp0 : p ≠ 0 := fun h => hp (by simp [h])
    have hp1 : p ≠ 1 := fun h => hp (by simp [h])
    have hpy : p ≠ y := fun h => hp (by simp [h])
    have hq0 : q ≠ 0 := fun h => hq (by simp [h])
    have hq1 : q ≠ 1 := fun h => hq (by simp [h])
    have hqy : q ≠ y := fun h => hq (by simp [h])
    let B : Set ℝ := bad p 0 ∪ bad p 1 ∪ bad p y ∪ bad q 0 ∪ bad q 1 ∪ bad q y
    have hB_fin : B.Finite :=
      (((((hbad_sub p 0 hp0 hMp).finite.union (hbad_sub p 1 hp1 hMp).finite).union
        (hbad_sub p y hpy hMp).finite).union (hbad_sub q 0 hq0 hMq).finite).union
        (hbad_sub q 1 hq1 hMq).finite).union (hbad_sub q y hqy hMq).finite
    obtain ⟨a, ha⟩ := (Set.infinite_univ.sdiff hB_fin).nonempty
    have ha' : a ∉ B := ha.2
    let r : ℂ := (a : ℂ) + (M : ℂ) * Complex.I
    have hr_im : r.im = M := by simp [r]
    have hrS : r ∈ S := by
      intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h
      · rw [h] at hr_im; simp at hr_im; linarith
      · rw [h] at hr_im; simp at hr_im; linarith
      · rw [h] at hr_im; linarith
    refine ⟨r, hrS, ?_, ?_⟩
    · intro z hz hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ha' (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz)))))
      · exact ha' (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))
      · exact ha' (Or.inl (Or.inl (Or.inl (Or.inr hz))))
    · intro z hz hmem
      rw [segment_symm] at hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ha' (Or.inl (Or.inl (Or.inr hz)))
      · exact ha' (Or.inl (Or.inr hz))
      · exact ha' (Or.inr hz)
  -- A set where every pair of points is joined by two segments is preconnected
  intro U V hU hV hsub hSU hSV
  obtain ⟨p, hpS, hpU⟩ := hSU
  obtain ⟨q, hqS, hqV⟩ := hSV
  obtain ⟨r, hrS, hpr, hrq⟩ := hjoin p hpS q hqS
  have hseg1 : IsPreconnected (segment ℝ p r) := (convex_segment p r).isPreconnected
  have hseg2 : IsPreconnected (segment ℝ r q) := (convex_segment r q).isPreconnected
  have hunion : IsPreconnected (segment ℝ p r ∪ segment ℝ r q) :=
    hseg1.union' ⟨r, right_mem_segment ℝ p r, left_mem_segment ℝ r q⟩ hseg2
  have hsub' : segment ℝ p r ∪ segment ℝ r q ⊆ U ∪ V :=
    (Set.union_subset hpr hrq).trans hsub
  obtain ⟨z, hz_union, hzU, hzV⟩ := hunion U V hU hV hsub'
    ⟨p, Or.inl (left_mem_segment ℝ p r), hpU⟩
    ⟨q, Or.inr (right_mem_segment ℝ r q), hqV⟩
  exact ⟨z, (Set.union_subset hpr hrq) hz_union, hzU, hzV⟩

private def fiveTermNY (x y : ℂ) : TensorProduct ℚ ℂ ℂ :=
  nyWedgeGen x - nyWedgeGen y + nyWedgeGen (y / x) -
    nyWedgeGen ((1 - x⁻¹) / (1 - y⁻¹)) + nyWedgeGen ((1 - x) / (1 - y))

private lemma fiveTermNY_swap {x y : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    fiveTermNY y x = -fiveTermNY x y := by
  have h30 : y / x ≠ 0 := div_ne_zero hy0 hx0
  have h31 : y / x ≠ 1 := fun h => hxy ((div_eq_one_iff_eq hx0).mp h).symm
  have h40 : (1 - x⁻¹) / (1 - y⁻¹) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr fun h => hx1 (inv_eq_one.mp h.symm))
      (sub_ne_zero.mpr fun h => hy1 (inv_eq_one.mp h.symm))
  have h41 : (1 - x⁻¹) / (1 - y⁻¹) ≠ 1 := fun h => hxy (by
    have h1y : 1 - y⁻¹ ≠ 0 := sub_ne_zero.mpr fun h1 => hy1 (inv_eq_one.mp h1.symm)
    exact inv_injective (sub_right_injective ((div_eq_one_iff_eq h1y).mp h)))
  have h50 : (1 - x) / (1 - y) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hx1.symm) (sub_ne_zero.mpr hy1.symm)
  have h51 : (1 - x) / (1 - y) ≠ 1 := fun h => hxy (by
    exact sub_right_injective ((div_eq_one_iff_eq (sub_ne_zero.mpr hy1.symm)).mp h))
  have hinv3 : x / y = (y / x)⁻¹ := (inv_div y x).symm
  have hinv4 : (1 - y⁻¹) / (1 - x⁻¹) = ((1 - x⁻¹) / (1 - y⁻¹))⁻¹ :=
    (inv_div (1 - x⁻¹) (1 - y⁻¹)).symm
  have hinv5 : (1 - y) / (1 - x) = ((1 - x) / (1 - y))⁻¹ :=
    (inv_div (1 - x) (1 - y)).symm
  simp only [fiveTermNY, hinv3, hinv4, hinv5,
    nyWedgeGen_inv h30 h31, nyWedgeGen_inv h40 h41, nyWedgeGen_inv h50 h51]
  abel

/-- Core local linearization lemma: on a ball `B = Metric.ball x₀ r` where `v = orbit3C u c`
stays in `slitDomain` and `exp a = u`, `exp b = 1 - u`, the Neumann–Yang generator `nyWedgeGen u`
splits into `wedgeQ (a / τ) (b / τ)` plus `wedgeQ 1 (S / (2π²))` where `S' = (a b' - b a') / 2`. -/
private lemma local_orbit3C_log {x₀ : ℂ} {r : ℝ} (hr : 0 < r) (c : Fin 3)
    {u a b a' b' : ℂ → ℂ}
    (hv : ∀ x ∈ Metric.ball x₀ r, orbit3C (u x) c ∈ slitDomain)
    (ha_exp : ∀ x ∈ Metric.ball x₀ r, Complex.exp (a x) = u x)
    (hb_exp : ∀ x ∈ Metric.ball x₀ r, Complex.exp (b x) = 1 - u x)
    (ha_d : ∀ x ∈ Metric.ball x₀ r, HasDerivAt a (a' x) x)
    (hb_d : ∀ x ∈ Metric.ball x₀ r, HasDerivAt b (b' x) x) :
    ∃ S : ℂ → ℂ,
      (∀ x ∈ Metric.ball x₀ r,
        nyWedgeGen (u x) =
          wedgeQ (a x / (2 * Real.pi * Complex.I)) (b x / (2 * Real.pi * Complex.I)) +
            wedgeQ 1 (S x / (2 * (Real.pi : ℂ) ^ 2))) ∧
      (∀ x ∈ Metric.ball x₀ r, HasDerivAt S ((a x * b' x - b x * a' x) / 2) x) := by
  set B : Set ℂ := Metric.ball x₀ r
  set τ : ℂ := 2 * Real.pi * Complex.I
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hτ : τ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  let v : ℂ → ℂ := fun x => orbit3C (u x) c
  let ac : ℂ → ℂ := fun x => match c with | 0 => a x | 1 => b x - a x | 2 => -b x
  let bc : ℂ → ℂ := fun x => match c with | 0 => b x | 1 => -a x | 2 => a x - b x
  let ac' : ℂ → ℂ := fun x => match c with | 0 => a' x | 1 => b' x - a' x | 2 => -b' x
  let bc' : ℂ → ℂ := fun x => match c with | 0 => b' x | 1 => -a' x | 2 => a' x - b' x
  have hu0 : ∀ x ∈ B, u x ≠ 0 := fun x hx => by rw [← ha_exp x hx]; exact Complex.exp_ne_zero _
  have hu1 : ∀ x ∈ B, u x ≠ 1 := fun x hx h => by
    have h0 := hb_exp x hx
    rw [h, sub_self] at h0
    exact Complex.exp_ne_zero _ h0
  have hv0 : ∀ x ∈ B, v x ≠ 0 := fun x hx => Complex.slitPlane_ne_zero (hv x hx).1
  have h1v0 : ∀ x ∈ B, 1 - v x ≠ 0 := fun x hx => Complex.slitPlane_ne_zero (hv x hx).2
  have hac_d : ∀ x ∈ B, HasDerivAt ac (ac' x) x := by
    intro x hx; fin_cases c
    · exact ha_d x hx
    · exact (hb_d x hx).sub (ha_d x hx)
    · exact (hb_d x hx).neg
  have hbc_d : ∀ x ∈ B, HasDerivAt bc (bc' x) x := by
    intro x hx; fin_cases c
    · exact hb_d x hx
    · exact (ha_d x hx).neg
    · exact (ha_d x hx).sub (hb_d x hx)
  -- exp (2 * ac x) = (v x)^2 and exp (2 * bc x) = (1 - v x)^2
  have hexp_ac : ∀ x ∈ B, Complex.exp (ac x) = v x ∨ Complex.exp (ac x) = -v x := by
    intro x hx; fin_cases c
    · left; exact ha_exp x hx
    · right
      change Complex.exp (b x - a x) = -(1 - (u x)⁻¹)
      rw [Complex.exp_sub, hb_exp x hx, ha_exp x hx]
      have := hu0 x hx; field_simp; ring
    · left
      change Complex.exp (-b x) = (1 - u x)⁻¹
      rw [Complex.exp_neg, hb_exp x hx]
  have hexp_bc : ∀ x ∈ B, Complex.exp (bc x) = 1 - v x ∨ Complex.exp (bc x) = -(1 - v x) := by
    intro x hx; fin_cases c
    · left; exact hb_exp x hx
    · left
      change Complex.exp (-a x) = 1 - (1 - (u x)⁻¹)
      rw [Complex.exp_neg, ha_exp x hx, sub_sub_cancel]
    · right
      change Complex.exp (a x - b x) = -(1 - (1 - u x)⁻¹)
      rw [Complex.exp_sub, ha_exp x hx, hb_exp x hx]
      have h1u : 1 - u x ≠ 0 := sub_ne_zero.mpr (hu1 x hx).symm
      field_simp [h1u]; ring
  -- Derivative of v x = v x * ac' x and -(1 - v x) * bc' x
  have hv_d : ∀ x ∈ B, HasDerivAt v (v x * ac' x) x := by
    intro x hx
    have hdu : HasDerivAt u (u x * a' x) x := by
      have h1 : HasDerivAt (fun w => Complex.exp (a w)) (Complex.exp (a x) * a' x) x := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp (a x)).comp x (ha_d x hx)
      rw [ha_exp x hx] at h1
      exact h1.congr_of_eventuallyEq (by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
        exact (ha_exp w hw).symm)
    have hdu_rel : -(u x * a' x) = (1 - u x) * b' x := by
      have h1 : HasDerivAt (fun w => Complex.exp (b w)) (Complex.exp (b x) * b' x) x := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp (b x)).comp x (hb_d x hx)
      rw [hb_exp x hx] at h1
      have h2 : HasDerivAt (fun w => 1 - u w) (-(u x * a' x)) x := by
        simpa using hdu.const_sub 1
      have h1' : HasDerivAt (fun w => 1 - u w) ((1 - u x) * b' x) x :=
        h1.congr_of_eventuallyEq (by
          filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
          exact (hb_exp w hw).symm)
      exact h2.unique h1'
    have hu0x := hu0 x hx
    have h1u0x : 1 - u x ≠ 0 := sub_ne_zero.mpr (hu1 x hx).symm
    fin_cases c
    · exact hdu
    · have hv_eq : v = fun w => 1 - (u w)⁻¹ := rfl
      have h1 : HasDerivAt (fun w => 1 - (u w)⁻¹) (-(-(u x * a' x) / (u x) ^ 2)) x := by
        have hinv := hdu.inv hu0x
        simpa [neg_div] using hinv.const_sub 1
      rw [hv_eq]
      convert h1 using 1
      change (1 - (u x)⁻¹) * (b' x - a' x) = -(-(u x * a' x) / u x ^ 2)
      field_simp [hu0x]
      linear_combination hdu_rel
    · have hv_eq : v = fun w => (1 - u w)⁻¹ := rfl
      have h1 : HasDerivAt (fun w => (1 - u w)⁻¹) (-(-(u x * a' x)) / (1 - u x) ^ 2) x := by
        have hsub : HasDerivAt (fun w => 1 - u w) (-(u x * a' x)) x := by
          simpa using hdu.const_sub 1
        exact hsub.inv h1u0x
      rw [hv_eq]
      convert h1 using 1
      change (1 - u x)⁻¹ * -b' x = -(-(u x * a' x)) / (1 - u x) ^ 2
      field_simp [h1u0x]
      linear_combination hdu_rel
  have hv_d_bc : ∀ x ∈ B, -(v x * ac' x) = (1 - v x) * bc' x := by
    intro x hx
    have hdu : HasDerivAt (fun w => 1 - v w) (-(v x * ac' x)) x := by
      simpa using (hv_d x hx).const_sub 1
    have h1 : HasDerivAt (fun w => Complex.exp (2 * bc w))
        (Complex.exp (2 * bc x) * (2 * bc' x)) x := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp (2 * bc x)).comp x ((hbc_d x hx).const_mul 2)
    have h2 : HasDerivAt (fun w => (1 - v w) ^ 2) (2 * (1 - v x) ^ 1 * (-(v x * ac' x))) x :=
      hdu.pow 2
    have heq_ev : (fun w => Complex.exp (2 * bc w)) =ᶠ[𝓝 x] (fun w => (1 - v w) ^ 2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
      rw [two_mul, Complex.exp_add, ← sq]
      rcases hexp_bc w hw with h | h
      · rw [h]
      · rw [h]; ring
    have huniq := (h1.congr_of_eventuallyEq heq_ev.symm).unique h2
    have hexp2 : Complex.exp (2 * bc x) = (1 - v x) ^ 2 := by
      rw [two_mul, Complex.exp_add, ← sq]
      rcases hexp_bc x hx with h | h
      · rw [h]
      · rw [h]; ring
    rw [hexp2, pow_one] at huniq
    have h1vx := h1v0 x hx
    have hfactor : 2 * (1 - v x) * ((1 - v x) * bc' x - (-(v x * ac' x))) = 0 := by
      linear_combination huniq
    rcases mul_eq_zero.mp hfactor with h | h
    · exact absurd h (mul_ne_zero (by norm_num) h1vx)
    · linear_combination -h
  -- Show log (v x) - ac x and log (1 - v x) - bc x are constant rational multiples of τ on B
  have hlogv_const : ∀ x ∈ B, Complex.log (v x) - ac x = Complex.log (v x₀) - ac x₀ := by
    have hd : ∀ x ∈ B, HasDerivAt (fun w => Complex.log (v w) - ac w) 0 x := by
      intro x hx
      have h1 : HasDerivAt (fun w => Complex.log (v w)) ((v x * ac' x) / v x) x := by
        simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
          (Complex.hasDerivAt_log (hv x hx).1).comp x (hv_d x hx)
      have h2 := h1.sub (hac_d x hx)
      convert h2 using 1
      have := hv0 x hx
      field_simp [this]
      ring
    intro x hx
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x₀ r).isPreconnected
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hx (Metric.mem_ball_self hr)
  have hlog1v_const : ∀ x ∈ B, Complex.log (1 - v x) - bc x = Complex.log (1 - v x₀) - bc x₀ := by
    have hd : ∀ x ∈ B, HasDerivAt (fun w => Complex.log (1 - v w) - bc w) 0 x := by
      intro x hx
      have hsub : HasDerivAt (fun w => 1 - v w) ((1 - v x) * bc' x) x := by
        rw [← hv_d_bc x hx]
        simpa using (hv_d x hx).const_sub 1
      have h1 : HasDerivAt (fun w => Complex.log (1 - v w)) (((1 - v x) * bc' x) / (1 - v x)) x := by
        simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
          (Complex.hasDerivAt_log (hv x hx).2).comp x hsub
      have h2 := h1.sub (hbc_d x hx)
      convert h2 using 1
      have := h1v0 x hx
      field_simp [this]
      ring
    intro x hx
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x₀ r).isPreconnected
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hx (Metric.mem_ball_self hr)
  have hx0B : x₀ ∈ B := Metric.mem_ball_self hr
  have hp_ex : ∃ p : ℚ, Complex.log (v x₀) - ac x₀ = (p : ℂ) * τ := by
    have hexp1 : Complex.exp (2 * (Complex.log (v x₀) - ac x₀)) = 1 := by
      rw [mul_sub, Complex.exp_sub, two_mul, Complex.exp_add, Complex.exp_log (hv0 x₀ hx0B),
        two_mul, Complex.exp_add]
      rcases hexp_ac x₀ hx0B with h | h <;> rw [h]
      · exact div_self (mul_ne_zero (hv0 x₀ hx0B) (hv0 x₀ hx0B))
      · rw [neg_mul_neg]; exact div_self (mul_ne_zero (hv0 x₀ hx0B) (hv0 x₀ hx0B))
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨(n : ℚ) / 2, ?_⟩
    push_cast
    have : 2 * (Complex.log (v x₀) - ac x₀) = (n : ℂ) * τ := by simpa [τ] using hn
    linear_combination this / 2
  have hq_ex : ∃ q : ℚ, Complex.log (1 - v x₀) - bc x₀ = (q : ℂ) * τ := by
    have hexp1 : Complex.exp (2 * (Complex.log (1 - v x₀) - bc x₀)) = 1 := by
      rw [mul_sub, Complex.exp_sub, two_mul, Complex.exp_add, Complex.exp_log (h1v0 x₀ hx0B),
        two_mul, Complex.exp_add]
      rcases hexp_bc x₀ hx0B with h | h <;> rw [h]
      · exact div_self (mul_ne_zero (h1v0 x₀ hx0B) (h1v0 x₀ hx0B))
      · rw [neg_mul_neg]; exact div_self (mul_ne_zero (h1v0 x₀ hx0B) (h1v0 x₀ hx0B))
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨(n : ℚ) / 2, ?_⟩
    push_cast
    have : 2 * (Complex.log (1 - v x₀) - bc x₀) = (n : ℂ) * τ := by simpa [τ] using hn
    linear_combination this / 2
  obtain ⟨p, hp⟩ := hp_ex
  obtain ⟨q, hq⟩ := hq_ex
  let S : ℂ → ℂ := fun x => complexRogers (v x) - (τ / 2) * ((p : ℂ) * bc x - (q : ℂ) * ac x)
  refine ⟨S, ?_, ?_⟩
  · intro x hx
    rw [← nyWedgeGen_orbit3 (hu0 x hx) (hu1 x hx) c]
    change nyWedgeGen (v x) = _
    have hlogv : Complex.log (v x) = ac x + (p : ℂ) * τ := by
      have := (hlogv_const x hx).trans hp; linear_combination this
    have hlog1v : Complex.log (1 - v x) = bc x + (q : ℂ) * τ := by
      have := (hlog1v_const x hx).trans hq; linear_combination this
    have hwedge_c : wedgeQ (ac x / τ) (bc x / τ) = wedgeQ (a x / τ) (b x / τ) := by
      fin_cases c
      · rfl
      · change wedgeQ ((b x - a x) / τ) ((-a x) / τ) = wedgeQ (a x / τ) (b x / τ)
        rw [sub_div, neg_div, wedgeQ_sub_left, wedgeQ_neg_right, wedgeQ_neg_right,
          wedgeQ_self, neg_zero, sub_zero, wedgeQ_swap, neg_neg]
      · change wedgeQ ((-b x) / τ) ((a x - b x) / τ) = wedgeQ (a x / τ) (b x / τ)
        rw [sub_div, neg_div, wedgeQ_sub_right, wedgeQ_neg_left, wedgeQ_neg_left,
          wedgeQ_self, neg_zero, sub_zero, wedgeQ_swap, neg_neg]
    have hwedge_log : wedgeQ (Complex.log (v x) / τ) (Complex.log (1 - v x) / τ) =
        wedgeQ (a x / τ) (b x / τ) +
          wedgeQ 1 (((p : ℂ) * bc x - (q : ℂ) * ac x) / τ) := by
      rw [hlogv, hlog1v, add_div, add_div, mul_div_cancel_right₀ _ hτ, mul_div_cancel_right₀ _ hτ,
        wedgeQ_add_left, wedgeQ_add_right, wedgeQ_add_right, hwedge_c,
        wedgeQ_rat_right _ q, wedgeQ_rat_left p _, wedgeQ_rat_left p (q : ℂ)]
      have hpq : (p : ℂ) * (q : ℂ) = ((p * q : ℚ) : ℂ) := by push_cast; rfl
      rw [hpq, wedgeQ_one_rat, add_zero, sub_div, wedgeQ_sub_right]
      have h1 : (p : ℂ) * (bc x / τ) = (p : ℂ) * bc x / τ := by ring
      have h2 : (q : ℂ) * (ac x / τ) = (q : ℂ) * ac x / τ := by ring
      rw [h1, h2]
      abel
    have hS_split : wedgeQ 1 (S x / (2 * (Real.pi : ℂ) ^ 2)) =
        wedgeQ 1 (complexRogers (v x) / (2 * (Real.pi : ℂ) ^ 2)) +
          wedgeQ 1 (((p : ℂ) * bc x - (q : ℂ) * ac x) / τ) := by
      simp only [S]
      rw [sub_div, wedgeQ_sub_right, sub_eq_add_neg, ← wedgeQ_neg_right]
      congr 2
      set W : ℂ := (p : ℂ) * bc x - (q : ℂ) * ac x
      simp only [τ]
      field_simp [hpi, Complex.I_ne_zero]
      linear_combination -W * Complex.I_sq
    simp only [nyWedgeGen]
    change wedgeQ (Complex.log (v x) / τ) (Complex.log (1 - v x) / τ) +
        wedgeQ 1 (complexRogers (v x) / (2 * (Real.pi : ℂ) ^ 2)) =
      wedgeQ (a x / τ) (b x / τ) + wedgeQ 1 (S x / (2 * (Real.pi : ℂ) ^ 2))
    rw [hwedge_log, hS_split]
    abel
  · intro x hx
    have hlogv : Complex.log (v x) = ac x + (p : ℂ) * τ := by
      have := (hlogv_const x hx).trans hp; linear_combination this
    have hlog1v : Complex.log (1 - v x) = bc x + (q : ℂ) * τ := by
      have := (hlog1v_const x hx).trans hq; linear_combination this
    have hrog_d : HasDerivAt (fun w => complexRogers (v w))
        ((-(Complex.log (1 - v x) / v x + Complex.log (v x) / (1 - v x)) / 2) * (v x * ac' x)) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_complexRogers (hv x hx).1 (hv x hx).2).comp x (hv_d x hx)
    have hlin_d : HasDerivAt (fun w => (τ / 2) * ((p : ℂ) * bc w - (q : ℂ) * ac w))
        ((τ / 2) * ((p : ℂ) * bc' x - (q : ℂ) * ac' x)) x :=
      (((hbc_d x hx).const_mul (p : ℂ)).sub ((hac_d x hx).const_mul (q : ℂ))).const_mul (τ / 2)
    have hinv_c : ac x * bc' x - bc x * ac' x = a x * b' x - b x * a' x := by
      fin_cases c <;> simp only [ac, bc, ac', bc'] <;> ring
    convert hrog_d.sub hlin_d using 1
    rw [hlogv, hlog1v, ← hinv_c]
    have hv0x := hv0 x hx
    have h1v0x := h1v0 x hx
    have hrel := hv_d_bc x hx
    field_simp [hv0x, h1v0x]
    linear_combination -((ac x + (p : ℂ) * τ) * hrel)

private lemma fiveTermNY_const_in_x {y : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    {x₁ x₂ : ℂ} (hx₁0 : x₁ ≠ 0) (hx₁1 : x₁ ≠ 1) (hx₁y : x₁ ≠ y)
    (hx₂0 : x₂ ≠ 0) (hx₂1 : x₂ ≠ 1) (hx₂y : x₂ ≠ y) :
    fiveTermNY x₁ y = fiveTermNY x₂ y := by
  let S : Set ℂ := ({0, 1, y} : Set ℂ)ᶜ
  have hS_open : IsOpen S := (Set.Finite.isClosed (by simp)).isOpen_compl
  have hS_conn : IsPreconnected S := isPreconnected_compl_three y
  -- Show x ↦ fiveTermNY x y is locally constant on S
  have hloc : ∀ x₀ ∈ S, ∃ r > 0, Metric.ball x₀ r ⊆ S ∧
      ∀ x ∈ Metric.ball x₀ r, fiveTermNY x y = fiveTermNY x₀ y := by
    intro x₀ hx₀
    have hx₀0 : x₀ ≠ 0 := fun h => hx₀ (by simp [h])
    have hx₀1 : x₀ ≠ 1 := fun h => hx₀ (by simp [h])
    have hx₀y : x₀ ≠ y := fun h => hx₀ (by simp [h])
    let u₁ : ℂ → ℂ := fun x => x
    let u₂ : ℂ → ℂ := fun _ => y
    let u₃ : ℂ → ℂ := fun x => y / x
    let u₄ : ℂ → ℂ := fun x => (1 - x⁻¹) / (1 - y⁻¹)
    let u₅ : ℂ → ℂ := fun x => (1 - x) / (1 - y)
    have hu₃0 : u₃ x₀ ≠ 0 := div_ne_zero hy0 hx₀0
    have hu₃1 : u₃ x₀ ≠ 1 := fun h => hx₀y ((div_eq_one_iff_eq hx₀0).mp h).symm
    have h1y_inv0 : 1 - y⁻¹ ≠ 0 := sub_ne_zero.mpr fun h => hy1 (inv_eq_one.mp h.symm)
    have hu₄0 : u₄ x₀ ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr fun h => hx₀1 (inv_eq_one.mp h.symm)) h1y_inv0
    have hu₄1 : u₄ x₀ ≠ 1 := fun h => hx₀y
      (inv_injective (sub_right_injective ((div_eq_one_iff_eq h1y_inv0).mp h)))
    have h1y0 : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
    have hu₅0 : u₅ x₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₀1.symm) h1y0
    have hu₅1 : u₅ x₀ ≠ 1 := fun h => hx₀y
      (sub_right_injective ((div_eq_one_iff_eq h1y0).mp h))
    obtain ⟨c₁, hc₁⟩ := exists_orbit3C_mem_slitDomain hx₀0 hx₀1
    obtain ⟨c₂, hc₂⟩ := exists_orbit3C_mem_slitDomain hy0 hy1
    obtain ⟨c₃, hc₃⟩ := exists_orbit3C_mem_slitDomain hu₃0 hu₃1
    obtain ⟨c₄, hc₄⟩ := exists_orbit3C_mem_slitDomain hu₄0 hu₄1
    obtain ⟨c₅, hc₅⟩ := exists_orbit3C_mem_slitDomain hu₅0 hu₅1
    -- Openness of orbit3C (u_i x) c_i ∈ slitDomain at x₀
    have horb_cont : ∀ (u : ℂ → ℂ) (c : Fin 3), ContinuousAt u x₀ → u x₀ ≠ 0 → u x₀ ≠ 1 →
        ContinuousAt (fun x => orbit3C (u x) c) x₀ := by
      intro u c hcu h0 h1
      fin_cases c
      · exact hcu
      · exact continuousAt_const.sub (hcu.inv₀ h0)
      · exact (continuousAt_const.sub hcu).inv₀ (sub_ne_zero.mpr h1.symm)
    have hcu₁ : ContinuousAt u₁ x₀ := continuousAt_id
    have hcu₂ : ContinuousAt u₂ x₀ := continuousAt_const
    have hcu₃ : ContinuousAt u₃ x₀ := continuousAt_const.div continuousAt_id hx₀0
    have hcu₄ : ContinuousAt u₄ x₀ :=
      (continuousAt_const.sub (continuousAt_id.inv₀ hx₀0)).div continuousAt_const h1y_inv0
    have hcu₅ : ContinuousAt u₅ x₀ :=
      (continuousAt_const.sub continuousAt_id).div continuousAt_const h1y0
    have hN1 : ∀ᶠ x in 𝓝 x₀, orbit3C (u₁ x) c₁ ∈ slitDomain :=
      (horb_cont u₁ c₁ hcu₁ hx₀0 hx₀1).preimage_mem_nhds (isOpen_slitDomain.mem_nhds hc₁)
    have hN2 : ∀ᶠ x in 𝓝 x₀, orbit3C (u₂ x) c₂ ∈ slitDomain :=
      (horb_cont u₂ c₂ hcu₂ hy0 hy1).preimage_mem_nhds (isOpen_slitDomain.mem_nhds hc₂)
    have hN3 : ∀ᶠ x in 𝓝 x₀, orbit3C (u₃ x) c₃ ∈ slitDomain :=
      (horb_cont u₃ c₃ hcu₃ hu₃0 hu₃1).preimage_mem_nhds (isOpen_slitDomain.mem_nhds hc₃)
    have hN4 : ∀ᶠ x in 𝓝 x₀, orbit3C (u₄ x) c₄ ∈ slitDomain :=
      (horb_cont u₄ c₄ hcu₄ hu₄0 hu₄1).preimage_mem_nhds (isOpen_slitDomain.mem_nhds hc₄)
    have hN5 : ∀ᶠ x in 𝓝 x₀, orbit3C (u₅ x) c₅ ∈ slitDomain :=
      (horb_cont u₅ c₅ hcu₅ hu₅0 hu₅1).preimage_mem_nhds (isOpen_slitDomain.mem_nhds hc₅)
    have h1_slit : (1 : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    have hL0_nhds : ∀ᶠ x in 𝓝 x₀, x / x₀ ∈ Complex.slitPlane := by
      have hc : ContinuousAt (fun x : ℂ => x / x₀) x₀ := continuousAt_id.div_const x₀
      exact hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by rwa [div_self hx₀0]))
    have hL1_nhds : ∀ᶠ x in 𝓝 x₀, (1 - x) / (1 - x₀) ∈ Complex.slitPlane := by
      have hc : ContinuousAt (fun x : ℂ => (1 - x) / (1 - x₀)) x₀ :=
        (continuousAt_const.sub continuousAt_id).div_const _
      exact hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds
        (by rwa [div_self (sub_ne_zero.mpr hx₀1.symm)]))
    have hLxy_nhds : ∀ᶠ x in 𝓝 x₀, (x - y) / (x₀ - y) ∈ Complex.slitPlane := by
      have hc : ContinuousAt (fun x : ℂ => (x - y) / (x₀ - y)) x₀ :=
        (continuousAt_id.sub continuousAt_const).div_const _
      exact hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds
        (by rwa [div_self (sub_ne_zero.mpr hx₀y)]))
    have hS_nhds : ∀ᶠ x in 𝓝 x₀, x ∈ S := hS_open.mem_nhds hx₀
    have hall : ∀ᶠ x in 𝓝 x₀,
        x ∈ S ∧
        orbit3C (u₁ x) c₁ ∈ slitDomain ∧ orbit3C (u₂ x) c₂ ∈ slitDomain ∧
        orbit3C (u₃ x) c₃ ∈ slitDomain ∧ orbit3C (u₄ x) c₄ ∈ slitDomain ∧
        orbit3C (u₅ x) c₅ ∈ slitDomain ∧
        x / x₀ ∈ Complex.slitPlane ∧ (1 - x) / (1 - x₀) ∈ Complex.slitPlane ∧
        (x - y) / (x₀ - y) ∈ Complex.slitPlane :=
      hS_nhds.and (hN1.and (hN2.and (hN3.and (hN4.and (hN5.and (hL0_nhds.and (hL1_nhds.and hLxy_nhds)))))))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
    refine ⟨r, hr, fun x hx => (hball x hx).1, ?_⟩
    -- Define the 3 holomorphic local logs on B = Metric.ball x₀ r
    let L₀ : ℂ → ℂ := fun x => Complex.log (x / x₀) + Complex.log x₀
    let L₁ : ℂ → ℂ := fun x => Complex.log ((1 - x) / (1 - x₀)) + Complex.log (1 - x₀)
    let Lxy : ℂ → ℂ := fun x => Complex.log ((x - y) / (x₀ - y)) + Complex.log (x₀ - y)
    let Cy : ℂ := Complex.log y
    let C1y : ℂ := Complex.log (1 - y)
    have hL₀_exp : ∀ x ∈ Metric.ball x₀ r, Complex.exp (L₀ x) = x := fun x hx => by
      have hx0 : x ≠ 0 := fun h => (hball x hx).1 (by simp [h])
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hx0 hx₀0), Complex.exp_log hx₀0,
        div_mul_cancel₀ _ hx₀0]
    have hL₁_exp : ∀ x ∈ Metric.ball x₀ r, Complex.exp (L₁ x) = 1 - x := fun x hx => by
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (fun h => (hball x hx).1 (by simp [h.symm]))
      have h1x₀ : 1 - x₀ ≠ 0 := sub_ne_zero.mpr hx₀1.symm
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero h1x h1x₀), Complex.exp_log h1x₀,
        div_mul_cancel₀ _ h1x₀]
    have hLxy_exp : ∀ x ∈ Metric.ball x₀ r, Complex.exp (Lxy x) = x - y := fun x hx => by
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun h => (hball x hx).1 (by simp [h]))
      have hx₀y' : x₀ - y ≠ 0 := sub_ne_zero.mpr hx₀y
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hxy hx₀y'), Complex.exp_log hx₀y',
        div_mul_cancel₀ _ hx₀y']
    have hL₀_d : ∀ x ∈ Metric.ball x₀ r, HasDerivAt L₀ x⁻¹ x := fun x hx => by
      have hx0 : x ≠ 0 := fun h => (hball x hx).1 (by simp [h])
      have h1 : HasDerivAt L₀ ((x / x₀)⁻¹ * (1 / x₀)) x := by
        simpa [L₀, Function.comp_def] using
          ((Complex.hasDerivAt_log (hball x hx).2.2.2.2.2.2.1).comp x
            ((hasDerivAt_id x).div_const x₀)).add_const (Complex.log x₀)
      convert h1 using 1
      field_simp [hx0, hx₀0]
    have hL₁_d : ∀ x ∈ Metric.ball x₀ r, HasDerivAt L₁ (-(1 - x)⁻¹) x := fun x hx => by
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (fun h => (hball x hx).1 (by simp [h.symm]))
      have h1x₀ : 1 - x₀ ≠ 0 := sub_ne_zero.mpr hx₀1.symm
      have h1 : HasDerivAt L₁ (((1 - x) / (1 - x₀))⁻¹ * (-1 / (1 - x₀))) x := by
        simpa [L₁, Function.comp_def] using
          ((Complex.hasDerivAt_log (hball x hx).2.2.2.2.2.2.2.1).comp x
            (((hasDerivAt_id x).const_sub 1).div_const (1 - x₀))).add_const (Complex.log (1 - x₀))
      convert h1 using 1
      field_simp [h1x, h1x₀]
    have hLxy_d : ∀ x ∈ Metric.ball x₀ r, HasDerivAt Lxy (x - y)⁻¹ x := fun x hx => by
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun h => (hball x hx).1 (by simp [h]))
      have hx₀y' : x₀ - y ≠ 0 := sub_ne_zero.mpr hx₀y
      have h1 : HasDerivAt Lxy (((x - y) / (x₀ - y))⁻¹ * (1 / (x₀ - y))) x := by
        simpa [Lxy, Function.comp_def] using
          ((Complex.hasDerivAt_log (hball x hx).2.2.2.2.2.2.2.2).comp x
            (((hasDerivAt_id x).sub_const y).div_const (x₀ - y))).add_const (Complex.log (x₀ - y))
      convert h1 using 1
      field_simp [hxy, hx₀y']
    -- Apply local_orbit3C_log to all 5 terms
    obtain ⟨S₁, hS₁_eq, hS₁_d⟩ := local_orbit3C_log hr c₁ (u := u₁) (a := L₀) (b := L₁)
      (a' := fun x => x⁻¹) (b' := fun x => -(1 - x)⁻¹)
      (fun x hx => (hball x hx).2.1) hL₀_exp hL₁_exp hL₀_d hL₁_d
    obtain ⟨S₂, hS₂_eq, hS₂_d⟩ := local_orbit3C_log hr c₂ (u := u₂)
      (a := fun _ => Cy) (b := fun _ => C1y) (a' := fun _ => 0) (b' := fun _ => 0)
      (fun x hx => (hball x hx).2.2.1)
      (fun _ _ => Complex.exp_log hy0) (fun _ _ => Complex.exp_log h1y0)
      (fun x _ => hasDerivAt_const x Cy) (fun x _ => hasDerivAt_const x C1y)
    obtain ⟨S₃, hS₃_eq, hS₃_d⟩ := local_orbit3C_log hr c₃ (u := u₃)
      (a := fun x => Cy - L₀ x) (b := fun x => Lxy x - L₀ x)
      (a' := fun x => -x⁻¹) (b' := fun x => (x - y)⁻¹ - x⁻¹)
      (fun x hx => (hball x hx).2.2.2.1)
      (fun x hx => by rw [Complex.exp_sub, Complex.exp_log hy0, hL₀_exp x hx])
      (fun x hx => by
        have hx0 : x ≠ 0 := fun h => (hball x hx).1 (by simp [h])
        rw [Complex.exp_sub, hLxy_exp x hx, hL₀_exp x hx]
        simp only [u₃]; field_simp [hx0])
      (fun x hx => by simpa using (hL₀_d x hx).const_sub Cy)
      (fun x hx => (hLxy_d x hx).sub (hL₀_d x hx))
    obtain ⟨S₄, hS₄_eq, hS₄_d⟩ := local_orbit3C_log hr c₄ (u := u₄)
      (a := fun x => Cy + L₁ x - L₀ x - C1y) (b := fun x => Lxy x - L₀ x - C1y)
      (a' := fun x => -(1 - x)⁻¹ - x⁻¹) (b' := fun x => (x - y)⁻¹ - x⁻¹)
      (fun x hx => (hball x hx).2.2.2.2.1)
      (fun x hx => by
        have hx0 : x ≠ 0 := fun h => (hball x hx).1 (by simp [h])
        rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_log hy0,
          hL₁_exp x hx, hL₀_exp x hx, Complex.exp_log h1y0]
        simp only [u₄]; field_simp [hx0, hy0, h1y0, h1y_inv0]; ring)
      (fun x hx => by
        have hx0 : x ≠ 0 := fun h => (hball x hx).1 (by simp [h])
        rw [Complex.exp_sub, Complex.exp_sub, hLxy_exp x hx, hL₀_exp x hx, Complex.exp_log h1y0]
        simp only [u₄]; field_simp [hx0, hy0, h1y0, h1y_inv0]; ring)
      (fun x hx => by
        simpa using (((hasDerivAt_const x Cy).add (hL₁_d x hx)).sub (hL₀_d x hx)).sub_const C1y)
      (fun x hx => by
        simpa using ((hLxy_d x hx).sub (hL₀_d x hx)).sub_const C1y)
    obtain ⟨S₅, hS₅_eq, hS₅_d⟩ := local_orbit3C_log hr c₅ (u := u₅)
      (a := fun x => L₁ x - C1y) (b := fun x => Lxy x - C1y)
      (a' := fun x => -(1 - x)⁻¹) (b' := fun x => (x - y)⁻¹)
      (fun x hx => (hball x hx).2.2.2.2.2.1)
      (fun x hx => by rw [Complex.exp_sub, hL₁_exp x hx, Complex.exp_log h1y0])
      (fun x hx => by
        rw [Complex.exp_sub, hLxy_exp x hx, Complex.exp_log h1y0]
        simp only [u₅]; field_simp [h1y0]; ring)
      (fun x hx => by simpa using (hL₁_d x hx).sub_const C1y)
      (fun x hx => by simpa using (hLxy_d x hx).sub_const C1y)
    -- Total scalar function S_tot has zero derivative on B
    let Stot : ℂ → ℂ := fun x => S₁ x - S₂ x + S₃ x - S₄ x + S₅ x
    have hStot_d : ∀ x ∈ Metric.ball x₀ r, HasDerivAt Stot 0 x := by
      intro x hx
      have h := (((hS₁_d x hx).sub (hS₂_d x hx)).add (hS₃_d x hx)).sub (hS₄_d x hx) |>.add (hS₅_d x hx)
      convert h using 1
      ring
    have hStot_const : ∀ x ∈ Metric.ball x₀ r, Stot x = Stot x₀ := fun x hx =>
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x₀ r).isPreconnected
        (fun w hw => (hStot_d w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hStot_d w hw).deriv) hx (Metric.mem_ball_self hr)
    -- On B, fiveTermNY x y = wedgeQ 1 (Stot x / (2 * π²))
    have hfive_eq : ∀ x ∈ Metric.ball x₀ r,
        fiveTermNY x y = wedgeQ 1 (Stot x / (2 * (Real.pi : ℂ) ^ 2)) := by
      intro x hx
      set τ : ℂ := 2 * Real.pi * Complex.I
      have hwedge_zero :
          wedgeQ (L₀ x / τ) (L₁ x / τ) - wedgeQ (Cy / τ) (C1y / τ) +
            wedgeQ ((Cy - L₀ x) / τ) ((Lxy x - L₀ x) / τ) -
            wedgeQ ((Cy + L₁ x - L₀ x - C1y) / τ) ((Lxy x - L₀ x - C1y) / τ) +
            wedgeQ ((L₁ x - C1y) / τ) ((Lxy x - C1y) / τ) = 0 := by
        set a := L₀ x / τ
        set b := L₁ x / τ
        set c := Cy / τ
        set d := C1y / τ
        set e := Lxy x / τ
        have h3a : (Cy - L₀ x) / τ = c - a := sub_div _ _ _
        have h3b : (Lxy x - L₀ x) / τ = e - a := sub_div _ _ _
        have h4a : (Cy + L₁ x - L₀ x - C1y) / τ = c + b - a - d := by simp only [a, b, c, d]; ring
        have h4b : (Lxy x - L₀ x - C1y) / τ = e - a - d := by simp only [a, d, e]; ring
        have h5a : (L₁ x - C1y) / τ = b - d := sub_div _ _ _
        have h5b : (Lxy x - C1y) / τ = e - d := sub_div _ _ _
        rw [h3a, h3b, h4a, h4b, h5a, h5b]
        simp only [wedgeQ_add_left, wedgeQ_sub_left, wedgeQ_sub_right, wedgeQ_self]
        rw [wedgeQ_swap b a, wedgeQ_swap d a]
        abel
      simp only [fiveTermNY]
      rw [hS₁_eq x hx, hS₂_eq x hx, hS₃_eq x hx, hS₄_eq x hx, hS₅_eq x hx]
      have hS_comb :
          wedgeQ 1 (S₁ x / (2 * (Real.pi : ℂ) ^ 2)) - wedgeQ 1 (S₂ x / (2 * (Real.pi : ℂ) ^ 2)) +
            wedgeQ 1 (S₃ x / (2 * (Real.pi : ℂ) ^ 2)) - wedgeQ 1 (S₄ x / (2 * (Real.pi : ℂ) ^ 2)) +
            wedgeQ 1 (S₅ x / (2 * (Real.pi : ℂ) ^ 2)) =
          wedgeQ 1 (Stot x / (2 * (Real.pi : ℂ) ^ 2)) := by
        simp only [Stot, add_div, sub_div, wedgeQ_add_right, wedgeQ_sub_right]
      calc
        _ = (wedgeQ (L₀ x / τ) (L₁ x / τ) - wedgeQ (Cy / τ) (C1y / τ) +
              wedgeQ ((Cy - L₀ x) / τ) ((Lxy x - L₀ x) / τ) -
              wedgeQ ((Cy + L₁ x - L₀ x - C1y) / τ) ((Lxy x - L₀ x - C1y) / τ) +
              wedgeQ ((L₁ x - C1y) / τ) ((Lxy x - C1y) / τ)) +
            (wedgeQ 1 (S₁ x / (2 * (Real.pi : ℂ) ^ 2)) - wedgeQ 1 (S₂ x / (2 * (Real.pi : ℂ) ^ 2)) +
              wedgeQ 1 (S₃ x / (2 * (Real.pi : ℂ) ^ 2)) - wedgeQ 1 (S₄ x / (2 * (Real.pi : ℂ) ^ 2)) +
              wedgeQ 1 (S₅ x / (2 * (Real.pi : ℂ) ^ 2))) := by abel
        _ = wedgeQ 1 (Stot x / (2 * (Real.pi : ℂ) ^ 2)) := by
          rw [hwedge_zero, zero_add, hS_comb]
    intro x hx
    rw [hfive_eq x hx, hfive_eq x₀ (Metric.mem_ball_self hr), hStot_const x hx]
  -- Locally constant on a preconnected set implies constant!
  have hx₁S : x₁ ∈ S := by intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; tauto
  have hx₂S : x₂ ∈ S := by intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; tauto
  let U : Set ℂ := {x ∈ S | fiveTermNY x y = fiveTermNY x₁ y}
  let V : Set ℂ := {x ∈ S | fiveTermNY x y ≠ fiveTermNY x₁ y}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro x₀ hx₀
    obtain ⟨r, hr, hsub, heq⟩ := hloc x₀ hx₀.1
    exact ⟨r, hr, fun x hx => ⟨hsub hx, (heq x hx).trans hx₀.2⟩⟩
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro x₀ hx₀
    obtain ⟨r, hr, hsub, heq⟩ := hloc x₀ hx₀.1
    exact ⟨r, hr, fun x hx => ⟨hsub hx, by rw [heq x hx]; exact hx₀.2⟩⟩
  by_contra hne
  have hsub : S ⊆ U ∪ V := fun x hx => by
    by_cases h : fiveTermNY x y = fiveTermNY x₁ y
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  obtain ⟨z, _, hzU, hzV⟩ := hS_conn U V hU_open hV_open hsub
    ⟨x₁, hx₁S, ⟨hx₁S, rfl⟩⟩ ⟨x₂, hx₂S, ⟨hx₂S, fun h => hne h.symm⟩⟩
  exact hzV.2 hzU.2

private lemma fiveTermNY_half_quarter :
    fiveTermNY ((1 / 2 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ) = 0 := by
  let R5 : ℝ → ℂ := fun y =>
    complexRogers ((1 / 2 : ℝ) : ℂ) - complexRogers (y : ℂ) +
      complexRogers (((2 * y : ℝ) : ℂ)) -
      complexRogers (((y / (1 - y) : ℝ) : ℂ)) +
      complexRogers ((((1 / 2) / (1 - y) : ℝ) : ℂ))
  -- For y ∈ Ioo 0 (1/2), R5' y = 0
  have hR5_deriv : ∀ y ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt R5 0 y := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hy_half : y < 1 / 2 := hy.2
    have h1y : 0 < 1 - y := by linarith
    have hslit : ∀ r : ℝ, 0 < r → r < 1 → (r : ℂ) ∈ slitDomain := fun r hr0 hr1 =>
      ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hr0)),
       Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))⟩
    have h2y_s := hslit (2 * y) (by linarith) (by linarith)
    have hy1y_s := hslit (y / (1 - y)) (div_pos hy0 h1y) ((div_lt_one h1y).mpr (by linarith))
    have hh1y_s := hslit ((1 / 2) / (1 - y)) (div_pos (by norm_num) h1y)
      ((div_lt_one h1y).mpr (by linarith))
    have hy_s := hslit y hy0 (by linarith)
    have hofR : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y :=
      (hasDerivAt_id (y : ℂ)).comp_ofReal
    have hd1 : HasDerivAt (fun _ : ℝ => complexRogers ((1 / 2 : ℝ) : ℂ)) 0 y :=
      hasDerivAt_const y _
    have hd2 : HasDerivAt (fun t : ℝ => complexRogers (t : ℂ))
        (-(Complex.log (1 - (y : ℂ)) / (y : ℂ) + Complex.log (y : ℂ) / (1 - (y : ℂ))) / 2) y := by
      simpa [Function.comp_def] using (hasDerivAt_complexRogers hy_s.1 hy_s.2).comp_ofReal
    have hd3 : HasDerivAt (fun t : ℝ => complexRogers (((2 * t : ℝ) : ℂ)))
        (-(Complex.log (1 - ((2 * y : ℝ) : ℂ)) / ((2 * y : ℝ) : ℂ) +
            Complex.log ((2 * y : ℝ) : ℂ) / (1 - ((2 * y : ℝ) : ℂ))) / 2 * 2) y := by
      have harg : HasDerivAt (fun t : ℝ => 2 * t) 2 y := by
        simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
      have h := (hasDerivAt_complexRogers h2y_s.1 h2y_s.2).comp_ofReal.scomp y harg
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using h
    have hd4_arg : HasDerivAt (fun t : ℝ => t / (1 - t)) (1 / (1 - y) ^ 2) y := by
      have h : HasDerivAt (fun t : ℝ => t / (1 - t)) ((1 * (1 - y) - y * -1) / (1 - y) ^ 2) y :=
        (hasDerivAt_id y).div ((hasDerivAt_id y).const_sub 1) h1y.ne'
      convert h using 1; ring
    have hd4 : HasDerivAt (fun t : ℝ => complexRogers (((t / (1 - t) : ℝ) : ℂ)))
        (-(Complex.log (1 - ((y / (1 - y) : ℝ) : ℂ)) / ((y / (1 - y) : ℝ) : ℂ) +
            Complex.log ((y / (1 - y) : ℝ) : ℂ) / (1 - ((y / (1 - y) : ℝ) : ℂ))) / 2 *
          (((1 / (1 - y) ^ 2 : ℝ) : ℂ))) y := by
      have h := (hasDerivAt_complexRogers hy1y_s.1 hy1y_s.2).comp_ofReal.scomp y hd4_arg
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using h
    have hd5_arg : HasDerivAt (fun t : ℝ => (1 / 2) / (1 - t)) ((1 / 2) / (1 - y) ^ 2) y := by
      have h : HasDerivAt (fun t : ℝ => (1 / 2) / (1 - t))
          ((0 * (1 - y) - (1 / 2) * -1) / (1 - y) ^ 2) y :=
        (hasDerivAt_const y (1 / 2 : ℝ)).div ((hasDerivAt_id y).const_sub 1) h1y.ne'
      convert h using 1; ring
    have hd5 : HasDerivAt (fun t : ℝ => complexRogers ((((1 / 2) / (1 - t) : ℝ) : ℂ)))
        (-(Complex.log (1 - (((1 / 2) / (1 - y) : ℝ) : ℂ)) / (((1 / 2) / (1 - y) : ℝ) : ℂ) +
            Complex.log (((1 / 2) / (1 - y) : ℝ) : ℂ) / (1 - (((1 / 2) / (1 - y) : ℝ) : ℂ))) / 2 *
          ((((1 / 2) / (1 - y) ^ 2 : ℝ) : ℂ))) y := by
      have h := (hasDerivAt_complexRogers hh1y_s.1 hh1y_s.2).comp_ofReal.scomp y hd5_arg
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using h
    have hsum := (((hd1.sub hd2).add hd3).sub hd4).add hd5
    convert hsum using 1
    -- Expand all logs as real logs of y, 1 - y, 1 - 2y, 2
    have h12y : 0 < 1 - 2 * y := by linarith
    have hlog_y : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy0.le).symm
    have hlog_1y : Complex.log (1 - (y : ℂ)) = (Real.log (1 - y) : ℂ) := by
      rw [show (1 : ℂ) - (y : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log h1y.le]
    have hlog_2y : Complex.log ((2 * y : ℝ) : ℂ) = (Real.log 2 : ℂ) + (Real.log y : ℂ) := by
      rw [← Complex.ofReal_log (by positivity), Real.log_mul (by norm_num) hy0.ne']; push_cast; rfl
    have hlog_12y : Complex.log (1 - ((2 * y : ℝ) : ℂ)) = (Real.log (1 - 2 * y) : ℂ) := by
      rw [show (1 : ℂ) - ((2 * y : ℝ) : ℂ) = ((1 - 2 * y : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log h12y.le]
    have hlog_y1y : Complex.log ((y / (1 - y) : ℝ) : ℂ) = (Real.log y : ℂ) - (Real.log (1 - y) : ℂ) := by
      rw [← Complex.ofReal_log (div_pos hy0 h1y).le, Real.log_div hy0.ne' h1y.ne']; push_cast; rfl
    have hlog_1y1y : Complex.log (1 - ((y / (1 - y) : ℝ) : ℂ)) =
        (Real.log (1 - 2 * y) : ℂ) - (Real.log (1 - y) : ℂ) := by
      have hrew : 1 - y / (1 - y) = (1 - 2 * y) / (1 - y) := by field_simp [h1y.ne']; ring
      rw [show (1 : ℂ) - ((y / (1 - y) : ℝ) : ℂ) = ((1 - y / (1 - y) : ℝ) : ℂ) by push_cast; rfl,
        hrew, ← Complex.ofReal_log (div_pos h12y h1y).le, Real.log_div h12y.ne' h1y.ne']
      push_cast; rfl
    have hlog_h1y : Complex.log (((1 / 2) / (1 - y) : ℝ) : ℂ) =
        -(Real.log 2 : ℂ) - (Real.log (1 - y) : ℂ) := by
      rw [← Complex.ofReal_log (div_pos (by norm_num) h1y).le,
        Real.log_div (by norm_num) h1y.ne', one_div, Real.log_inv]
      push_cast; ring
    have hlog_1h1y : Complex.log (1 - (((1 / 2) / (1 - y) : ℝ) : ℂ)) =
        (Real.log (1 - 2 * y) : ℂ) - (Real.log 2 : ℂ) - (Real.log (1 - y) : ℂ) := by
      have hrew : 1 - (1 / 2) / (1 - y) = (1 - 2 * y) / (2 * (1 - y)) := by
        field_simp [h1y.ne']; ring
      rw [show (1 : ℂ) - (((1 / 2) / (1 - y) : ℝ) : ℂ) = ((1 - (1 / 2) / (1 - y) : ℝ) : ℂ) by
          push_cast; rfl,
        hrew, ← Complex.ofReal_log (div_pos h12y (by linarith)).le,
        Real.log_div h12y.ne' (by linarith), Real.log_mul (by norm_num) h1y.ne']
      push_cast; ring
    rw [hlog_y, hlog_1y, hlog_2y, hlog_12y, hlog_y1y, hlog_1y1y, hlog_h1y, hlog_1h1y]
    push_cast
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    have h1yc : (1 : ℂ) - (y : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) - (y : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr h1y.ne'
    have h12yc : (1 : ℂ) - 2 * (y : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) - 2 * (y : ℂ) = ((1 - 2 * y : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr h12y.ne'
    have hden1 : (1 : ℂ) - (y : ℂ) / (1 - (y : ℂ)) = (1 - 2 * (y : ℂ)) / (1 - (y : ℂ)) := by
      field_simp [h1yc]; ring
    have hden2 : (1 : ℂ) - 1 / 2 / (1 - (y : ℂ)) = (1 - 2 * (y : ℂ)) / (2 * (1 - (y : ℂ))) := by
      field_simp [h1yc]; ring
    have h12yc' : (1 : ℂ) - (y : ℂ) * 2 ≠ 0 := by rwa [mul_comm (y : ℂ) 2]
    rw [hden1, hden2]
    field_simp [hyc, h1yc, h12yc]
    apply mul_right_cancel₀ h12yc'
    rw [zero_mul]
    field_simp [h12yc']
    ring
  have hR5_const : ∀ y ∈ Ioo (0 : ℝ) (1 / 2), R5 y = R5 (1 / 4) := fun y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hR5_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hR5_deriv t ht).deriv) hy (by constructor <;> norm_num)
  -- Evaluate R5 (1/4) by taking y → 0⁺
  have hR5_val : R5 (1 / 4) = (Real.pi : ℂ) ^ 2 / 6 := by
    have ht1 : Tendsto R5 (𝓝[>] 0) (𝓝 (R5 (1 / 4))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      exact (hR5_const y hy).symm
    have hrog_zero : Tendsto (fun t : ℝ => complexRogers (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ => ((realRogers t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp realRogers_tendsto_zero
      refine hc.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [complexRogers_eq_rogers, realRogers_eq_R, Q23.rogers_real ht]
    have h2y_lim : Tendsto (fun y : ℝ => 2 * y) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun y : ℝ => (2 : ℝ) * y) := continuous_const.mul continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_pos (by norm_num) (Set.mem_Ioi.mp hy)
    have hy1y_lim : Tendsto (fun y : ℝ => y / (1 - y)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun y : ℝ => y / (1 - y)) 0 :=
          continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
        exact div_pos hy.1 (by linarith [hy.2])
    have hh1y_lim : Tendsto (fun y : ℝ => complexRogers ((((1 / 2) / (1 - y) : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 (complexRogers ((1 / 2 : ℝ) : ℂ))) := by
      have hhalf_s : ((1 / 2 : ℝ) : ℂ) ∈ slitDomain :=
        ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)),
         Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))⟩
      have hcont := (hasDerivAt_complexRogers hhalf_s.1 hhalf_s.2).continuousAt
      have harg : Tendsto (fun y : ℝ => (((1 / 2) / (1 - y) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
        have hc : ContinuousAt (fun y : ℝ => (1 / 2 : ℝ) / (1 - y)) 0 :=
          continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
        have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.tendsto).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [Function.comp_def] using hcomp
      exact hcont.tendsto.comp harg
    have ht2 : Tendsto R5 (𝓝[>] 0) (𝓝 (complexRogers ((1 / 2 : ℝ) : ℂ) + complexRogers ((1 / 2 : ℝ) : ℂ))) := by
      have h := (((tendsto_const_nhds (x := complexRogers ((1 / 2 : ℝ) : ℂ))).sub hrog_zero).add
        (hrog_zero.comp h2y_lim)).sub (hrog_zero.comp hy1y_lim) |>.add hh1y_lim
      simpa [R5, Function.comp_def] using h
    have hdouble : complexRogers ((1 / 2 : ℝ) : ℂ) + complexRogers ((1 / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) ^ 2 / 6 := by
      have h := complexRogers_add_one_sub (z := ((1 / 2 : ℝ) : ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)))
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)))
      have hsub : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rwa [hsub] at h
    rw [hdouble] at ht2
    exact tendsto_nhds_unique ht1 ht2
  -- Now evaluate fiveTermNY (1/2) (1/4)
  have harg3 : ((1 / 4 : ℝ) : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 * (1 / 4) : ℝ) : ℂ) := by push_cast; ring
  have harg4 : (1 - (((1 / 2 : ℝ) : ℂ))⁻¹) / (1 - (((1 / 4 : ℝ) : ℂ))⁻¹) =
      (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ) := by push_cast; norm_num
  have harg5 : (1 - ((1 / 2 : ℝ) : ℂ)) / (1 - ((1 / 4 : ℝ) : ℂ)) =
      ((((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ)) := by push_cast; norm_num
  set τ : ℂ := 2 * Real.pi * Complex.I
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [fiveTermNY, harg3, harg4, harg5, nyWedgeGen]
  -- All 5 wedgeQ (log u_i / τ) (log (1 - u_i) / τ) cancel
  have hlogs :
      wedgeQ (Complex.log ((1 / 2 : ℝ) : ℂ) / τ) (Complex.log (1 - ((1 / 2 : ℝ) : ℂ)) / τ) -
      wedgeQ (Complex.log ((1 / 4 : ℝ) : ℂ) / τ) (Complex.log (1 - ((1 / 4 : ℝ) : ℂ)) / τ) +
      wedgeQ (Complex.log ((2 * (1 / 4) : ℝ) : ℂ) / τ) (Complex.log (1 - ((2 * (1 / 4) : ℝ) : ℂ)) / τ) -
      wedgeQ (Complex.log (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ) / τ)
        (Complex.log (1 - (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ)) / τ) +
      wedgeQ (Complex.log (((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ) / τ)
        (Complex.log (1 - (((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ)) / τ) = 0 := by
    set L2 : ℂ := (Real.log 2 : ℂ) / τ
    set L3 : ℂ := (Real.log 3 : ℂ) / τ
    have hL12 : Complex.log ((1 / 2 : ℝ) : ℂ) / τ = -L2 := by
      rw [← Complex.ofReal_log (by norm_num), one_div, Real.log_inv]; push_cast; simp [L2, neg_div]
    have hL14 : Complex.log ((1 / 4 : ℝ) : ℂ) / τ = -(2 : ℂ) * L2 := by
      rw [← Complex.ofReal_log (by norm_num), show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num,
        Real.log_inv, Real.log_pow]
      push_cast; simp [L2]; ring
    have hL34 : Complex.log (1 - ((1 / 4 : ℝ) : ℂ)) / τ = L3 - (2 : ℂ) * L2 := by
      rw [show (1 : ℂ) - ((1 / 4 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; norm_num,
        ← Complex.ofReal_log (by norm_num),
        show (3 / 4 : ℝ) = 3 / (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      push_cast; simp [L2, L3]; ring
    have hL13 : Complex.log (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ) / τ = -L3 := by
      rw [show ((1 / 4 : ℝ) / (1 - 1 / 4)) = (3 : ℝ)⁻¹ by norm_num,
        ← Complex.ofReal_log (by norm_num), Real.log_inv]
      push_cast; simp [L3, neg_div]
    have hL23 : Complex.log (1 - (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ)) / τ = L2 - L3 := by
      rw [show (1 : ℂ) - (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; norm_num,
        ← Complex.ofReal_log (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      push_cast; simp [L2, L3]; ring
    have hL12_sub : Complex.log (1 - ((1 / 2 : ℝ) : ℂ)) / τ = -L2 := by
      rw [show (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num]; exact hL12
    have hL214 : Complex.log ((2 * (1 / 4) : ℝ) : ℂ) / τ = -L2 := by
      rw [show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num]; exact hL12
    have hL1214 : Complex.log (1 - ((2 * (1 / 4) : ℝ) : ℂ)) / τ = -L2 := by
      rw [show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num]; exact hL12_sub
    have hL23' : Complex.log (((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ) / τ = L2 - L3 := by
      rw [show ((1 / 2 : ℝ) / (1 - 1 / 4)) = 2 / 3 by norm_num,
        ← Complex.ofReal_log (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      push_cast; simp [L2, L3]; ring
    have hL13' : Complex.log (1 - (((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ)) / τ = -L3 := by
      rw [show (1 : ℂ) - (((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; norm_num,
        ← Complex.ofReal_log (by norm_num), one_div, Real.log_inv]
      push_cast; simp [L3, neg_div]
    rw [hL12, hL12_sub, hL14, hL34, hL214, hL1214, hL13, hL23, hL23', hL13']
    have h2L2 : -(2 : ℂ) * L2 = (-L2) + (-L2) := by ring
    have h2L2' : (2 : ℂ) * L2 = L2 + L2 := by ring
    rw [h2L2, h2L2']
    simp only [wedgeQ_add_left, wedgeQ_sub_left, wedgeQ_add_right, wedgeQ_sub_right,
      wedgeQ_neg_left, wedgeQ_neg_right, wedgeQ_self]
    rw [wedgeQ_swap L3 L2]
    abel
  have hrogs :
      wedgeQ 1 (complexRogers ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) -
      wedgeQ 1 (complexRogers ((1 / 4 : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) +
      wedgeQ 1 (complexRogers ((2 * (1 / 4) : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) -
      wedgeQ 1 (complexRogers (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) +
      wedgeQ 1 (complexRogers (((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) = 0 := by
    simp only [← wedgeQ_add_right, ← wedgeQ_sub_right, ← add_div, ← sub_div]
    change wedgeQ 1 (R5 (1 / 4) / (2 * (Real.pi : ℂ) ^ 2)) = 0
    rw [hR5_val]
    have hrat : ((Real.pi : ℂ) ^ 2 / 6) / (2 * (Real.pi : ℂ) ^ 2) = ((1 / 12 : ℚ) : ℂ) := by
      push_cast; field_simp [hpi]; ring
    rw [hrat, wedgeQ_one_rat]
  calc
    _ = (wedgeQ (Complex.log ((1 / 2 : ℝ) : ℂ) / τ) (Complex.log (1 - ((1 / 2 : ℝ) : ℂ)) / τ) -
          wedgeQ (Complex.log ((1 / 4 : ℝ) : ℂ) / τ) (Complex.log (1 - ((1 / 4 : ℝ) : ℂ)) / τ) +
          wedgeQ (Complex.log ((2 * (1 / 4) : ℝ) : ℂ) / τ) (Complex.log (1 - ((2 * (1 / 4) : ℝ) : ℂ)) / τ) -
          wedgeQ (Complex.log (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ) / τ)
            (Complex.log (1 - (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ)) / τ) +
          wedgeQ (Complex.log (((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ) / τ)
            (Complex.log (1 - (((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ)) / τ)) +
        (wedgeQ 1 (complexRogers ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) -
          wedgeQ 1 (complexRogers ((1 / 4 : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) +
          wedgeQ 1 (complexRogers ((2 * (1 / 4) : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) -
          wedgeQ 1 (complexRogers (((1 / 4) / (1 - 1 / 4) : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2)) +
          wedgeQ 1 (complexRogers (((1 / 2) / (1 - 1 / 4) : ℝ) : ℂ) / (2 * (Real.pi : ℂ) ^ 2))) := by
      abel
    _ = 0 := by rw [hlogs, hrogs, add_zero]

theorem nyWedgeGen_fiveTerm {x y : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    nyWedgeGen x - nyWedgeGen y + nyWedgeGen (y / x) -
      nyWedgeGen ((1 - x⁻¹) / (1 - y⁻¹)) + nyWedgeGen ((1 - x) / (1 - y)) = 0 := by
  change fiveTermNY x y = 0
  have hq0 : ((1 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hq1 : ((1 / 4 : ℝ) : ℂ) ≠ 1 := by norm_num
  have hh0 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hh1 : ((1 / 2 : ℝ) : ℂ) ≠ 1 := by norm_num
  have hhq : ((1 / 2 : ℝ) : ℂ) ≠ ((1 / 4 : ℝ) : ℂ) := by norm_num
  by_cases hxq : x = ((1 / 4 : ℝ) : ℂ)
  · subst hxq
    rw [fiveTermNY_swap hy0 hy1 hq0 hq1 hxy.symm,
      fiveTermNY_const_in_x hq0 hq1 hy0 hy1 hxy.symm hh0 hh1 hhq,
      fiveTermNY_half_quarter, neg_zero]
  · rw [fiveTermNY_swap hy0 hy1 hx0 hx1 hxy.symm,
      fiveTermNY_const_in_x hx0 hx1 hy0 hy1 hxy.symm hq0 hq1 (Ne.symm hxq),
      fiveTermNY_swap hx0 hx1 hq0 hq1 hxq, neg_neg,
      fiveTermNY_const_in_x hq0 hq1 hx0 hx1 hxq hh0 hh1 hhq,
      fiveTermNY_half_quarter]

/-- `ℚ`-linear projection `ℂ ⊗[ℚ] ℂ →ₗ[ℚ] ℝ` sending `a ⊗ₜ b ↦ a.re * b.im`. -/
private def imWedge : TensorProduct ℚ ℂ ℂ →ₗ[ℚ] ℝ :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => a.re * b.im
          map_add' := fun b₁ b₂ => by simp [mul_add]
          map_smul' := fun q b => by
            simp only [Rat.smul_def, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
              zero_mul, add_zero, RingHom.id_apply]
            ring }
      map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
      map_smul' := fun q a => by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Rat.smul_def,
          Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero,
          RingHom.id_apply]
        ring }

private lemma imWedge_wedgeQ (a b : ℂ) : imWedge (wedgeQ a b) = a.re * b.im - b.re * a.im := by
  simp [imWedge, wedgeQ]

private lemma imWedge_nyWedgeGen (z : ℂ) :
    imWedge (nyWedgeGen z) = blochWigner z / (2 * Real.pi ^ 2) := by
  simp only [nyWedgeGen, map_add, imWedge_wedgeQ, complexRogers, blochWigner]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiv_tau : ∀ w : ℂ,
      (w / (2 * (Real.pi : ℂ) * Complex.I)).re = w.im / (2 * Real.pi) ∧
      (w / (2 * (Real.pi : ℂ) * Complex.I)).im = -w.re / (2 * Real.pi) := by
    intro w
    constructor
    · simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_apply]
      field_simp [hpi]
      ring
    · simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_apply]
      field_simp [hpi]
      ring
  have h1 := hdiv_tau (Complex.log z)
  have h2 := hdiv_tau (Complex.log (1 - z))
  rw [h1.1, h1.2, h2.1, h2.2]
  have hdiv_pi2 : ∀ w : ℂ, (w / (2 * (Real.pi : ℂ) ^ 2)).im = w.im / (2 * Real.pi ^ 2) := by
    intro w
    have : 2 * (Real.pi : ℂ) ^ 2 = ((2 * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_im]
  rw [hdiv_pi2]
  simp only [Complex.one_re, Complex.one_im, one_mul, mul_zero, sub_zero,
    Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.log_re, Complex.log_im]
  field_simp [hpi]
  ring

theorem blochWigner_fiveTerm {x y : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    blochWigner x - blochWigner y + blochWigner (y / x) -
      blochWigner ((1 - x⁻¹) / (1 - y⁻¹)) + blochWigner ((1 - x) / (1 - y)) = 0 := by
  have h := congrArg imWedge (nyWedgeGen_fiveTerm hx0 hx1 hy0 hy1 hxy)
  simp only [map_add, map_sub, map_zero, imWedge_nyWedgeGen] at h
  have hpi : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  simp only [← add_div, ← sub_div] at h
  exact (div_eq_zero_iff.mp h).resolve_right hpi

end Ramakrishnan
