module

public import DegreeThree.Q23Rows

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


open Series Set
/-- Principal radial integral. The value of the integrand at zero is irrelevant. -/
def li (z : ℂ) : ℂ := -(∫ t : ℝ in 0..1, Complex.log (1 - (t : ℂ) * z) / (t : ℂ))
def rogers (z : ℂ) : ℂ := li z + Complex.log z * Complex.log (1-z) / 2
def bw (z : ℂ) : ℝ := (li z).im + Real.log ‖z‖ * Complex.arg (1-z)

def g (z : ℂ) : ℂ := Tangent.gauge pole 0 z [false,true]

lemma frame_pair (z : ℂ) : path z [false,true] = g z := by
  rw [path, Tangent.frame, Tangent.residue_eq_X pole 0 false rfl, two_letters]
  simp [Series.exp, univariate_smul_X_apply, List.replicate_succ, g]

lemma dg (z : ℂ) (hs : z ∈ Tangent.slit pole 0) (hn : z ≠ 0) :
    deriv g z = z⁻¹ * Complex.log (1-z) := by
  have h := (Tangent.deriv_gauge_ne pole 0 hs hn [false,true]).deriv
  unfold g
  rw [h, Series.sub_apply, Series.smul_apply, two_letters, two_letters,
      Tangent.residue_eq_X pole 0 false rfl, Tangent.gauge_letter pole 0 hs true]
  simp [Tangent.coeff, letters_eq_zero _ (by decide : [false,true].length ≠ 1),
    pole, div_neg, sub_eq_add_neg, add_comm]

lemma gauge_integral {z : ℂ} (hz : Good z) : g z = -li z := by
  have inc : ∀ t ∈ Set.uIcc (0:ℝ) 1, (t:ℂ) * z ∈ Tangent.slit pole 0 := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    simpa [Complex.real_smul] using (Tangent.starConvex_slit pole 0 (slit hz)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  have an : AnalyticOnNhd ℂ g (Tangent.slit pole 0) := Tangent.analytic_gauge _ _ [false,true]
  let d := fun t : ℝ => deriv g ((t:ℂ) * z) * z
  have dc : ContinuousOn d (Set.uIcc 0 1) :=
    (an.deriv.continuousOn.comp (f := fun t : ℝ => (t:ℂ) * z) (by fun_prop) inc).mul
      continuousOn_const
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => g ((t:ℂ) * z)) (d t) t := by
    intro t ht
    have hc : HasDerivAt (fun x : ℂ => g (x * z)) (d t) (t:ℂ) := by
      simpa [Function.comp_def, d] using
        (an _ (inc t ht)).differentiableAt.hasDerivAt.comp (t:ℂ)
          ((hasDerivAt_id' (t:ℂ)).mul_const z)
    exact hc.comp_ofReal
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd dc.intervalIntegrable
  have h0 : g 0 = 0 := by simp [g, Series.one_apply]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, h0, sub_zero] at eq
  rw [li, neg_neg, ← eq]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hn := hz.1
  dsimp only [d]
  rw [dg _ (inc t (by rw [Set.uIcc_of_le zero_le_one]; exact Set.Ioo_subset_Icc_self ht))
    (mul_ne_zero ht' hn)]
  field_simp

theorem rogers_eq {z : ℂ} (hz : Good z) :
    (path z [true,false] - path z [false,true])/2 = rogers z := by
  unfold rogers
  linear_combination (shuffle_pair hz)/2 - (frame_pair z) - (gauge_integral hz)

end Q23
