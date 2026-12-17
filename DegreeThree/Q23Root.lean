module

public import DegreeThree.Q23Field

@[expose] public section

noncomputable section
open OAI.NumberTheory.Transcendence
open Polynomial
open Q23 (sextic args)
namespace Q23Field

def center : ℂ := ⟨24740031701908971261 / 10^20, 40433633086812311084 / 10^20⟩

set_option maxHeartbeats 2000000 in
lemma residual : ‖sextic center‖ < (1/1000 : ℝ)^6 := by
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num [center, sextic, pow_succ, Complex.mul_re, Complex.mul_im]

lemma product_bound (s : Multiset ℂ) (c : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ a ∈ s, r ≤ ‖c-a‖) : r ^ s.card ≤ ‖(s.map (fun x => c-x)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h a (by simp)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
      (pow_nonneg hr _) (norm_nonneg _)

theorem close_root : ∃ z : ℂ, sextic z = 0 ∧ ‖center-z‖ < 1/1000 := by
  by_contra! h
  have sp := IsAlgClosed.splits ((poly ℚ).map (algebraMap ℚ ℂ))
  apply residual.not_ge
  rw [← ev, sp.aeval_eq_prod_aroots_of_monic (mon ℚ)]
  have he : (aroots (poly ℚ) ℂ).card = 6 := by
    rw [aroots, ← sp.natDegree_eq_card_roots, (mon ℚ).natDegree_map, deg]
  rw [← he]
  apply product_bound _ _ _ (by norm_num)
  intro z hz
  exact h z ((ev z).symm.trans (mem_aroots.mp hz).2)

structure Box (z : ℂ) : Prop where
  re_lower : 24/100 < z.re
  re_upper : z.re < 25/100
  im_lower : 40/100 < z.im
  im_upper : z.im < 41/100

theorem upper_root : ∃ z : ℂ, sextic z = 0 ∧ Box z := by
  obtain ⟨z,hz,he⟩ := close_root
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt he)
  have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt he)
  simp only [Complex.sub_re, Complex.sub_im, center] at hr hi
  exact ⟨z,hz,by constructor <;> linarith⟩

lemma args_map (σ : Groups.GalC) (x : ℂ) : σ ∘ args x = args (σ x) := by
  funext i; fin_cases i <;> simp [args, Q23.vArg, map_ofNat]

/-- All the arithmetic and transport, leaving one analytic statement on a box. -/
theorem reduce (hbox : ∀ z, Box z →
    (∀ i, Q23.Good (args z i)) ∧ Q23.volume (args z) ≠ 0)
    {w : ℝ} (hw : 3/2 < w) (hf : sextic w = 0) : Irrational (Q23.level w) := by
  have hx : sextic (w:ℂ) = 0 := by
    unfold sextic at *
    exact_mod_cast hf
  obtain ⟨y,hy,hb⟩ := upper_root
  obtain ⟨σ,he⟩ := conjugate hx hy
  have he' : σ ∘ args (w:ℂ) = args y := by rw [args_map, he]
  have ha : (w:ℂ) ∈ qbar := mem_algebraicClosure_iff.mpr (integral hx).isAlgebraic
  apply Q23.irrational_of_volume hw hf ha σ
  · intro i
    rw [show σ (args (w:ℂ) i) = args y i from congrFun he' i]
    exact (hbox y hb).1 i
  · rw [he']
    exact (hbox y hb).2

end Q23Field
