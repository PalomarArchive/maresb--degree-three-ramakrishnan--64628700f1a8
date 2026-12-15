import Q23Statement
import Q23Theorem

namespace Q23

/-- A positive-coefficient expansion after translation controls the isolating interval. -/
lemma shifted (w : ℝ) :
    sextic w =
      (w-9/5)^6 + 49/5*(w-9/5)^5 + 178/5*(w-9/5)^4 +
      1461/25*(w-9/5)^3 + 5073/125*(w-9/5)^2 +
      17294/3125*(w-9/5) - 35279/15625 := by
  unfold sextic; ring

theorem isolated :
    ∃! w : ℝ, w ∈ Set.Ioo (1962/1000) (1963/1000) ∧ sextic w = 0 := by
  have hc : Continuous (sextic (K := ℝ)) := by unfold sextic; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo
    (by norm_num : (1962:ℝ)/1000 ≤ 1963/1000) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (sextic (1962/1000)) (sextic (1963/1000))
      by norm_num [sextic])
  have hs : StrictMonoOn (sextic (K := ℝ)) (Set.Ioo (1962/1000) (1963/1000)) := by
    intro a ha b hb hab
    rw [shifted, shifted]
    have hp : 0 < a-9/5 := by linarith [ha.1]
    have hq : 0 < b-9/5 := by linarith [hb.1]
    gcongr
  exact ⟨x, ⟨hx,he⟩, fun y hy => hs.injOn hy.1 hx (hy.2.trans he.symm)⟩

/-- The selected number exists as an actual real number satisfying the formula. -/
theorem exists_irrational :
    ∃ w : ℝ, w ∈ Set.Ioo (1962/1000) (1963/1000) ∧ sextic w = 0 ∧ Irrational (level w) := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := isolated
  exact ⟨x,hx,he,irrational_level (by linarith [hx.1]) he⟩

/-- Match the separately elaborated Mathlib-only integral statement. -/
theorem main : Q23Statement := by
  refine ⟨isolated, ?_⟩
  intro w hw hf
  have hh := irrational_level (w := w) hw hf
  convert hh using 1
  change 1/24 - (2*R (1/(1+w*(w^2-2))) + 2*R (1/(w^2-1)) - R (1/w^2))/(4*Real.pi^2)
      = 1/24 - (-R (w^2)⁻¹ + 2*R (1+w*(w^2-2))⁻¹ + 2*R (w^2-1)⁻¹)/(4*Real.pi^2)
  simp only [one_div]
  ring

end Q23

#print Q23Statement
#print axioms Q23.isolated
#print axioms Q23.irrational_level
#print axioms Q23.exists_irrational
#print axioms Q23.main
