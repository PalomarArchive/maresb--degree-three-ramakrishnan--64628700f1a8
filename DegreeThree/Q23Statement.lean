module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-! The statement alone needs only Mathlib. There are no comparison, path,
regulator, topological or numerical parameters in it. -/

@[expose] public section

def Q23Statement : Prop :=
  let f : ℝ → ℝ := fun w => w^6 - w^5 - 4*w^4 + 3*w^3 + 3*w^2 - 2*w + 1
  let R : ℝ → ℝ := fun x =>
    -(∫ t : ℝ in 0..1, Real.log (1-t*x)/t) + Real.log x * Real.log (1-x)/2
  (∃! w : ℝ, w ∈ Set.Ioo (1962/1000) (1963/1000) ∧ f w = 0) ∧
  ∀ w : ℝ, 3/2 < w → f w = 0 →
    Irrational (1/24 -
      (2*R (1/(1+w*(w^2-2))) + 2*R (1/(w^2-1)) - R (1/w^2))/(4*Real.pi^2))
