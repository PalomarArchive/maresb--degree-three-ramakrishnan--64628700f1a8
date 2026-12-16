import ShortStatements
namespace Ramakrishnan.Short

example : NumberFieldVolumeDetection =
    (∀ (F : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] (c : BlochCycle F),
      (∀ σ : F →+* ℂ, bwPre σ c.1 = 0) →
      (Submodule.Quotient.mk c : BlochGroup F) = 0) := rfl

/-- The selected embedding, including uniqueness of the specified maps. -/
def Main : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ),
    ∃ d : RegulatorData K s,
      (∀ e : RegulatorData K s, e.reg = d.reg ∧ e.bwMap = d.bwMap) ∧
      Function.Injective d.reg ∧
      ∀ β : BlochGroup K, β ≠ 0 →
        ∀ q : ℂ, Submodule.Quotient.mk q = d.reg β → Transcendental ℚ q

/-- Both equivalences apply to every choice of representatives and rational coefficients.
Linearly independent classes have representatives that are independent together with 1. -/
def Relations : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ)
    (d : RegulatorData K s) (r : ℕ) (β : Fin r → BlochGroup K) (q : Fin r → ℂ),
    (∀ i, Submodule.Quotient.mk (q i) = d.reg (β i)) →
    (∀ c : Fin r → ℚ,
      let a := ∑ i, c i • q i
      let b := ∑ i, c i • β i
      (IsAlgebraic ℚ a ↔ b = 0) ∧ (b = 0 ↔ ∃ x : ℚ, (x : ℂ) = a)) ∧
    (LinearIndependent ℚ β → LinearIndependent ℚ (Fin.cons (1 : ℂ) q))

theorem exact_original_main : Main := short_theorem1
theorem exact_original_relations : Relations := by
  intro K _ _ _ s d r β q hq
  obtain ⟨ha, hr, hi⟩ := short_corollary2 K s d r β q hq
  refine ⟨fun c => ?_, hi⟩
  simpa only [Rat.smul_def] using And.intro (ha c) (hr c).symm

example : NumberFieldVolumeDetection := short_lemma_borel
example (K : Type) [Field K] (s : K →+* ℂ) (d : RegulatorData K s) (β : BlochGroup K) (q : ℂ)
    (hq : Submodule.Quotient.mk q = d.reg β) :
    ((2 * Real.pi * Complex.I) ^ 2).re * q.im = d.bwMap s β := by
  rw [← short_equation2 K s d β q hq, show (2 * Real.pi * Complex.I : ℂ) ^ 2 = ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) by
    rw [mul_pow, Complex.I_sq]; push_cast; ring, Complex.ofReal_re]
example : RamakrishnanUnconditionalStatement := ramakrishnan_degree3_unconditional
#print axioms exact_original_main
#print axioms exact_original_relations
end Ramakrishnan.Short
