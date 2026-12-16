import RamakrishnanBorel

/-! Four theorem statements, numbered as in an earlier draft. The examples below
apply four compiled proofs to the displayed goals. All public definitions
(`complexLi2`, `complexRogers`, `realRogers`, `blochWigner`, `BlochGroup`,
`nyWedgeGen`, `RegulatorData`) and public theorem specifications live in the
Mathlib-only files `RamakrishnanStatement.lean` and
`RamakrishnanUnconditionalStatement.lean`. -/

namespace Ramakrishnan

-- Theorem 1.1. Unconditional degree-three Ramakrishnan conjecture over algebraic
-- extensions of ℚ: uniqueness of RegulatorData, unconditional volume detection,
-- injectivity of reg, transcendence of every nonzero class, and the
-- algebraic/rational linear-combination dichotomy.
example : RamakrishnanUnconditionalStatement := ramakrishnan_degree3_unconditional

example (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ) :
    ∃ d : RegulatorData K s,
      (∀ d' : RegulatorData K s, d'.reg = d.reg ∧ d'.bwMap = d.bwMap) ∧
      (∀ β : BlochGroup K, (∀ σ : K →+* ℂ, d.bwMap σ β = 0) → β = 0) ∧
      Function.Injective d.reg ∧
      (∀ β : BlochGroup K, β ≠ 0 →
        ∀ q : ℂ, Submodule.Quotient.mk q = d.reg β → Transcendental ℚ q) ∧
      (∀ (r : ℕ) (β : Fin r → BlochGroup K) (q : Fin r → ℂ),
        (∀ j, Submodule.Quotient.mk (q j) = d.reg (β j)) →
        (∀ c : Fin r → ℚ, IsAlgebraic ℚ (∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0) ∧
        (∀ c : Fin r → ℚ, (∃ q0 : ℚ, (q0 : ℂ) = ∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0) ∧
        (LinearIndependent ℚ β → LinearIndependent ℚ (Fin.cons (1 : ℂ) q))) :=
  ramakrishnan_degree3_unconditional K s
#print axioms ramakrishnan_degree3_unconditional

-- Theorem 1.2. Real Rogers specialization on (0, 1) with explicit integral.
example (x : ℝ) :
    realRogers x =
      -(∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * x) / t) +
        Real.log x * Real.log (1 - x) / 2 := rfl

example (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (s : K →+* ℝ) (m : ℕ) (z : Fin m → Punc K) (n : Fin m → ℚ) (c₀ : ℚ)
    (hreal : ∀ i, s (z i).1 ∈ Set.Ioo (0 : ℝ) 1)
    (hcycle : (∑ i, n i • wedgeTerm (z i)) = 0)
    (hvol : ∃ σ : K →+* ℂ, ∑ i, (n i : ℝ) * blochWigner (σ (z i).1) ≠ 0) :
    let value := (c₀ : ℝ) + (∑ i, (n i : ℝ) * realRogers (s (z i).1)) / (4 * Real.pi ^ 2)
    Transcendental ℚ value ∧ Irrational value :=
  real_rogers_transcendence K s m z n c₀ hreal hcycle hvol
#print axioms real_rogers_transcendence

-- Theorem 1.3. Unconditional Borel volume detection over all number fields F / ℚ.
example : NumberFieldVolumeDetectionStatement = NumberFieldVolumeDetection := rfl

example (F : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] (c : BlochCycle F)
    (hv : ∀ σ : F →+* ℂ, bwPre σ c.1 = 0) :
    (Submodule.Quotient.mk c : BlochGroup F) = 0 :=
  numberFieldVolumeDetection F c hv
#print axioms numberFieldVolumeDetection

-- Theorem 1.4. Direct single-conjugate-volume transcendence without Borel's theorem.
example (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ) :
    ∃ d : RegulatorData K s,
      (∀ d' : RegulatorData K s, d'.reg = d.reg ∧ d'.bwMap = d.bwMap) ∧
      (∀ β : BlochGroup K, (∃ σ : K →+* ℂ, d.bwMap σ β ≠ 0) →
        d.reg β ≠ 0 ∧ ∀ q : ℂ, Submodule.Quotient.mk q = d.reg β → Transcendental ℚ q) ∧
      (∀ β : BlochGroup K, d.reg β = 0 → ∀ σ : K →+* ℂ, d.bwMap σ β = 0) ∧
      (∀ (r : ℕ) (β : Fin r → BlochGroup K),
        LinearIndependent ℚ (fun j (σ : K →+* ℂ) => d.bwMap σ (β j)) →
        LinearIndependent ℚ (d.reg ∘ β) ∧
        ∀ q : Fin r → ℂ, (∀ j, Submodule.Quotient.mk (q j) = d.reg (β j)) →
          ∀ c : Fin r → ℚ, c ≠ 0 → Transcendental ℚ (∑ j, (c j : ℂ) * q j)) := by
  obtain ⟨d, hu, ht, hk, hi, _⟩ := ramakrishnan_degree3 K s
  exact ⟨d, hu, ht, hk, hi⟩
#print axioms ramakrishnan_degree3

end Ramakrishnan
