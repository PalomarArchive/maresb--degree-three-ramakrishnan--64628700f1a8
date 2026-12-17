module

public import DegreeThree.ShortStatements

/-!
# Proofs of the statements in `Challenge.lean`

The definitions are those of `DegreeThree/RamakrishnanStatement.lean`. The proofs are assembled
in `DegreeThree/RamakrishnanBorel.lean` and `DegreeThree/RegulatorVolume.lean`.
-/

public section

namespace Ramakrishnan

/- With this instance, which the proof imports, Lean would find the addition of `ℂ` by another
path than in `Challenge.lean`, and the two statements would not match literally. -/
attribute [-instance] instCommCStarAlgebraComplex

theorem regulator_injective_transcendental
    (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ) :
    ∃ d : RegulatorData K s,
      (∀ d' : RegulatorData K s, d'.reg = d.reg ∧ d'.bwMap = d.bwMap) ∧
      Function.Injective d.reg ∧
      ∀ β : BlochGroup K, β ≠ 0 →
        ∀ q : ℂ, Submodule.Quotient.mk q = d.reg β → Transcendental ℚ q :=
  short_theorem1 K s

theorem algebraic_combination_iff
    (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ)
    (d : RegulatorData K s) (r : ℕ) (β : Fin r → BlochGroup K) (q : Fin r → ℂ)
    (hq : ∀ j, Submodule.Quotient.mk (q j) = d.reg (β j)) :
    (∀ c : Fin r → ℚ, IsAlgebraic ℚ (∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0) ∧
    (∀ c : Fin r → ℚ, (∃ q0 : ℚ, (q0 : ℂ) = ∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0) ∧
    (LinearIndependent ℚ β → LinearIndependent ℚ (Fin.cons (1 : ℂ) q)) :=
  short_corollary2 K s d r β q hq

theorem borel_volume_detection
    (F : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] (c : BlochCycle F)
    (h : ∀ σ : F →+* ℂ, bwPre σ c.1 = 0) :
    (Submodule.Quotient.mk c : BlochGroup F) = 0 :=
  short_lemma_borel F c h

theorem volume_eq (K : Type) [Field K] (s : K →+* ℂ)
    (d : RegulatorData K s) (β : BlochGroup K) (q : ℂ)
    (hq : Submodule.Quotient.mk q = d.reg β) :
    -(4 * Real.pi ^ 2) * q.im = d.bwMap s β :=
  short_equation2 K s d β q hq

end Ramakrishnan
