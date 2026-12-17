module

public import DegreeThree.RamakrishnanStatement
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Unconditional degree-three Ramakrishnan conjecture over algebraic extensions of `ℚ`

This file imports **only `RamakrishnanStatement` and Mathlib** (no `OAI` or
comparison-library modules). Every definition and theorem specification below is
completely self-contained and is proved in `RamakrishnanBorel.lean` using only
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

namespace Ramakrishnan

/-- **Borel's number-field volume detection theorem in the rational Bloch group.**
For every finite extension `F / ℚ` and every rational Bloch cycle `c : BlochCycle F`,
joint vanishing of the Bloch–Wigner volume at all complex embeddings forces
`[c] = 0` in `BlochGroup F`. -/
def NumberFieldVolumeDetectionStatement : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] (c : BlochCycle F),
    (∀ σ : F →+* ℂ, bwPre σ c.1 = 0) →
    (Submodule.Quotient.mk c : BlochGroup F) = 0

/-- **Unconditional degree-three Ramakrishnan conjecture over algebraic extensions of `ℚ`.**
For every algebraic extension `K / ℚ` and every embedding `s : K →+* ℂ`:
1. Both `reg : BlochGroup K →ₗ[ℚ] ℂ / ℚ` and `bwMap σ : BlochGroup K →ₗ[ℚ] ℝ`
   exist and are unique.
2. Joint vanishing of `bwMap σ β` over all `σ : K →+* ℂ` implies `β = 0`.
3. The normalized complex Rogers regulator `reg : BlochGroup K →ₗ[ℚ] ℂ / ℚ` is
   unconditionally injective.
4. For every nonzero `β : BlochGroup K`, every complex representative `q : ℂ`
   of `reg β` is transcendental over `ℚ`.
5. For any finite tuple `β : Fin r → BlochGroup K` with complex representatives
   `q : Fin r → ℂ` and any `c : Fin r → ℚ`:
   `∑ j, (c j : ℂ) * q j` is algebraic over `ℚ` iff `∑ j, c j • β j = 0`
   iff `∑ j, (c j : ℂ) * q j` is rational; in particular, if `β` is
   `ℚ`-linearly independent, then `1, q 0, ..., q (r - 1)` are `ℚ`-linearly
   independent in `ℂ`. -/
def RamakrishnanUnconditionalStatement : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ),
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
        (LinearIndependent ℚ β → LinearIndependent ℚ (Fin.cons (1 : ℂ) q)))

end Ramakrishnan
