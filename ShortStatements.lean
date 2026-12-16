import RamakrishnanBorel
import RegulatorVolume

/-!
# The three main results

Injectivity and transcendence of the regulator at one embedding (Theorem 1), its rational
relations (Corollary 2) and volume detection over number fields (Lemma 3). The volume
identity (2) is at the end.
-/

noncomputable section

namespace Ramakrishnan

section ShortPaper

variable (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ)

/-- **Theorem 1 (Unconditional Degree-Three Ramakrishnan Conjecture).**
For every algebraic extension `K / ℚ` and embedding `s : K →+* ℂ`, the normalized
complex regulator `reg : BlochGroup K →ₗ[ℚ] ℂ / ℚ` is injective, and every
representative `q` of `reg β` for `β ≠ 0` is transcendental over `ℚ`. -/
theorem short_theorem1 :
    ∃ d : RegulatorData K s,
      (∀ d' : RegulatorData K s, d'.reg = d.reg ∧ d'.bwMap = d.bwMap) ∧
      Function.Injective d.reg ∧
      ∀ β : BlochGroup K, β ≠ 0 →
        ∀ q : ℂ, Submodule.Quotient.mk q = d.reg β → Transcendental ℚ q := by
  obtain ⟨d, huniq, _, hinj, htr, _⟩ := ramakrishnan_degree3_unconditional K s
  exact ⟨d, huniq, hinj, htr⟩

/-- **Corollary 2 (Algebraic and Rational Relations Among Regulator Representatives).**
For any classes `β₁, ..., βᵣ ∈ BlochGroup K` with representatives `qⱼ + ℚ = reg(βⱼ)`
and any `c ∈ ℚʳ`, `∑ cⱼ qⱼ ∈ ℚ̄ ↔ ∑ cⱼ βⱼ = 0 ↔ ∑ cⱼ qⱼ ∈ ℚ`. In particular, if the
`βⱼ` are `ℚ`-linearly independent, then `1, q₁, ..., qᵣ` are `ℚ`-linearly independent. -/
theorem short_corollary2 (d : RegulatorData K s) (r : ℕ)
    (β : Fin r → BlochGroup K) (q : Fin r → ℂ)
    (hq : ∀ j, Submodule.Quotient.mk (q j) = d.reg (β j)) :
    (∀ c : Fin r → ℚ, IsAlgebraic ℚ (∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0) ∧
    (∀ c : Fin r → ℚ, (∃ q0 : ℚ, (q0 : ℂ) = ∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0) ∧
    (LinearIndependent ℚ β → LinearIndependent ℚ (Fin.cons (1 : ℂ) q)) := by
  obtain ⟨e, huniq, _, _, _, hcor⟩ := ramakrishnan_degree3_unconditional K s
  have hreg : d.reg = e.reg := (huniq d).1
  exact hcor r β q (fun j => (hq j).trans (congrArg (fun f => f (β j)) hreg))

/-- **Lemma 3 (Borel Volume Detection over Number Fields).** -/
theorem short_lemma_borel : NumberFieldVolumeDetectionStatement :=
  numberFieldVolumeDetection_statement

omit [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] in
/-- **Equation (2).** With `T = (2πi)² = -4π²`, every representative `q` of the regulator of `β`
at `s` satisfies `T Im q = D_s(β)`. -/
theorem short_equation2 (d : RegulatorData K s) (β : BlochGroup K) (q : ℂ)
    (hq : Submodule.Quotient.mk q = d.reg β) :
    -(4 * Real.pi ^ 2) * q.im = d.bwMap s β :=
  regulator_volume d β q hq

end ShortPaper

#print axioms short_theorem1
#print axioms short_corollary2
#print axioms short_lemma_borel
#print axioms short_equation2

end Ramakrishnan
