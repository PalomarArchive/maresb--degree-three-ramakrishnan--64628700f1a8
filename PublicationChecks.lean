import RamakrishnanDescent
import Q23Statement

/-! Independent statements for the degree-three paper. The four named specifications
are defined in the Mathlib-only file RamakrishnanStatement. -/
namespace Ramakrishnan

example : RamakrishnanDegree3Statement := ramakrishnan_degree3
example : RealRogersTranscendenceStatement := real_rogers_transcendence
example : Q23TranscendenceStatement := q23_transcendence
example : Q23StatementExact := q23_statement_exact
example : Q23StatementExact = Q23Statement := rfl

section Descent
variable {K : Type} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]

example (h : NumberFieldVolumeDetection) (s : K →+* ℂ) (c : BlochCycle K)
    (hv : ∀ σ : K →+* ℂ, bwPre σ c.1 = 0) :
    (Submodule.Quotient.mk c : BlochGroup K) = 0 :=
  finite_descent h s c hv

example (h : NumberFieldVolumeDetection) (s : K →+* ℂ) (d : RegulatorData K s) :
    Function.Injective d.reg ∧ ∀ β : BlochGroup K, β ≠ 0 →
      ∀ q : ℂ, Submodule.Quotient.mk q = d.reg β → Transcendental ℚ q :=
  injectivity_of_number_field_detection h d
end Descent

/-- The sextic in Section 6 gives an actual nonzero quotient class whose volume
vanishes at the real place and is nonzero at another embedding. -/
theorem sextic_witness :
    ∃ w : ℝ, w ∈ Set.Ioo (1962/1000) (1963/1000) ∧ Q23.sextic w = 0 ∧
      let K := IntermediateField.adjoin ℚ ({w} : Set ℝ)
      let s := Complex.ofRealHom.comp K.val.toRingHom
      let d := canonicalRegulatorData K s
      Algebra.IsAlgebraic ℚ K ∧ ∃ (β : BlochGroup K) (σ : K →+* ℂ),
        β ≠ 0 ∧ d.bwMap s β = 0 ∧ d.bwMap σ β ≠ 0 := by
  obtain ⟨w, ⟨hw, hf⟩, _⟩ := Q23.isolated
  refine ⟨w, hw, hf, ?_⟩
  let K := IntermediateField.adjoin ℚ ({w} : Set ℝ)
  let s := Complex.ofRealHom.comp K.val.toRingHom
  let d := canonicalRegulatorData K s
  obtain ⟨hK, z, _, _, _, _, hz, σ, hv⟩ :=
    q23_wedge_zero (w := w) (by linarith [hw.1]) hf
  let n : Fin 3 → ℚ := ![-1, 2, 2]
  let b : PreBloch K := ∑ i : Fin 3, n i • Finsupp.single (z i) 1
  have hb : b ∈ BlochCycle K := by
    rw [BlochCycle, LinearMap.mem_ker, map_sum]
    simpa only [map_smul, wedgeMap, Finsupp.linearCombination_single, one_smul] using hz
  let c : BlochCycle K := ⟨b, hb⟩
  let β : BlochGroup K := Submodule.Quotient.mk c
  have vol (τ : K →+* ℂ) :
      d.bwMap τ β = ∑ i : Fin 3, (n i : ℝ) * blochWigner (τ (z i).1) := by
    rw [d.bwMap_spec τ c]
    simp only [c, b, map_sum, map_smul, bwPre, Finsupp.linearCombination_single, one_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def]
  have hσ : d.bwMap σ β ≠ 0 := by rw [vol]; exact hv
  refine ⟨hK, β, σ, fun h => hσ (h ▸ map_zero _), ?_, hσ⟩
  rw [vol]
  apply Finset.sum_eq_zero
  intro i _
  exact mul_eq_zero_of_right _ (blochWigner_ofReal (K.val (z i).1))

#print axioms sextic_witness
end Ramakrishnan
