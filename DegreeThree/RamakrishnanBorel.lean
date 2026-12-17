module

public import DegreeThree.RamakrishnanUnconditionalStatement
public import DegreeThree.RamakrishnanDescent
public import DegreeThree.BorelUpstream
public import DegreeThree.BorelPinch
public import DegreeThree.BorelSpan
public import DegreeThree.BorelGL2Surj

/-!
# Unconditional Degree-Three Ramakrishnan Conjecture

Combines the parts of the proof of Borel's theorem:
- `BorelUpstream`: OpenAI's formalized Borel rank upper bound `finrank ℚ (Limit3 E) ≤ r₂(E)`
  for totally complex number fields `E`, plus field-extension injectivity `limit3Map f`.
- `BorelSpan`: Complex spanning of Bloch–Wigner volume vectors `span ℂ (range (bwVecC E)) = ⊤`
  via arithmetic interpolation / path independence.
- `BorelGL2Surj` (importing `BorelPreBlochSymm` and `BorelGTZCocycle`): Natural `ℚ`-linear
  surjection `gtzLimit K : Limit3 K →ₗ[ℚ] BlochGroup K` constructed via the all-rank
  Garoufalidis–Thurston–Zickert flag cocycle and Dupont–Sah `GL₂` surjectivity.
- `BorelPinch`: Dimension pinch and quadratic extension descent `F ↪ F(i)` yielding
  `NumberFieldVolumeDetection` for every number field `F / ℚ`.

Combined with `RamakrishnanDescent` and `RamakrishnanMain`, this yields the
unconditional degree-three Ramakrishnan conjecture over every algebraic extension `K / ℚ`.
-/

@[expose] public section

noncomputable section

namespace Ramakrishnan

/-- **Unconditional Borel Volume Detection over Number Fields.**
For every finite extension `F / ℚ` and every rational Bloch cycle `c : BlochCycle F`,
if `bwPre σ c.1 = 0` for all `σ : F →+* ℂ`, then `[c] = 0` in `BlochGroup F`. -/
theorem numberFieldVolumeDetection : NumberFieldVolumeDetection :=
  BorelSurge.numberFieldVolumeDetection_of_surjection
    BorelSurge.upstreamBorelPackage
    BorelSurge.totallyComplexBlochSpan
    BorelSurge.naturalBlochSurjection

/-- Definitional agreement between the Mathlib-only public specification
`NumberFieldVolumeDetectionStatement` and `NumberFieldVolumeDetection`. -/
theorem numberFieldVolumeDetection_statement : NumberFieldVolumeDetectionStatement :=
  numberFieldVolumeDetection

/-- **Unconditional Joint Volume Detection over Arbitrary Algebraic Extensions `K / ℚ`.** -/
theorem all_volume_detection_unconditional
    {K : Type} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    {s : K →+* ℂ} (d : RegulatorData K s) (β : BlochGroup K)
    (hv : ∀ σ : K →+* ℂ, d.bwMap σ β = 0) : β = 0 :=
  all_volume_detection numberFieldVolumeDetection d β hv

/-- **Unconditional Injectivity and Transcendence of `d.reg : BlochGroup K →ₗ[ℚ] ℂ / ℚ`.** -/
theorem injectivity_unconditional
    {K : Type} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    {s : K →+* ℂ} (d : RegulatorData K s) :
    Function.Injective d.reg ∧
    ∀ β : BlochGroup K, β ≠ 0 →
      ∀ q : ℂ, Submodule.Quotient.mk q = d.reg β → Transcendental ℚ q :=
  injectivity_of_number_field_detection numberFieldVolumeDetection d

private lemma quotient_mk_rat_mul (c : ℚ) (q : ℂ) :
    (Submodule.Quotient.mk ((c : ℂ) * q) : CQ) = c • (Submodule.Quotient.mk q : CQ) := by
  have h : (c : ℂ) * q = c • q := (Rat.smul_def c q).symm
  rw [h]
  exact Submodule.Quotient.mk_smul (LinearMap.range (Algebra.linearMap ℚ ℂ)) c q

private lemma quotient_mk_linear_comb {r : ℕ} (c : Fin r → ℚ) (q : Fin r → ℂ) :
    (Submodule.Quotient.mk (∑ j, (c j : ℂ) * q j) : CQ) =
      ∑ j, c j • (Submodule.Quotient.mk (q j) : CQ) := by
  change (LinearMap.range (Algebra.linearMap ℚ ℂ)).mkQ (∑ j, (c j : ℂ) * q j) =
    ∑ j, c j • (LinearMap.range (Algebra.linearMap ℚ ℂ)).mkQ (q j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact quotient_mk_rat_mul (c j) (q j)

/-- **Unconditional Degree-Three Ramakrishnan Conjecture over Algebraic Extensions of `ℚ`.**
Proves `RamakrishnanUnconditionalStatement` using only `[propext, Classical.choice, Quot.sound]`. -/
theorem ramakrishnan_degree3_unconditional : RamakrishnanUnconditionalStatement := by
  intro K _ _ _ s
  obtain ⟨d, huniq, _, _, _, _⟩ := ramakrishnan_degree3 K s
  have hdet : ∀ β : BlochGroup K, (∀ σ : K →+* ℂ, d.bwMap σ β = 0) → β = 0 :=
    all_volume_detection_unconditional d
  obtain ⟨hinj, htr⟩ := injectivity_unconditional d
  refine ⟨d, huniq, hdet, hinj, htr, ?_⟩
  intro r β q hq
  have hmk_sum (c : Fin r → ℚ) :
      (Submodule.Quotient.mk (∑ j, (c j : ℂ) * q j) : CQ) = d.reg (∑ j, c j • β j) := by
    rw [quotient_mk_linear_comb c q, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hq j]
  have hrat_iff (c : Fin r → ℚ) :
      (∃ q0 : ℚ, (q0 : ℂ) = ∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0 := by
    constructor
    · rintro ⟨q0, hq0⟩
      have h0 : (Submodule.Quotient.mk (∑ j, (c j : ℂ) * q j) : CQ) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨q0, hq0⟩
      rw [hmk_sum c] at h0
      exact hinj (h0.trans (map_zero d.reg).symm)
    · intro hβ0
      have h0 : (Submodule.Quotient.mk (∑ j, (c j : ℂ) * q j) : CQ) = 0 := by
        rw [hmk_sum c, hβ0, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have halg_iff (c : Fin r → ℚ) :
      IsAlgebraic ℚ (∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0 := by
    constructor
    · intro halg
      by_contra hne
      exact htr (∑ j, c j • β j) hne (∑ j, (c j : ℂ) * q j) (hmk_sum c) halg
    · intro hβ0
      obtain ⟨q0, hq0⟩ := (hrat_iff c).mpr hβ0
      rw [← hq0]
      exact isAlgebraic_algebraMap q0
  refine ⟨halg_iff, hrat_iff, ?_⟩
  intro hli
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) + ∑ j : Fin r, (g j.succ : ℂ) * q j = 0 := by
    rw [Fin.sum_univ_succ] at hg
    simpa only [Fin.cons_zero, Fin.cons_succ, Rat.smul_def, mul_one] using hg
  have hrat : ∃ q0 : ℚ, (q0 : ℂ) = ∑ j : Fin r, (g j.succ : ℂ) * q j :=
    ⟨-g 0, by push_cast; linear_combination -hsum⟩
  have hβ0 : ∑ j : Fin r, g j.succ • β j = 0 := (hrat_iff (fun j => g j.succ)).mp hrat
  have hsucc : ∀ j : Fin r, g j.succ = 0 := (Fintype.linearIndependent_iff.mp hli) _ hβ0
  have hg0 : g 0 = 0 := by
    have h0c : (g 0 : ℂ) = 0 := by
      have hs0 : ∑ j : Fin r, (g j.succ : ℂ) * q j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hsucc j]; simp
      rw [hs0, add_zero] at hsum
      exact hsum
    exact_mod_cast h0c
  intro i
  refine Fin.cases hg0 hsucc i


end Ramakrishnan
