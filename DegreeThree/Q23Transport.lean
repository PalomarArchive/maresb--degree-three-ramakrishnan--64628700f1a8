module

public import DegreeThree.Q23Imports

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate
open Matrix
open scoped ComplexConjugate

namespace Q23

attribute [local instance] FreeLine.assembled HComparisonTheorem.assembled


variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Pull the de Rham test back to the Betti coordinates of a period matrix. -/
def pre (p : TMatrix ι) (D : Submodule ℂ (ι → ℂ)) :=
  glSub p.P⁻¹ D

lemma mem_pre {p : TMatrix ι} {D : Submodule ℂ (ι → ℂ)} {x : ι → ℂ} :
    x ∈ pre p D ↔ p.P.val *ᵥ x ∈ D := by
  rw [pre, mem_glSub, inv_inv]

lemma image_pre (p : TMatrix ι) (D : Submodule ℂ (ι → ℂ)) :
    p.toSys.dRSub (pre p D) = D := by
  change glSub p.P (glSub p.P⁻¹ D) = D
  rw [← glSub_mul, mul_inv_cancel, glSub_one]

/-- Homogeneity supplies stability for all the Hodge operators. -/
lemma isSub_pre (p : TMatrix ι) (D : Submodule ℂ (ι → ℂ))
    (hr : DefinedOver ℚ (SetLike.coe D))
    (hg : ∀ t : ℂˣ, MatStable (gradeUnit p.deg t).val D)
    (hu : DefinedOver ℚ (SetLike.coe (pre p D))) :
    p.toSys.IsSub (pre p D) := by
  refine ⟨hu, ?_, ?_⟩
  · rw [image_pre]
    exact fun σ _ => hr σ (Fixes.rat σ)
  · intro t v hv
    rw [mem_pre, TMatrix.toSys_T, Units.val_mul, Units.val_mul,
      ← mulVec_mulVec, ← mulVec_mulVec, gl_mulVec_inv_cancel]
    exact hg _ (mem_pre.mp hv)

/-- Only rational equations in de Rham coordinates are fixed by the field
automorphism here. There is no assumption on what it does to periods. -/
theorem transport_pre {p q : TMatrix ι} {σ : GalC}
    (hpq : HConjugate σ p.toSys q.toSys) (D : Submodule ℂ (ι → ℂ))
    (hr : DefinedOver ℚ (SetLike.coe D))
    (hg : ∀ t : ℂˣ, MatStable (gradeUnit p.deg t).val D)
    (hu : DefinedOver ℚ (SetLike.coe (pre p D))) :
    DefinedOver ℚ (SetLike.coe (pre q D)) := by
  obtain ⟨hv, he, _⟩ := hpq.transport.subTransport (isSub_pre p D hr hg hu)
  rw [image_pre, hr.twistSub_eq (Fixes.rat σ)] at he
  have eq := (glSub q.P).injective ((image_pre q D).trans he)
  rw [eq]
  exact hv.defined

end Q23
