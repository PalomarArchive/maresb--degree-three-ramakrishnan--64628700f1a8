module

public import DegreeThree.RamakrishnanDescent
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableTelescope
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Shared definitions for the proof of Borel's theorem in degree three

The other `Borel` files import this one. It defines:
1. `Limit3 K` and `limit3Map f` (the degree-3 stable GL homology telescope from `OAI`).
2. `sendBloch f : BlochGroup F →ₗ[ℚ] BlochGroup E` (functoriality of `BlochGroup`).
3. `bwVec` / `bwVecC` (the joint Bloch–Wigner volume vector across infinite places).
4. The statements `UpstreamBorelPackage`, `TotallyComplexBlochSpan`,
   `NaturalBlochSurjection`, and `NaturalBlochInjection`.
-/

@[expose] public section

noncomputable section

namespace Ramakrishnan.BorelSurge

open scoped TensorProduct
open CategoryTheory NumberField
open OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

/-! ## 1. Stable GL degree-3 homology telescope -/

/-- Degree-3 rational homology of the stable GL telescope of a commutative ring `K`. -/
abbrev Limit3 (K : Type) [CommRing K] : Type :=
  (TelGL.obj (CommRingCat.of K)).H (-3)

/-- Functorial `ℚ`-linear map on `Limit3` induced by a ring homomorphism `f : F →+* E`. -/
def limit3Map {F E : Type} [CommRing F] [CommRing E] (f : F →+* E) :
    Limit3 F →ₗ[ℚ] Limit3 E :=
  ((TelGL.map (CommRingCat.ofHom f)).H (-3)).toRatLinearMap

lemma limit3Map_apply {F E : Type} [CommRing F] [CommRing E] (f : F →+* E) (x : Limit3 F) :
    limit3Map f x = (TelGL.map (CommRingCat.ofHom f)).H (-3) x := rfl

/-! ## 2. Functoriality of `BlochGroup` along field homomorphisms -/

/-- Push a point of `F \ {0, 1}` along a field homomorphism `i : F →+* E`. -/
def sendPoint {F E : Type} [Field F] [Field E] (i : F →+* E) (z : Punc F) : Punc E :=
  ⟨i z.1, (map_ne_zero i).mpr z.2.1, fun h => z.2.2 (i.injective (h.trans (map_one i).symm))⟩

/-- Push a formal pre-Bloch chain along a field homomorphism `i : F →+* E`. -/
def sendPre {F E : Type} [Field F] [Field E] (i : F →+* E) : PreBloch F →ₗ[ℚ] PreBloch E :=
  Finsupp.linearCombination ℚ (fun z => Finsupp.single (sendPoint i z) (1 : ℚ))

@[simp] lemma sendPre_single {F E : Type} [Field F] [Field E] (i : F →+* E) (z : Punc F) (q : ℚ) :
    sendPre i (Finsupp.single z q) = Finsupp.single (sendPoint i z) q := by
  simp [sendPre, Finsupp.smul_single]

private def sendUnit {F E : Type} [Field F] [Field E] (i : F →+* E) :
    Additive Fˣ →ₗ[ℤ] Additive Eˣ :=
  (MonoidHom.toAdditive (Units.map i.toMonoidHom)).toIntLinearMap

lemma sendPre_wedge {F E : Type} [Field F] [Field E] (i : F →+* E) (c : PreBloch F)
    (hc : wedgeMap F c = 0) : wedgeMap E (sendPre i c) = 0 := by
  let u := LinearMap.baseChange ℚ (sendUnit i)
  have hpos (z : Punc F) :
      u (unitTensor (Units.mk0 z.1 z.2.1)) =
        unitTensor (Units.mk0 (sendPoint i z).1 (sendPoint i z).2.1) := by
    unfold unitTensor u
    rw [LinearMap.baseChange_tmul]
    congr 1
    apply Additive.toMul.injective
    apply Units.ext
    rfl
  have hneg (z : Punc F) :
      u (unitTensor (Units.mk0 (1 - z.1) (sub_ne_zero.mpr z.2.2.symm))) =
        unitTensor (Units.mk0 (1 - (sendPoint i z).1)
          (sub_ne_zero.mpr (sendPoint i z).2.2.symm)) := by
    unfold unitTensor u
    rw [LinearMap.baseChange_tmul]
    congr 1
    apply Additive.toMul.injective
    apply Units.ext
    change i (1 - z.1) = 1 - i z.1
    rw [map_sub, map_one]
  have hterm (z : Punc F) :
      TensorProduct.map u u (wedgeTerm z) = wedgeTerm (sendPoint i z) := by
    simp only [wedgeTerm, map_sub, TensorProduct.map_tmul, hpos, hneg]
  have hcomp :
      (wedgeMap E).comp (sendPre i) = (TensorProduct.map u u).comp (wedgeMap F) := by
    ext z
    simp [wedgeMap, sendPre, hterm]
  have := LinearMap.congr_fun hcomp c
  simp only [LinearMap.comp_apply] at this
  rw [this, hc, map_zero]

/-- Push a Bloch cycle along a field homomorphism `i : F →+* E`. -/
def sendCycle {F E : Type} [Field F] [Field E] (i : F →+* E) :
    BlochCycle F →ₗ[ℚ] BlochCycle E where
  toFun c := ⟨sendPre i c.1, LinearMap.mem_ker.mpr (sendPre_wedge i c.1 (LinearMap.mem_ker.mp c.2))⟩
  map_add' c₁ c₂ := Subtype.ext (map_add (sendPre i) c₁.1 c₂.1)
  map_smul' q c := Subtype.ext (map_smul (sendPre i) q c.1)

lemma sendPre_fiveTerm {F E : Type} [Field F] [Field E] (i : F →+* E)
    (x y : Punc F) (h : x.1 ≠ y.1) :
    sendPre i (fiveTermElem x y h) =
      fiveTermElem (sendPoint i x) (sendPoint i y) (fun he => h (i.injective he)) := by
  have he : (sendPoint i x).1 ≠ (sendPoint i y).1 := fun e => h (i.injective e)
  have e₁ : sendPoint i (puncDiv h) = puncDiv he := Subtype.ext (map_div₀ i _ _)
  have e₂ : sendPoint i (puncOneSubDiv h) = puncOneSubDiv he := by
    apply Subtype.ext
    simp [puncOneSubDiv, sendPoint]
  have e₃ : sendPoint i (puncInvSubDiv h) = puncInvSubDiv he := by
    apply Subtype.ext
    simp [puncInvSubDiv, sendPoint]
  simp only [fiveTermElem, map_add, map_sub, sendPre_single, e₁, e₂, e₃]

lemma sendCycle_mem_fiveTerm {F E : Type} [Field F] [Field E] (i : F →+* E)
    {c : BlochCycle F} (hc : c ∈ fiveTermSub F) : sendCycle i c ∈ fiveTermSub E := by
  let rel (L : Type) [Field L] : Set (PreBloch L) :=
    {v | ∃ (x y : Punc L) (h : x.1 ≠ y.1), v = fiveTermElem x y h}
  have m : Submodule.span ℚ (rel F) ≤ (Submodule.span ℚ (rel E)).comap (sendPre i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, h, rfl⟩
    exact Submodule.subset_span ⟨_, _, _, sendPre_fiveTerm i x y h⟩
  exact m hc

/-- Push a Bloch group class along a field homomorphism `i : F →+* E`. -/
def sendBloch {F E : Type} [Field F] [Field E] (i : F →+* E) :
    BlochGroup F →ₗ[ℚ] BlochGroup E :=
  Submodule.mapQ (fiveTermSub F) (fiveTermSub E) (sendCycle i) fun _ hc =>
    sendCycle_mem_fiveTerm i hc

@[simp] lemma sendBloch_mk {F E : Type} [Field F] [Field E] (i : F →+* E) (c : BlochCycle F) :
    sendBloch i (Submodule.Quotient.mk c) = Submodule.Quotient.mk (sendCycle i c) := rfl

lemma bwPre_sendPre {F E : Type} [Field F] [Field E] (i : F →+* E)
    (τ : E →+* ℂ) (c : PreBloch F) :
    bwPre τ (sendPre i c) = bwPre (τ.comp i) c := by
  have hcomp : (bwPre τ).comp (sendPre i) = bwPre (τ.comp i) := by
    ext z
    simp [bwPre, sendPre, sendPoint]
  exact LinearMap.congr_fun hcomp c

/-! ## 3. Joint Bloch–Wigner volume vector across infinite places -/

/-- Well-defined Bloch–Wigner volume map `B(F)_ℚ →ₗ[ℚ] ℝ` at an embedding `σ : F →+* ℂ`. -/
def bwBloch {F : Type} [Field F] (σ : F →+* ℂ) : BlochGroup F →ₗ[ℚ] ℝ :=
  Submodule.liftQ (fiveTermSub F) ((bwPre σ).comp (BlochCycle F).subtype) <| by
    intro c hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
    have hspan : Submodule.span ℚ {β : PreBloch F |
        ∃ (x y : Punc F) (hxy : x.1 ≠ y.1), β = fiveTermElem x y hxy} ≤
        LinearMap.ker (bwPre σ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, hxy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      exact bwPre_fiveTerm σ x y hxy
    exact LinearMap.mem_ker.mp (hspan hc)

@[simp] lemma bwBloch_mk {F : Type} [Field F] (σ : F →+* ℂ) (c : BlochCycle F) :
    bwBloch σ (Submodule.Quotient.mk c) = bwPre σ c.1 := rfl

lemma bwBloch_sendBloch {F E : Type} [Field F] [Field E] (i : F →+* E)
    (τ : E →+* ℂ) (β : BlochGroup F) :
    bwBloch τ (sendBloch i β) = bwBloch (τ.comp i) β := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ β
  exact bwPre_sendPre i τ c.1

/-- Joint Bloch–Wigner volume vector across all infinite places of a number field `E`. -/
def bwVec (E : Type) [Field E] [NumberField E] :
    BlochGroup E →ₗ[ℚ] (InfinitePlace E → ℝ) :=
  LinearMap.pi fun v => bwBloch v.embedding

/-- Complexified joint Bloch–Wigner volume vector `B(E)_ℚ →ₗ[ℚ] (InfinitePlace E → ℂ)`. -/
def bwVecC (E : Type) [Field E] [NumberField E] :
    BlochGroup E →ₗ[ℚ] (InfinitePlace E → ℂ) :=
  LinearMap.pi fun v => (Complex.ofRealLI.restrictScalars ℚ).comp (bwBloch v.embedding)

lemma bwVec_eq_zero_iff_forall_emb {E : Type} [Field E] [NumberField E] (β : BlochGroup E) :
    bwVec E β = 0 ↔ ∀ σ : E →+* ℂ, bwBloch σ β = 0 := by
  constructor
  · intro h σ
    let v : InfinitePlace E := InfinitePlace.mk σ
    have hv : bwBloch v.embedding β = 0 := congrFun h v
    rcases InfinitePlace.embedding_mk_eq σ with h1 | h2
    · rwa [h1] at hv
    · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ β
      have hconj : bwPre (ComplexEmbedding.conjugate σ) c.1 = - bwPre σ c.1 := by
        have hcomp : bwPre (ComplexEmbedding.conjugate σ) = -(bwPre σ) := by
          ext z
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, bwPre,
            Finsupp.linearCombination_single, one_smul, LinearMap.neg_apply,
            ComplexEmbedding.conjugate_coe_eq]
          exact blochWigner_conj (σ z.1)
        exact LinearMap.congr_fun hcomp c.1
      simp only [bwBloch_mk] at hv ⊢
      rw [h2, hconj, neg_eq_zero] at hv
      exact hv
  · intro h
    ext v
    exact h v.embedding

/-! ## 4. Statements proved in the other files -/

/-- Proved in `BorelUpstream`: Borel's rank bound and field-extension injectivity on `Limit3`. -/
structure UpstreamBorelPackage : Prop where
  finrank_le : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E],
    Module.Finite ℚ (Limit3 E) ∧
    Module.finrank ℚ (Limit3 E) ≤ Fintype.card (InfinitePlace E)
  field_injective : ∀ {F E : Type} [Field F] [Field E] [CharZero F] (f : F →+* E),
    Function.Injective (limit3Map f)

/-- Proved in `BorelSpan`: Bloch–Wigner volume vectors span `InfinitePlace E → ℂ` over `ℂ`
for every totally complex number field `E`. -/
def TotallyComplexBlochSpan : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E],
    Submodule.span ℂ (Set.range (bwVecC E)) = ⊤

/-- Proved in `BorelGL2Surj`: a natural `ℚ`-linear surjection
`Limit3 K ↠ BlochGroup K` for every number field `K`. -/
structure NaturalBlochSurjection : Prop where
  exists_family :
    ∃ (Ψ : ∀ (K : Type) [Field K] [NumberField K], Limit3 K →ₗ[ℚ] BlochGroup K),
      (∀ (K : Type) [Field K] [NumberField K], Function.Surjective (Ψ K)) ∧
      (∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
        (f : F →+* E) (x : Limit3 F),
        sendBloch f (Ψ F x) = Ψ E (limit3Map f x))

/-- An alternative to the surjection, not proved here: a natural `ℚ`-linear injection
`BlochGroup K ↪ Limit3 K` for every number field `K`. -/
structure NaturalBlochInjection : Prop where
  exists_family :
    ∃ (Φ : ∀ (K : Type) [Field K] [NumberField K], BlochGroup K →ₗ[ℚ] Limit3 K),
      (∀ (K : Type) [Field K] [NumberField K], Function.Injective (Φ K)) ∧
      (∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
        (f : F →+* E) (β : BlochGroup F),
        limit3Map f (Φ F β) = Φ E (sendBloch f β))

end Ramakrishnan.BorelSurge
