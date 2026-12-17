module

public import DegreeThree.BorelInterface
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableExtension
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableWeight
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsFields

/-!
# Bar Chains, Group Homology, and `TelGL` Descent

Reusable `SC.bar` / `Chains` / `Tuple` / `GH` / `TelGL` API wrappers for `BorelGTZCocycle` and `BorelGL2Surj`:

1. **Conjugation invariance on `GH`** (`gh_push_conj`, `gh_push_permGL`, `gh_av_generalLinear`):
   wraps `GH.push_eq_of_conjugate` from `StableExtension.lean` so permutation averaging on
   `GL (Rows r) K` acts as the identity on group homology `GH`.
2. **Homogeneous 3-chains, 3-cycles, and 3-cocycles** (`barTuple3`, `d_barTuple3`, `d_barTuple4`,
   `mkCycle3`, `evalChain3`, `evalCocycle3`): wraps `Tuple` from `RingsFields.lean` and
   `Cx.desc` from `Geo/Cx/Basic.lean` so any right-invariant homogeneous 3-cocycle
   `c : (Fin 4 → G) → V` satisfying the 5-term relation descends directly to a `ℚ`-linear map
   `GH G (-3) →ₗ[ℚ] V`.
3. **Künneth cross-product wrapper** (`gh_cross3`): wraps `GH.cross` from `StableWeight.lean`.
4. **`TelGL` degree-3 universal property** (`stageGL3`, `stageGL3_natural`, `stageGL3_surj`,
   `telGLDesc3`, `telGLDesc3_stageGL3`, `telGLDesc3_natural`, `telGLDesc3_ext`): descends any
   stabilization- and doubling-compatible family `f r : GH (GL (Rows r) K) (-3) →ₗ[ℚ] V`
   directly to `Limit3 K →ₗ[ℚ] V` with automatic permutation-average compatibility and naturality.
-/

@[expose] public section

noncomputable section

namespace Ramakrishnan.BorelSurge

open CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cx
open OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

/-! ## 1. Conjugation invariance on `GH` and `GL` permutation averaging -/

section Conjugation

variable {G : Type} [Group G] {i : ℤ}

/-- Inner automorphisms (conjugation) act trivially on rational group homology `GH G i`. -/
lemma gh_push_conj (a : G) :
    GH.push (i := i) (MulAut.conj a).toMonoidHom = AddMonoidHom.id (GH G i) := by
  have h : GH.push (i := i) (MulAut.conj a).toMonoidHom = GH.push (.id G) :=
    GH.push_eq_of_conjugate (MulAut.conj a).toMonoidHom (.id G) a⁻¹ fun v => by
      simp [MulAut.conj_apply, mul_assoc]
  rw [h]
  ext x
  exact GH.push_id x

@[simp] lemma gh_push_conj_apply (a : G) (x : GH G i) :
    GH.push (MulAut.conj a).toMonoidHom x = x :=
  DFunLike.congr_fun (gh_push_conj a) x

/-- Conjugation by a permutation matrix acts trivially on `GH (GL (Rows r) K) i`. -/
@[simp] lemma gh_push_permGL (K : Type) [CommRing K] {r : ℕ}
    (σ : Equiv.Perm (Rows r)) (x : GH (GL (Rows r) K) i) :
    GH.push ((generalLinear K).perm σ) x = x :=
  gh_push_conj_apply (permMatrix K σ) x

/-- The symmetric-group average `(generalLinear K).av` is the identity on `GH (GL (Rows r) K) i`. -/
@[simp] lemma gh_av_generalLinear (K : Type) [CommRing K] {r : ℕ}
    (x : GH (GL (Rows r) K) i) :
    (generalLinear K).av x = x := by
  exact (generalLinear K).post_av (AddMonoidHom.id _) x fun σ => gh_push_permGL K σ x

end Conjugation

/-! ## 2. Homogeneous 3-chains, 3-cycles, and 3-cocycle descent on `Chains G` -/

section BarTuples

variable {G J : Type} [Group G] [Group J]

/-- A homogeneous 3-chain `q • [g 0, g 1, g 2, g 3]` in `(Chains G).E (-3)`. -/
def barTuple3 (g : Fin 4 → G) (q : ℚ := 1) : (Chains G).E (-3) :=
  Tuple.single (n := 3) (by decide) g q

/-- A homogeneous 2-chain `q • [g 0, g 1, g 2]` in `(Chains G).E (-2)`. -/
def barTuple2 (g : Fin 3 → G) (q : ℚ := 1) : (Chains G).E (-2) :=
  Tuple.single (n := 2) (by decide) g q

/-- A homogeneous 4-chain `q • [g 0, g 1, g 2, g 3, g 4]` in `(Chains G).E (-4)`. -/
def barTuple4 (g : Fin 5 → G) (q : ℚ := 1) : (Chains G).E (-4) :=
  Tuple.single (n := 4) (by decide) g q

lemma barTuple3_mul (g : Fin 4 → G) (h : G) (q : ℚ) :
    barTuple3 (fun i => g i * h) q = barTuple3 g q :=
  congrArg (fun f : ℚ →+ (Chains G).E (-3) => f q) (Tuple.single_mul (by decide) g h)

lemma barTuple3_map (φ : G →* J) (g : Fin 4 → G) (q : ℚ) :
    (chainsMap φ).f (-3) (barTuple3 g q) = barTuple3 (φ ∘ g) q :=
  Tuple.map_single φ (by decide) g q

lemma barTuple3_smul (g : Fin 4 → G) (r q : ℚ) :
    barTuple3 g (r * q) = r • barTuple3 g q :=
  SC.single_smul (nerve (SingleObj G)) (by decide) (Tuple.simplex g) r q

/-- Explicit 4-term boundary formula for a homogeneous 3-tuple. -/
lemma d_barTuple3 (g : Fin 4 → G) (q : ℚ) :
    (Chains G).d (i := -3) (j := -2) (by decide) (barTuple3 g q) =
      barTuple2 (g ∘ (0 : Fin 4).succAbove) q -
      barTuple2 (g ∘ (1 : Fin 4).succAbove) q +
      barTuple2 (g ∘ (2 : Fin 4).succAbove) q -
      barTuple2 (g ∘ (3 : Fin 4).succAbove) q := by
  rw [barTuple3, Tuple.d_single (n := 2) (by decide) (by decide), Fin.sum_univ_four]
  have h0 : Cx.sign (0 : Fin 4).val = 1 := by decide
  have h1 : Cx.sign (1 : Fin 4).val = -1 := by decide
  have h2 : Cx.sign (2 : Fin 4).val = 1 := by decide
  have h3 : Cx.sign (3 : Fin 4).val = -1 := by decide
  rw [h0, h1, h2, h3]
  simp only [barTuple2, one_zsmul, neg_smul]
  abel

/-- Explicit 5-term boundary formula for a homogeneous 4-tuple. -/
lemma d_barTuple4 (g : Fin 5 → G) (q : ℚ) :
    (Chains G).d (i := -4) (j := -3) (by decide) (barTuple4 g q) =
      barTuple3 (g ∘ (0 : Fin 5).succAbove) q -
      barTuple3 (g ∘ (1 : Fin 5).succAbove) q +
      barTuple3 (g ∘ (2 : Fin 5).succAbove) q -
      barTuple3 (g ∘ (3 : Fin 5).succAbove) q +
      barTuple3 (g ∘ (4 : Fin 5).succAbove) q := by
  rw [barTuple4, Tuple.d_single (n := 3) (by decide) (by decide), Fin.sum_univ_five]
  have h0 : Cx.sign (0 : Fin 5).val = 1 := by decide
  have h1 : Cx.sign (1 : Fin 5).val = -1 := by decide
  have h2 : Cx.sign (2 : Fin 5).val = 1 := by decide
  have h3 : Cx.sign (3 : Fin 5).val = -1 := by decide
  have h4 : Cx.sign (4 : Fin 5).val = 1 := by decide
  rw [h0, h1, h2, h3, h4]
  simp only [barTuple3, one_zsmul, neg_smul]
  abel

/-- Construct a homology class in `GH G (-3)` from a 3-chain with vanishing boundary. -/
def mkCycle3 (z : (Chains G).E (-3))
    (_hz : (Chains G).d (i := -3) (j := -2) (by decide) z = 0) : GH G (-3) :=
  (Chains G).cl z

lemma mkCycle3_cycle (z : (Chains G).E (-3))
    (hz : (Chains G).d (i := -3) (j := -2) (by decide) z = 0) :
    (Chains G).Cycle z := by
  rw [Cx.cycle_iff (j := -2) (by decide)]
  exact hz

lemma mkCycle3_push (φ : G →* J) (z : (Chains G).E (-3))
    (hz : (Chains G).d (i := -3) (j := -2) (by decide) z = 0) :
    GH.push φ (mkCycle3 z hz) =
      mkCycle3 ((chainsMap φ).f (-3) z) (by
        rw [(chainsMap φ).comm (by decide), hz, map_zero]) :=
  Cx.Hom.H_cl (chainsMap φ) (mkCycle3_cycle z hz)

section Cocycle

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Evaluate a function `c : (Fin 4 → G) → V` on rational 3-chains `(Chains G).E (-3)`. -/
def evalChain3 (c : (Fin 4 → G) → V) : (Chains G).E (-3) →+ V :=
  Tuple.desc fun {n} h v =>
    (LinearMap.toSpanSingleton ℚ V (c (v ∘ Fin.cast (by omega)))).toAddMonoidHom

lemma evalChain3_barTuple3 (c : (Fin 4 → G) → V)
    (hinv : ∀ (g : Fin 4 → G) (h : G), c (fun i => g i * h) = c g)
    (g : Fin 4 → G) (q : ℚ) :
    evalChain3 c (barTuple3 g q) = q • c g := by
  rw [evalChain3, barTuple3, Tuple.desc_single]
  · rfl
  · intro h
    change q • c (fun i => g i * h) = q • c g
    rw [hinv g h]

lemma evalChain3_d_zero (c : (Fin 4 → G) → V)
    (hinv : ∀ (g : Fin 4 → G) (h : G), c (fun i => g i * h) = c g)
    (hcoc : ∀ g : Fin 5 → G,
      c (g ∘ (0 : Fin 5).succAbove) -
      c (g ∘ (1 : Fin 5).succAbove) +
      c (g ∘ (2 : Fin 5).succAbove) -
      c (g ∘ (3 : Fin 5).succAbove) +
      c (g ∘ (4 : Fin 5).succAbove) = 0)
    (w : (Chains G).E (-4)) :
    evalChain3 c ((Chains G).d (i := -4) (j := -3) (by decide) w) = 0 := by
  induction w using Tuple.induction with
  | zero => simp
  | add x y ih jh => rw [map_add, map_add, ih, jh, add_zero]
  | single n hn v q =>
    obtain rfl : n = 4 := by omega
    change evalChain3 c ((Chains G).d (by decide) (barTuple4 v q)) = 0
    rw [d_barTuple4, map_add, map_sub, map_add, map_sub]
    simp only [evalChain3_barTuple3 c hinv]
    rw [← smul_sub, ← smul_add, ← smul_sub, ← smul_add, hcoc v, smul_zero]

/-- Descend a right-invariant homogeneous 3-cocycle `c : (Fin 4 → G) → V` to a `ℚ`-linear map
`GH G (-3) →ₗ[ℚ] V`. -/
def evalCocycle3 (c : (Fin 4 → G) → V)
    (hinv : ∀ (g : Fin 4 → G) (h : G), c (fun i => g i * h) = c g)
    (hcoc : ∀ g : Fin 5 → G,
      c (g ∘ (0 : Fin 5).succAbove) -
      c (g ∘ (1 : Fin 5).succAbove) +
      c (g ∘ (2 : Fin 5).succAbove) -
      c (g ∘ (3 : Fin 5).succAbove) +
      c (g ∘ (4 : Fin 5).succAbove) = 0) :
    GH G (-3) →ₗ[ℚ] V :=
  (Cx.desc (Chains G) (evalChain3 c)
    (fun x y _ _ => map_add (evalChain3 c) x y)
    (fun x hx => by
      rw [Cx.bdry_iff (i := -4) (by decide)] at hx
      obtain ⟨w, rfl⟩ := hx
      exact evalChain3_d_zero c hinv hcoc w)).toRatLinearMap

@[simp] lemma evalCocycle3_cl (c : (Fin 4 → G) → V) (hinv) (hcoc)
    {z : (Chains G).E (-3)} (hz : (Chains G).Cycle z) :
    evalCocycle3 c hinv hcoc ((Chains G).cl z) = evalChain3 c z := by
  unfold evalCocycle3
  rw [AddMonoidHom.coe_toRatLinearMap, Cx.desc_cl _ _ _ hz]

lemma evalCocycle3_mkCycle3 (c : (Fin 4 → G) → V) (hinv) (hcoc)
    (z : (Chains G).E (-3)) (hz : (Chains G).d (i := -3) (j := -2) (by decide) z = 0) :
    evalCocycle3 c hinv hcoc (mkCycle3 z hz) = evalChain3 c z :=
  evalCocycle3_cl c hinv hcoc (mkCycle3_cycle z hz)

lemma evalCocycle3_push {W : Type*} [AddCommGroup W] [Module ℚ W]
    (φ : G →* J) (ψ : V →ₗ[ℚ] W)
    (cG : (Fin 4 → G) → V) (hinvG) (hcocG)
    (cJ : (Fin 4 → J) → W) (hinvJ) (hcocJ)
    (hcompat : ∀ g : Fin 4 → G, cJ (φ ∘ g) = ψ (cG g))
    (x : GH G (-3)) :
    evalCocycle3 cJ hinvJ hcocJ (GH.push φ x) =
      ψ (evalCocycle3 cG hinvG hcocG x) := by
  obtain ⟨z, hz, rfl⟩ := Cx.cl_surj x
  rw [GH.push, Cx.Hom.H_cl _ hz, evalCocycle3_cl _ _ _ (hz.map _), evalCocycle3_cl _ _ _ hz]
  clear hz
  induction z using Tuple.induction with
  | zero => simp
  | add a b ih jh => simp only [map_add, ih, jh]
  | single n hn v q =>
    obtain rfl : n = 3 := by omega
    change evalChain3 cJ ((chainsMap φ).f (-3) (barTuple3 v q)) = ψ (evalChain3 cG (barTuple3 v q))
    rw [barTuple3_map, evalChain3_barTuple3 cJ hinvJ, evalChain3_barTuple3 cG hinvG,
      map_smul, hcompat]

end Cocycle

/-- Künneth cross-product `GH G (-1) →+ GH J (-2) →+ GH (G × J) (-3)` from `StableWeight.lean`. -/
def gh_cross12 : GH G (-1) →+ GH J (-2) →+ GH (G × J) (-3) :=
  GH.cross (by decide)

end BarTuples

/-! ## 3. `TelGL` degree-3 universal property for `Limit3 K` -/

section TelGLDescent

/-- Canonical stage inclusion `GH (GL (Rows r) K) (-3) →ₗ[ℚ] Limit3 K`. -/
def stageGL3 (K : Type) [CommRing K] (r : ℕ) :
    GH (GL (Rows r) K) (-3) →ₗ[ℚ] Limit3 K :=
  ((generalLinear K).stage (-3) r).toRatLinearMap

lemma stageGL3_apply (K : Type) [CommRing K] (r : ℕ) (x : GH (GL (Rows r) K) (-3)) :
    stageGL3 K r x = ((intoTelGL r).app (CommRingCat.of K)).H (-3) x := rfl

lemma stageGL3_natural {F E : Type} [CommRing F] [CommRing E] (f : F →+* E)
    (r : ℕ) (x : GH (GL (Rows r) F) (-3)) :
    limit3Map f (stageGL3 F r x) =
      stageGL3 E r (GH.push (Matrix.GeneralLinearGroup.map f) x) := by
  have h := congrArg (fun u => Cx.Hom.H u (-3))
    ((intoTelGL r).naturality (CommRingCat.ofHom f))
  rw [Cx.comp_H, Cx.comp_H] at h
  exact (DFunLike.congr_fun h x).symm

lemma stageGL3_surj (K : Type) [CommRing K] (x : Limit3 K) :
    ∃ r y, stageGL3 K r y = x :=
  telGL_surj (R := CommRingCat.of K) x

lemma telGLDesc3_ext {K : Type} [CommRing K] {V : Type*} [AddCommGroup V] [Module ℚ V]
    {φ ψ : Limit3 K →ₗ[ℚ] V}
    (h : ∀ r (x : GH (GL (Rows r) K) (-3)), φ (stageGL3 K r x) = ψ (stageGL3 K r x)) :
    φ = ψ := by
  ext x
  obtain ⟨r, y, rfl⟩ := stageGL3_surj K x
  exact h r y

/-- Universal property of `Limit3 K`: any family of `ℚ`-linear maps
`f r : GH (GL (Rows r) K) (-3) →ₗ[ℚ] V` that is invariant under stabilization and doubles under
block-doubling descends uniquely to `Limit3 K →ₗ[ℚ] V`. Permutation invariance is automatic from
conjugation invariance (`gh_push_permGL`). -/
def telGLDesc3 {K : Type} [CommRing K] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : ∀ r, GH (GL (Rows r) K) (-3) →ₗ[ℚ] V)
    (hstab : ∀ r (x : GH (GL (Rows r) K) (-3)),
      f (r + 1) (GH.push ((generalLinear K).stab r) x) = f r x)
    (hdbl : ∀ r (x : GH (GL (Rows r) K) (-3)),
      f (r + 1) (GH.push ((generalLinear K).dbl r) x) = f r x + f r x) :
    Limit3 K →ₗ[ℚ] V :=
  (Cx.tel.HDesc (t := (generalLinear K).step) (fun r => (f r).toAddMonoidHom) fun r x => by
    change f (r + 1) (((generalLinear K).step r).H (-3) x) = f r x
    rw [(generalLinear K).step_H (by decide) x, map_add, map_smul, map_smul,
      Blocks.double_apply, Blocks.stabilize_apply,
      gh_av_generalLinear, gh_av_generalLinear, hdbl, hstab,
      ← two_smul ℚ (f r x), smul_smul, ← add_smul, ca_add_cb, one_smul]).toRatLinearMap

@[simp] lemma telGLDesc3_stageGL3 {K : Type} [CommRing K] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : ∀ r, GH (GL (Rows r) K) (-3) →ₗ[ℚ] V) (hstab) (hdbl)
    (r : ℕ) (x : GH (GL (Rows r) K) (-3)) :
    telGLDesc3 f hstab hdbl (stageGL3 K r x) = f r x := by
  exact Cx.tel.HDesc_ι (t := (generalLinear K).step) (fun r => (f r).toAddMonoidHom)
    (fun r x => by
      change f (r + 1) (((generalLinear K).step r).H (-3) x) = f r x
      rw [(generalLinear K).step_H (by decide) x, map_add, map_smul, map_smul,
        Blocks.double_apply, Blocks.stabilize_apply,
        gh_av_generalLinear, gh_av_generalLinear, hdbl, hstab,
        ← two_smul ℚ (f r x), smul_smul, ← add_smul, ca_add_cb, one_smul]) x

lemma telGLDesc3_natural {F E : Type} [CommRing F] [CommRing E]
    {VF VE : Type*} [AddCommGroup VF] [Module ℚ VF] [AddCommGroup VE] [Module ℚ VE]
    (i : F →+* E) (ψ : VF →ₗ[ℚ] VE)
    (fF : ∀ r, GH (GL (Rows r) F) (-3) →ₗ[ℚ] VF) (hstabF) (hdblF)
    (fE : ∀ r, GH (GL (Rows r) E) (-3) →ₗ[ℚ] VE) (hstabE) (hdblE)
    (hcompat : ∀ r (x : GH (GL (Rows r) F) (-3)),
      ψ (fF r x) = fE r (GH.push (Matrix.GeneralLinearGroup.map i) x))
    (x : Limit3 F) :
    ψ (telGLDesc3 fF hstabF hdblF x) = telGLDesc3 fE hstabE hdblE (limit3Map i x) := by
  obtain ⟨r, y, rfl⟩ := stageGL3_surj F x
  rw [stageGL3_natural, telGLDesc3_stageGL3, telGLDesc3_stageGL3, hcompat]

end TelGLDescent

end Ramakrishnan.BorelSurge
