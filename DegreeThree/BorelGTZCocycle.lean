module

public import DegreeThree.BorelPreBlochSymm
public import DegreeThree.BorelMotivicHedge
public import DegreeThree.BorelUpstream
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Garoufalidis–Thurston–Zickert (GTZ) All-Rank `GL_n` Flag Cross-Ratio Map

For any field `K` of characteristic `0` and every `n : ℕ`, we construct the GTZ all-rank
cross-ratio homomorphism `gtzMapN K n : GH (GL (Fin n) K) (-3) →ₗ[ℚ] BlochGroup K` (zero for
`n < 2`), specialize to `gtzMap K r := gtzMapN K (size r)` at dyadic rank `size r = 2^r`,
prove naturality, stabilization, mixed-block vanishing, and doubling, and descend to
`gtzLimit K : Limit3 K →ₗ[ℚ] BlochGroup K`.
-/

@[expose] public section

noncomputable section

namespace Ramakrishnan.BorelSurge

open scoped TensorProduct
open CategoryTheory Matrix
open Ramakrishnan
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cx
open OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

/-! ## 1. Right-invariant acyclic subcomplexes of the homogeneous bar complex -/

section AcyclicSubcomplex

variable {G : Type} [Group G]

/-- A right-`G`-invariant subcomplex of the homogeneous bar complex satisfying the
Dupont–Zickert finite-cone acyclicity property. -/
structure AcyclicSub (G : Type) [Group G] where
  mem : ∀ {k : ℕ}, (Fin (k + 1) → G) → Prop
  mul_right : ∀ {k} (v : Fin (k + 1) → G) (h : G), mem v → mem (fun i => v i * h)
  face : ∀ {k} (v : Fin (k + 2) → G) (p : Fin (k + 2)), mem v → mem (v ∘ p.succAbove)
  nonempty0 : ∃ g : G, mem (fun _ : Fin 1 => g)
  cone : ∀ {k} (S : Finset (Fin (k + 1) → G)), (∀ v ∈ S, mem v) →
    ∃ g : G, ∀ v ∈ S, mem (Fin.cons g v)

/-- Unquotiented rational homogeneous `k`-chains `(Fin (k + 1) → G) →₀ ℚ`. -/
abbrev RawChain (G : Type) (k : ℕ) : Type := (Fin (k + 1) → G) →₀ ℚ

/-- Right `G`-action on `RawChain G k` via `(v, h) ↦ (i ↦ v i * h)`. -/
def rawAct {k : ℕ} (h : G) : RawChain G k →ₗ[ℚ] RawChain G k :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Fin (k + 1) → G => fun i => v i * h)

@[simp] lemma rawAct_single {k : ℕ} (h : G) (v : Fin (k + 1) → G) (q : ℚ) :
    rawAct h (Finsupp.single v q) = Finsupp.single (fun i => v i * h) q :=
  Finsupp.mapDomain_single

lemma rawAct_one {k : ℕ} (c : RawChain G k) : rawAct (1 : G) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single v q => simp

lemma rawAct_mul {k : ℕ} (h₁ h₂ : G) (c : RawChain G k) :
    rawAct h₂ (rawAct h₁ c) = rawAct (h₁ * h₂) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single v q =>
    simp only [rawAct_single, mul_assoc]

/-- Alternating face-sum boundary on `RawChain G`. -/
def rawD {k : ℕ} : RawChain G (k + 1) →ₗ[ℚ] RawChain G k :=
  Finsupp.linearCombination ℚ fun v : Fin (k + 2) → G =>
    ∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) • Finsupp.single (v ∘ p.succAbove) 1

omit [Group G] in
lemma rawD_single {k : ℕ} (v : Fin (k + 2) → G) (q : ℚ) :
    rawD (Finsupp.single v q) =
      ∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) • Finsupp.single (v ∘ p.succAbove) q := by
  simp only [rawD, Finsupp.linearCombination_single, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]

lemma rawD_act {k : ℕ} (h : G) (c : RawChain G (k + 1)) :
    rawD (rawAct h c) = rawAct h (rawD c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single v q =>
    simp only [rawAct_single, rawD_single, map_sum, map_smul]
    rfl

private lemma cx_sign_succ (n : ℕ) : Cx.sign ((n + 1 : ℕ) : ℤ) = -Cx.sign (n : ℤ) := by
  simp [Cx.sign, Int.negOnePow_succ]

lemma alt_sum_double_zero {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin (k + 3) → Fin (k + 2) → M)
    (hf : ∀ p j : Fin (k + 2), p ≤ j → f p.castSucc j = f j.succ p) :
    (∑ p : Fin (k + 3), ∑ j : Fin (k + 2),
      ((Cx.sign p.val : ℚ) * (Cx.sign j.val : ℚ)) • f p j) = 0 := by
  have hsplit : ∀ p : Fin (k + 3),
      ∑ j : Fin (k + 2), ((Cx.sign p.val : ℚ) * (Cx.sign j.val : ℚ)) • f p j =
        (∑ j : Fin (k + 2) with j.castSucc < p,
          ((Cx.sign p.val : ℚ) * (Cx.sign j.val : ℚ)) • f p j) +
        (∑ j : Fin (k + 2) with p ≤ j.castSucc,
          ((Cx.sign p.val : ℚ) * (Cx.sign j.val : ℚ)) • f p j) := by
    intro p
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (k + 2) => j.castSucc < p)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp [not_lt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hbij :
      (∑ p : Fin (k + 3), ∑ j : Fin (k + 2) with j.castSucc < p,
        ((Cx.sign p.val : ℚ) * (Cx.sign j.val : ℚ)) • f p j) =
      -(∑ p : Fin (k + 3), ∑ j : Fin (k + 2) with p ≤ j.castSucc,
        ((Cx.sign p.val : ℚ) * (Cx.sign j.val : ℚ)) • f p j) := by
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x => ⟨x.2.castSucc, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩⟩)
      (fun y => ⟨y.2.succ, ⟨min y.1.val (k + 1), by omega⟩⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hfx⟩
      have hlt : x.2.val < x.1.val := (Finset.mem_filter.mp hfx).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change x.2.val ≤ x.1.val - 1
      omega
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨_, hfy⟩
      have hle : y.1.val ≤ y.2.val := (Finset.mem_filter.mp hfy).2
      have hlt2 : y.2.val < k + 2 := y.2.isLt
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change min y.1.val (k + 1) < y.2.val + 1
      omega
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hfx⟩
      have hlt : x.2.val < x.1.val := (Finset.mem_filter.mp hfx).2
      have hlt2 : x.2.val < k + 2 := x.2.isLt
      refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_))
      · change x.1.val - 1 + 1 = x.1.val; omega
      · change min x.2.val (k + 1) = x.2.val; omega
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨_, hfy⟩
      have hle : y.1.val ≤ y.2.val := (Finset.mem_filter.mp hfy).2
      have hlt2 : y.2.val < k + 2 := y.2.isLt
      refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_))
      · change min y.1.val (k + 1) = y.1.val; omega
      · change y.2.val + 1 - 1 = y.2.val; omega
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hfx⟩
      have hlt : x.2.val < x.1.val := (Finset.mem_filter.mp hfx).2
      let q : Fin (k + 2) := ⟨x.1.val - 1, by have := x.1.isLt; omega⟩
      have hq : q.succ = x.1 := Fin.ext (by change x.1.val - 1 + 1 = x.1.val; omega)
      have hle : x.2 ≤ q := by change x.2.val ≤ x.1.val - 1; omega
      have hfx_eq : f x.1 x.2 = f x.2.castSucc q := by
        rw [← hq]
        exact (hf x.2 q hle).symm
      rw [hfx_eq, ← neg_smul]
      congr 1
      change (Cx.sign x.1.val : ℚ) * (Cx.sign x.2.val : ℚ) =
        -((Cx.sign x.2.val : ℚ) * (Cx.sign q.val : ℚ))
      have hval : x.1.val = q.val + 1 := by rw [← hq]; rfl
      rw [hval, cx_sign_succ]
      push_cast
      ring
  rw [hbij, neg_add_cancel]

private lemma succAbove_succAbove_comm {k : ℕ} (p j : Fin (k + 2)) (hpj : p ≤ j)
    (i : Fin (k + 1)) :
    p.castSucc.succAbove (j.succAbove i) = j.succ.succAbove (p.succAbove i) := by
  have hpj' : p.val ≤ j.val := hpj
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

omit [Group G] in
lemma rawD_rawD {k : ℕ} (c : RawChain G (k + 2)) :
    rawD (rawD c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single v q =>
    rw [rawD_single, map_sum]
    simp only [map_smul, rawD_single, Finset.smul_sum, smul_smul]
    refine alt_sum_double_zero (fun p j => Finsupp.single ((v ∘ p.succAbove) ∘ j.succAbove) q) ?_
    intro p j hpj
    congr 1
    ext i
    simp only [Function.comp_apply]
    congr 1
    exact succAbove_succAbove_comm p j hpj i

/-- Augmentation on `RawChain G 0`. -/
def rawAug : RawChain G 0 →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ : Fin 1 → G => (1 : ℚ))

omit [Group G] in
@[simp] lemma rawAug_single (v : Fin 1 → G) (q : ℚ) :
    rawAug (Finsupp.single v q) = q := by
  simp [rawAug]

lemma rawAug_act (h : G) (c : RawChain G 0) :
    rawAug (rawAct h c) = rawAug c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single v q => simp

/-- Cone operator `s_g : RawChain G k →ₗ[ℚ] RawChain G (k + 1)` prepending `g`. -/
def rawCone {k : ℕ} (g : G) : RawChain G k →ₗ[ℚ] RawChain G (k + 1) :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Fin (k + 1) → G => Fin.cons g v)

omit [Group G] in
@[simp] lemma rawCone_single {k : ℕ} (g : G) (v : Fin (k + 1) → G) (q : ℚ) :
    rawCone g (Finsupp.single v q) = Finsupp.single (Fin.cons g v) q :=
  Finsupp.mapDomain_single

omit [Group G] in
lemma rawD_rawCone_zero (g : G) (c : RawChain G 0) :
    rawD (rawCone g c) = c - rawAug c • Finsupp.single (fun _ : Fin 1 => g) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, add_smul]
    abel
  | single v q =>
    rw [rawCone_single, rawD_single, Fin.sum_univ_two, rawAug_single]
    have h0 : Cx.sign (0 : Fin 2).val = 1 := by decide
    have h1 : Cx.sign (1 : Fin 2).val = -1 := by decide
    have e0 : Fin.cons g v ∘ (0 : Fin 2).succAbove = v := Tuple.insert_zero g v
    have e1 : Fin.cons g v ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => g := by
      ext i; fin_cases i; rfl
    rw [h0, h1, e0, e1]
    simp [sub_eq_add_neg, Finsupp.smul_single]

omit [Group G] in
lemma rawD_rawCone_succ {k : ℕ} (g : G) (c : RawChain G (k + 1)) :
    rawD (rawCone g c) = c - rawCone g (rawD c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add]
    abel
  | single v q =>
    rw [rawCone_single, rawD_single, Fin.sum_univ_succ, rawD_single, map_sum]
    have h0 : Cx.sign ((0 : Fin (k + 3)).val : ℤ) = 1 := by simp [Cx.sign]
    have e0 : Fin.cons g v ∘ (0 : Fin (k + 3)).succAbove = v := Tuple.insert_zero g v
    rw [h0, e0, Int.cast_one, one_smul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have es : Fin.cons g v ∘ j.succ.succAbove = Fin.cons g (v ∘ j.succAbove) :=
      Tuple.insert_succ g v j
    rw [es, map_smul, rawCone_single, Fin.val_succ, cx_sign_succ, Int.cast_neg, neg_smul]

/-- Predicate that a raw chain is supported in an `AcyclicSub`. -/
def InSub (P : AcyclicSub G) {k : ℕ} (c : RawChain G k) : Prop :=
  ∀ v ∈ c.support, P.mem v

lemma inSub_zero (P : AcyclicSub G) {k : ℕ} : InSub P (0 : RawChain G k) := by
  intro v hv; simp at hv

lemma inSub_single (P : AcyclicSub G) {k : ℕ} {v : Fin (k + 1) → G} (hv : P.mem v) (q : ℚ) :
    InSub P (Finsupp.single v q) := by
  intro w hw
  have hweq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  rwa [hweq]

lemma inSub_add (P : AcyclicSub G) {k : ℕ} {a b : RawChain G k}
    (ha : InSub P a) (hb : InSub P b) : InSub P (a + b) := by
  classical
  intro v hv
  rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
  · exact ha v h
  · exact hb v h

lemma inSub_neg (P : AcyclicSub G) {k : ℕ} {a : RawChain G k} (ha : InSub P a) :
    InSub P (-a) := by
  intro v hv
  rw [Finsupp.support_neg] at hv
  exact ha v hv

lemma inSub_sub (P : AcyclicSub G) {k : ℕ} {a b : RawChain G k}
    (ha : InSub P a) (hb : InSub P b) : InSub P (a - b) := by
  rw [sub_eq_add_neg]
  exact inSub_add P ha (inSub_neg P hb)

lemma inSub_smul (P : AcyclicSub G) {k : ℕ} (q : ℚ) {a : RawChain G k} (ha : InSub P a) :
    InSub P (q • a) := by
  intro v hv
  exact ha v (Finsupp.support_smul hv)

lemma inSub_sum (P : AcyclicSub G) {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → RawChain G k) (hf : ∀ i ∈ s, InSub P (f i)) :
    InSub P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inSub_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inSub_add P (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma inSub_act (P : AcyclicSub G) {k : ℕ} (h : G) {c : RawChain G k} (hc : InSub P c) :
    InSub P (rawAct h c) := by
  classical
  intro v hv
  have hmem := Finsupp.mapDomain_support hv
  rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
  exact P.mul_right w h (hc w hw)

lemma exists_cone_inSub (P : AcyclicSub G) {k : ℕ} {c : RawChain G k} (hc : InSub P c) :
    ∃ g : G, InSub P (rawCone g c) := by
  classical
  obtain ⟨g, hg⟩ := P.cone c.support hc
  refine ⟨g, fun v hv => ?_⟩
  have hmem := Finsupp.mapDomain_support hv
  rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
  exact hg w hw

/-- Helper: given a right-equivariant family of `k`-chains `d : (Fin (m+1) → G) → RawChain G k`
landing in `P` and killed by `rawAug` (if `k = 0`) or `rawD` (if `k > 0`), construct a
right-equivariant family `f : (Fin (m+1) → G) → RawChain G (k+1)` in `P` with `rawD (f v) = d v`. -/
private lemma exists_equivariant_fill_zero (P : AcyclicSub G) {m : ℕ}
    (d : (Fin (m + 1) → G) → RawChain G 0)
    (hsub : ∀ v, InSub P (d v))
    (heq : ∀ v h, d (fun i => v i * h) = rawAct h (d v))
    (haug : ∀ v, rawAug (d v) = 0) :
    ∃ f : (Fin (m + 1) → G) → RawChain G 1,
      (∀ v, InSub P (f v)) ∧
      (∀ v h, f (fun i => v i * h) = rawAct h (f v)) ∧
      (∀ v, rawD (f v) = d v) := by
  let base (w : Fin (m + 1) → G) : G := Classical.choose (exists_cone_inSub P (hsub w))
  have hbase (w : Fin (m + 1) → G) : InSub P (rawCone (base w) (d w)) :=
    Classical.choose_spec (exists_cone_inSub P (hsub w))
  let norm (v : Fin (m + 1) → G) : Fin (m + 1) → G := fun i => v i * (v 0)⁻¹
  refine ⟨fun v => rawAct (v 0) (rawCone (base (norm v)) (d (norm v))), ?_, ?_, ?_⟩
  · intro v
    exact inSub_act P (v 0) (hbase (norm v))
  · intro v h
    have hnorm : norm (fun i => v i * h) = norm v := by
      ext i
      simp only [norm, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    dsimp only
    rw [hnorm, rawAct_mul]
  · intro v
    rw [rawD_act, rawD_rawCone_zero, haug, zero_smul, sub_zero, ← heq]
    congr 1
    ext i
    simp [norm]

private lemma exists_equivariant_fill_succ (P : AcyclicSub G) {m k : ℕ}
    (d : (Fin (m + 1) → G) → RawChain G (k + 1))
    (hsub : ∀ v, InSub P (d v))
    (heq : ∀ v h, d (fun i => v i * h) = rawAct h (d v))
    (hcyc : ∀ v, rawD (d v) = 0) :
    ∃ f : (Fin (m + 1) → G) → RawChain G (k + 2),
      (∀ v, InSub P (f v)) ∧
      (∀ v h, f (fun i => v i * h) = rawAct h (f v)) ∧
      (∀ v, rawD (f v) = d v) := by
  let base (w : Fin (m + 1) → G) : G := Classical.choose (exists_cone_inSub P (hsub w))
  have hbase (w : Fin (m + 1) → G) : InSub P (rawCone (base w) (d w)) :=
    Classical.choose_spec (exists_cone_inSub P (hsub w))
  let norm (v : Fin (m + 1) → G) : Fin (m + 1) → G := fun i => v i * (v 0)⁻¹
  refine ⟨fun v => rawAct (v 0) (rawCone (base (norm v)) (d (norm v))), ?_, ?_, ?_⟩
  · intro v
    exact inSub_act P (v 0) (hbase (norm v))
  · intro v h
    have hnorm : norm (fun i => v i * h) = norm v := by
      ext i
      simp only [norm, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    dsimp only
    rw [hnorm, rawAct_mul]
  · intro v
    rw [rawD_act, rawD_rawCone_succ, hcyc, map_zero, sub_zero, ← heq]
    congr 1
    ext i
    simp [norm]

/-- A right-`G`-equivariant chain lift of the homogeneous bar complex into an `AcyclicSub P`
in degrees `0, 1, 2, 3, 4`. -/
structure AcyclicLift4 (P : AcyclicSub G) where
  f0 : (Fin 1 → G) → RawChain G 0
  f1 : (Fin 2 → G) → RawChain G 1
  f2 : (Fin 3 → G) → RawChain G 2
  f3 : (Fin 4 → G) → RawChain G 3
  f4 : (Fin 5 → G) → RawChain G 4
  sub0 : ∀ v, InSub P (f0 v)
  sub1 : ∀ v, InSub P (f1 v)
  sub2 : ∀ v, InSub P (f2 v)
  sub3 : ∀ v, InSub P (f3 v)
  sub4 : ∀ v, InSub P (f4 v)
  eq0 : ∀ v h, f0 (fun i => v i * h) = rawAct h (f0 v)
  eq1 : ∀ v h, f1 (fun i => v i * h) = rawAct h (f1 v)
  eq2 : ∀ v h, f2 (fun i => v i * h) = rawAct h (f2 v)
  eq3 : ∀ v h, f3 (fun i => v i * h) = rawAct h (f3 v)
  eq4 : ∀ v h, f4 (fun i => v i * h) = rawAct h (f4 v)
  aug0 : ∀ v, rawAug (f0 v) = 1
  d1 : ∀ v, rawD (f1 v) = ∑ p : Fin 2, (Cx.sign p.val : ℚ) • f0 (v ∘ p.succAbove)
  d2 : ∀ v, rawD (f2 v) = ∑ p : Fin 3, (Cx.sign p.val : ℚ) • f1 (v ∘ p.succAbove)
  d3 : ∀ v, rawD (f3 v) = ∑ p : Fin 4, (Cx.sign p.val : ℚ) • f2 (v ∘ p.succAbove)
  d4 : ∀ v, rawD (f4 v) = ∑ p : Fin 5, (Cx.sign p.val : ℚ) • f3 (v ∘ p.succAbove)

private lemma alt_face_cancel {H : Type} {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : (Fin (k + 1) → H) → M)
    (v : Fin (k + 3) → H) :
    (∑ p : Fin (k + 3), (Cx.sign p.val : ℚ) •
      ∑ j : Fin (k + 2), (Cx.sign j.val : ℚ) • f ((v ∘ p.succAbove) ∘ j.succAbove)) = 0 := by
  simp_rw [Finset.smul_sum, smul_smul]
  refine alt_sum_double_zero (fun p j => f ((v ∘ p.succAbove) ∘ j.succAbove)) ?_
  intro p j hpj
  congr 1
  ext i
  simp only [Function.comp_apply]
  congr 1
  exact succAbove_succAbove_comm p j hpj i

/-- Every `AcyclicSub G` admits a right-`G`-equivariant chain lift up to degree `4`. -/
lemma exists_acyclicLift4 (P : AcyclicSub G) : Nonempty (AcyclicLift4 P) := by
  let g₀ : G := Classical.choose P.nonempty0
  have hg₀ : P.mem (fun _ : Fin 1 => g₀) := Classical.choose_spec P.nonempty0
  let f0 : (Fin 1 → G) → RawChain G 0 := fun v => Finsupp.single (fun _ : Fin 1 => g₀ * v 0) 1
  have sub0 : ∀ v, InSub P (f0 v) := fun v => inSub_single P (P.mul_right _ (v 0) hg₀) 1
  have eq0 : ∀ v h, f0 (fun i => v i * h) = rawAct h (f0 v) := fun v h => by
    simp [f0, rawAct_single, mul_assoc]
  have aug0 : ∀ v, rawAug (f0 v) = 1 := fun v => rawAug_single _ _
  have ⟨f1, sub1, eq1, d1⟩ := exists_equivariant_fill_zero P
    (fun v : Fin 2 → G => ∑ p : Fin 2, (Cx.sign p.val : ℚ) • f0 (v ∘ p.succAbove))
    (fun v => inSub_sum P _ _ fun p _ => inSub_smul P _ (sub0 _))
    (fun v h => by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eq0]; rfl)
    (fun v => by
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, aug0, aug0]
      have h0 : Cx.sign (0 : Fin 2).val = 1 := by decide
      have h1 : Cx.sign (1 : Fin 2).val = -1 := by decide
      rw [h0, h1]; norm_num)
  have ⟨f2, sub2, eq2, d2⟩ := exists_equivariant_fill_succ P
    (fun v : Fin 3 → G => ∑ p : Fin 3, (Cx.sign p.val : ℚ) • f1 (v ∘ p.succAbove))
    (fun v => inSub_sum P _ _ fun p _ => inSub_smul P _ (sub1 _))
    (fun v h => by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eq1]; rfl)
    (fun v => by
      simp only [map_sum, map_smul, d1]
      exact alt_face_cancel f0 v)
  have ⟨f3, sub3, eq3, d3⟩ := exists_equivariant_fill_succ P
    (fun v : Fin 4 → G => ∑ p : Fin 4, (Cx.sign p.val : ℚ) • f2 (v ∘ p.succAbove))
    (fun v => inSub_sum P _ _ fun p _ => inSub_smul P _ (sub2 _))
    (fun v h => by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eq2]; rfl)
    (fun v => by
      simp only [map_sum, map_smul, d2]
      exact alt_face_cancel f1 v)
  have ⟨f4, sub4, eq4, d4⟩ := exists_equivariant_fill_succ P
    (fun v : Fin 5 → G => ∑ p : Fin 5, (Cx.sign p.val : ℚ) • f3 (v ∘ p.succAbove))
    (fun v => inSub_sum P _ _ fun p _ => inSub_smul P _ (sub3 _))
    (fun v h => by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eq3]; rfl)
    (fun v => by
      simp only [map_sum, map_smul, d3]
      exact alt_face_cancel f2 v)
  exact ⟨⟨f0, f1, f2, f3, f4, sub0, sub1, sub2, sub3, sub4, eq0, eq1, eq2, eq3, eq4,
    aug0, d1, d2, d3, d4⟩⟩

/-- Any two `AcyclicLift4 P` are right-`G`-equivariantly chain homotopic up to degree `3`
inside `P`. -/
lemma acyclicLift4_homotopy (P : AcyclicSub G) (L₁ L₂ : AcyclicLift4 P) :
    ∃ (h2 : (Fin 3 → G) → RawChain G 3) (h3 : (Fin 4 → G) → RawChain G 4),
      (∀ v, InSub P (h2 v)) ∧
      (∀ v, InSub P (h3 v)) ∧
      (∀ v g, h2 (fun i => v i * g) = rawAct g (h2 v)) ∧
      (∀ v : Fin 4 → G,
        L₁.f3 v - L₂.f3 v =
          rawD (h3 v) + ∑ p : Fin 4, (Cx.sign p.val : ℚ) • h2 (v ∘ p.succAbove)) := by
  have ⟨h0, sh0, eh0, dh0⟩ := exists_equivariant_fill_zero P
    (fun v : Fin 1 → G => L₁.f0 v - L₂.f0 v)
    (fun v => inSub_sub P (L₁.sub0 v) (L₂.sub0 v))
    (fun v g => by rw [map_sub, L₁.eq0, L₂.eq0])
    (fun v => by rw [map_sub, L₁.aug0, L₂.aug0, sub_self])
  have ⟨h1, sh1, eh1, dh1⟩ := exists_equivariant_fill_succ P
    (fun v : Fin 2 → G => L₁.f1 v - L₂.f1 v -
      ∑ p : Fin 2, (Cx.sign p.val : ℚ) • h0 (v ∘ p.succAbove))
    (fun v => inSub_sub P (inSub_sub P (L₁.sub1 v) (L₂.sub1 v))
      (inSub_sum P _ _ fun p _ => inSub_smul P _ (sh0 _)))
    (fun v g => by
      simp only [map_sub, map_sum, map_smul, L₁.eq1, L₂.eq1]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eh0]; rfl)
    (fun v => by
      simp only [map_sub, map_sum, map_smul, L₁.d1, L₂.d1, dh0, smul_sub, Finset.sum_sub_distrib]
      abel)
  have ⟨h2, sh2, eh2, dh2⟩ := exists_equivariant_fill_succ P
    (fun v : Fin 3 → G => L₁.f2 v - L₂.f2 v -
      ∑ p : Fin 3, (Cx.sign p.val : ℚ) • h1 (v ∘ p.succAbove))
    (fun v => inSub_sub P (inSub_sub P (L₁.sub2 v) (L₂.sub2 v))
      (inSub_sum P _ _ fun p _ => inSub_smul P _ (sh1 _)))
    (fun v g => by
      simp only [map_sub, map_sum, map_smul, L₁.eq2, L₂.eq2]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eh1]; rfl)
    (fun v => by
      simp only [map_sub, map_sum, map_smul, L₁.d2, L₂.d2, dh1, smul_sub, Finset.sum_sub_distrib]
      have hc := alt_face_cancel h0 v
      rw [hc]
      abel)
  have ⟨h3, sh3, _, dh3⟩ := exists_equivariant_fill_succ P
    (fun v : Fin 4 → G => L₁.f3 v - L₂.f3 v -
      ∑ p : Fin 4, (Cx.sign p.val : ℚ) • h2 (v ∘ p.succAbove))
    (fun v => inSub_sub P (inSub_sub P (L₁.sub3 v) (L₂.sub3 v))
      (inSub_sum P _ _ fun p _ => inSub_smul P _ (sh2 _)))
    (fun v g => by
      simp only [map_sub, map_sum, map_smul, L₁.eq3, L₂.eq3]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eh2]; rfl)
    (fun v => by
      simp only [map_sub, map_sum, map_smul, L₁.d3, L₂.d3, dh2, smul_sub, Finset.sum_sub_distrib]
      have hc := alt_face_cancel h1 v
      rw [hc]
      abel)
  refine ⟨h2, h3, sh2, sh3, eh2, fun v => ?_⟩
  rw [dh3, sub_add_cancel]

/-- Evaluate a function `c : (Fin 3 → G) → V` on rational 2-chains `(Chains G).E (-2)`. -/
def evalChain2 {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : (Fin 3 → G) → V) : (Chains G).E (-2) →+ V :=
  Tuple.desc fun {n} h v =>
    (LinearMap.toSpanSingleton ℚ V (c (v ∘ Fin.cast (by omega)))).toAddMonoidHom

lemma evalChain2_barTuple2 {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : (Fin 3 → G) → V)
    (hinv : ∀ (g : Fin 3 → G) (h : G), c (fun i => g i * h) = c g)
    (g : Fin 3 → G) (q : ℚ) :
    evalChain2 c (barTuple2 g q) = q • c g := by
  rw [evalChain2, barTuple2, Tuple.desc_single]
  · rfl
  · intro h
    change q • c (fun i => g i * h) = q • c g
    rw [hinv g h]

/-- Data of a right-`G`-invariant 3-cochain into `PreBloch K` defined on an `AcyclicSub P`
whose wedge is a coboundary on `P` and whose coboundary lands in `fiveTermPre K`. -/
structure BlochCocycleOn (K : Type) [Field K] (P : AcyclicSub G) where
  J : (Fin 4 → G) → PreBloch K
  M : (Fin 3 → G) →
    TensorProduct ℚ (TensorProduct ℤ ℚ (Additive Kˣ)) (TensorProduct ℤ ℚ (Additive Kˣ))
  J_inv : ∀ v h, P.mem v → J (fun i => v i * h) = J v
  M_inv : ∀ v h, P.mem v → M (fun i => v i * h) = M v
  J_bdry : ∀ v : Fin 5 → G, P.mem v →
    (∑ p : Fin 5, (Cx.sign p.val : ℚ) • J (v ∘ p.succAbove)) ∈ fiveTermPre K
  J_wedge : ∀ v : Fin 4 → G, P.mem v →
    wedgeMap K (J v) = ∑ p : Fin 4, (Cx.sign p.val : ℚ) • M (v ∘ p.succAbove)

section EvalBlochCocycle

variable {K : Type} [Field K] {P : AcyclicSub G} (B : BlochCocycleOn K P)

def evalRaw3 : RawChain G 3 →ₗ[ℚ] PreBloch K :=
  Finsupp.linearCombination ℚ B.J

def evalRaw2 :
    RawChain G 2 →ₗ[ℚ]
      TensorProduct ℚ (TensorProduct ℤ ℚ (Additive Kˣ)) (TensorProduct ℤ ℚ (Additive Kˣ)) :=
  Finsupp.linearCombination ℚ B.M

private lemma evalRaw3_act {c : RawChain G 3} (hc : InSub P c) (h : G) :
    evalRaw3 B (rawAct h c) = evalRaw3 B c := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [rawAct_single, evalRaw3, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    B.J_inv v h (hc v hv)]

private lemma evalRaw2_act {c : RawChain G 2} (hc : InSub P c) (h : G) :
    evalRaw2 B (rawAct h c) = evalRaw2 B c := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [rawAct_single, evalRaw2, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    B.M_inv v h (hc v hv)]

lemma evalRaw3_rawD_mem_fiveTerm {c : RawChain G 4} (hc : InSub P c) :
    evalRaw3 B (rawD c) ∈ fiveTermPre K := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [rawD_single, map_sum]
  have hterm :
      (∑ p : Fin 5, evalRaw3 B ((Cx.sign p.val : ℚ) • Finsupp.single (v ∘ p.succAbove) (c v))) =
        c v • ∑ p : Fin 5, (Cx.sign p.val : ℚ) • B.J (v ∘ p.succAbove) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, evalRaw3, Finsupp.linearCombination_single, smul_comm]
  rw [hterm]
  exact Submodule.smul_mem _ _ (B.J_bdry v (hc v hv))

lemma wedgeMap_evalRaw3 {c : RawChain G 3} (hc : InSub P c) :
    wedgeMap K (evalRaw3 B c) = evalRaw2 B (rawD c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [evalRaw3, Finsupp.linearCombination_single, map_smul, B.J_wedge v (hc v hv),
    rawD_single, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, evalRaw2, Finsupp.linearCombination_single, smul_comm]

/-- Descend a `BlochCocycleOn K P` using a chosen `AcyclicLift4 P` to a `ℚ`-linear map
`GH G (-3) →ₗ[ℚ] BlochGroup K`. -/
def evalBlochWithLift (L : AcyclicLift4 P) : GH G (-3) →ₗ[ℚ] BlochGroup K := by
  classical
  let cJ : (Fin 4 → G) → PreBloch K := fun v => evalRaw3 B (L.f3 v)
  let cM : (Fin 3 → G) →
      TensorProduct ℚ (TensorProduct ℤ ℚ (Additive Kˣ)) (TensorProduct ℤ ℚ (Additive Kˣ)) :=
    fun v => evalRaw2 B (L.f2 v)
  have hJinv : ∀ (v : Fin 4 → G) (h : G), cJ (fun i => v i * h) = cJ v := fun v h => by
    change evalRaw3 B (L.f3 (fun i => v i * h)) = evalRaw3 B (L.f3 v)
    rw [L.eq3, evalRaw3_act B (L.sub3 v) h]
  have hMinv : ∀ (v : Fin 3 → G) (h : G), cM (fun i => v i * h) = cM v := fun v h => by
    change evalRaw2 B (L.f2 (fun i => v i * h)) = evalRaw2 B (L.f2 v)
    rw [L.eq2, evalRaw2_act B (L.sub2 v) h]
  have hwedge : ∀ z : (Chains G).E (-3),
      wedgeMap K (evalChain3 cJ z) =
        evalChain2 cM ((Chains G).d (i := -3) (j := -2) (by decide) z) := by
    intro z
    induction z using Tuple.induction with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single n hn v q =>
      obtain rfl : n = 3 := by omega
      change wedgeMap K (evalChain3 cJ (barTuple3 v q)) =
        evalChain2 cM ((Chains G).d (i := -3) (j := -2) (by decide) (barTuple3 v q))
      rw [evalChain3_barTuple3 cJ hJinv, d_barTuple3, map_sub, map_add, map_sub]
      simp only [evalChain2_barTuple2 cM hMinv, map_smul]
      have hw : wedgeMap K (cJ v) =
          cM (v ∘ (0 : Fin 4).succAbove) - cM (v ∘ (1 : Fin 4).succAbove) +
          cM (v ∘ (2 : Fin 4).succAbove) - cM (v ∘ (3 : Fin 4).succAbove) := by
        change wedgeMap K (evalRaw3 B (L.f3 v)) = _
        rw [wedgeMap_evalRaw3 B (L.sub3 v), L.d3, map_sum, Fin.sum_univ_four]
        have h0 : Cx.sign (0 : Fin 4).val = 1 := by decide
        have h1 : Cx.sign (1 : Fin 4).val = -1 := by decide
        have h2 : Cx.sign (2 : Fin 4).val = 1 := by decide
        have h3 : Cx.sign (3 : Fin 4).val = -1 := by decide
        simp only [h0, h1, h2, h3, Int.cast_one, Int.cast_neg, one_smul, neg_smul, map_neg]
        change cM (v ∘ (0 : Fin 4).succAbove) + -cM (v ∘ (1 : Fin 4).succAbove) +
          cM (v ∘ (2 : Fin 4).succAbove) + -cM (v ∘ (3 : Fin 4).succAbove) = _
        abel
      rw [hw, smul_sub, smul_add, smul_sub]
  have hbdry : ∀ w : (Chains G).E (-4),
      evalChain3 cJ ((Chains G).d (i := -4) (j := -3) (by decide) w) ∈ fiveTermPre K := by
    intro w
    induction w using Tuple.induction with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
    | single n hn v q =>
      obtain rfl : n = 4 := by omega
      change evalChain3 cJ ((Chains G).d (i := -4) (j := -3) (by decide) (barTuple4 v q)) ∈ _
      rw [d_barTuple4, map_add, map_sub, map_add, map_sub]
      simp only [evalChain3_barTuple3 cJ hJinv]
      have h5 : cJ (v ∘ (0 : Fin 5).succAbove) - cJ (v ∘ (1 : Fin 5).succAbove) +
          cJ (v ∘ (2 : Fin 5).succAbove) - cJ (v ∘ (3 : Fin 5).succAbove) +
          cJ (v ∘ (4 : Fin 5).succAbove) ∈ fiveTermPre K := by
        have hraw : evalRaw3 B (rawD (L.f4 v)) ∈ fiveTermPre K :=
          evalRaw3_rawD_mem_fiveTerm B (L.sub4 v)
        rw [L.d4, map_sum, Fin.sum_univ_five] at hraw
        have h0 : Cx.sign (0 : Fin 5).val = 1 := by decide
        have h1 : Cx.sign (1 : Fin 5).val = -1 := by decide
        have h2 : Cx.sign (2 : Fin 5).val = 1 := by decide
        have h3 : Cx.sign (3 : Fin 5).val = -1 := by decide
        have h4 : Cx.sign (4 : Fin 5).val = 1 := by decide
        simp only [h0, h1, h2, h3, h4, Int.cast_one, Int.cast_neg,
          one_smul, neg_smul, map_neg] at hraw
        convert hraw using 1
        change _ = cJ (v ∘ (0 : Fin 5).succAbove) + -cJ (v ∘ (1 : Fin 5).succAbove) +
          cJ (v ∘ (2 : Fin 5).succAbove) + -cJ (v ∘ (3 : Fin 5).succAbove) +
          cJ (v ∘ (4 : Fin 5).succAbove)
        abel
      rw [← smul_sub, ← smul_add, ← smul_sub, ← smul_add]
      exact Submodule.smul_mem _ _ h5
  refine (Cx.desc (Chains G) (fun z =>
    if hz : (Chains G).d (i := -3) (j := -2) (by decide) z = 0 then
      Submodule.Quotient.mk ⟨evalChain3 cJ z,
        LinearMap.mem_ker.mpr (by rw [hwedge z, hz, map_zero])⟩
    else 0) ?_ ?_).toRatLinearMap
  · intro x y hx hy
    have hx' : (Chains G).d (i := -3) (j := -2) (by decide) x = 0 :=
      (Cx.cycle_iff (X := Chains G) (i := -3) (j := -2) (by decide) x).mp hx
    have hy' : (Chains G).d (i := -3) (j := -2) (by decide) y = 0 :=
      (Cx.cycle_iff (X := Chains G) (i := -3) (j := -2) (by decide) y).mp hy
    have hxy' : (Chains G).d (i := -3) (j := -2) (by decide) (x + y) = 0 := by
      rw [map_add, hx', hy', add_zero]
    rw [dite_eq_left hxy', dite_eq_left hx', dite_eq_left hy', ← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    exact map_add (evalChain3 cJ) x y
  · intro x hx
    rw [Cx.bdry_iff (i := -4) (by decide)] at hx
    obtain ⟨w, rfl⟩ := hx
    have hx' : (Chains G).d (i := -3) (j := -2) (by decide)
        ((Chains G).d (i := -4) (j := -3) (by decide) w) = 0 :=
      (Chains G).d_d (by decide) (by decide) w
    rw [dite_eq_left hx', Submodule.Quotient.mk_eq_zero]
    exact hbdry w

lemma evalBlochWithLift_mkCycle3 (L : AcyclicLift4 P)
    (z : (Chains G).E (-3)) (hz : (Chains G).d (i := -3) (j := -2) (by decide) z = 0) :
    blochGroupToPreBlochQ K (evalBlochWithLift B L (mkCycle3 z hz)) =
      Submodule.Quotient.mk (evalChain3 (fun v => evalRaw3 B (L.f3 v)) z) := by
  classical
  have hcyc : (Chains G).Cycle z := mkCycle3_cycle z hz
  unfold evalBlochWithLift mkCycle3
  rw [AddMonoidHom.coe_toRatLinearMap, Cx.desc_cl _ _ _ hcyc, dite_eq_left hz]
  rfl

/-- `evalBlochWithLift B L` is independent of the choice of `AcyclicLift4 P`. -/
lemma evalBlochWithLift_indep (L₁ L₂ : AcyclicLift4 P) :
    evalBlochWithLift B L₁ = evalBlochWithLift B L₂ := by
  ext x
  obtain ⟨z, hz, rfl⟩ := Cx.cl_surj x
  have hz' : (Chains G).d (i := -3) (j := -2) (by decide) z = 0 :=
    (Cx.cycle_iff (X := Chains G) (i := -3) (j := -2) (by decide) z).mp hz
  apply blochGroupToPreBlochQ_injective K
  change blochGroupToPreBlochQ K (evalBlochWithLift B L₁ (mkCycle3 z hz')) =
    blochGroupToPreBlochQ K (evalBlochWithLift B L₂ (mkCycle3 z hz'))
  rw [evalBlochWithLift_mkCycle3, evalBlochWithLift_mkCycle3]
  obtain ⟨h2, h3, sh2, sh3, eh2, hhom⟩ := acyclicLift4_homotopy P L₁ L₂
  let c1 : (Fin 4 → G) → PreBloch K := fun v => evalRaw3 B (L₁.f3 v)
  let c2 : (Fin 4 → G) → PreBloch K := fun v => evalRaw3 B (L₂.f3 v)
  let cH2 : (Fin 3 → G) → PreBloch K := fun v => evalRaw3 B (h2 v)
  have hc1_inv : ∀ v g, c1 (fun i => v i * g) = c1 v := fun v g => by
    change evalRaw3 B (L₁.f3 (fun i => v i * g)) = evalRaw3 B (L₁.f3 v)
    rw [L₁.eq3, evalRaw3_act B (L₁.sub3 v) g]
  have hc2_inv : ∀ v g, c2 (fun i => v i * g) = c2 v := fun v g => by
    change evalRaw3 B (L₂.f3 (fun i => v i * g)) = evalRaw3 B (L₂.f3 v)
    rw [L₂.eq3, evalRaw3_act B (L₂.sub3 v) g]
  have hcH2_inv : ∀ v g, cH2 (fun i => v i * g) = cH2 v := fun v g => by
    change evalRaw3 B (h2 (fun i => v i * g)) = evalRaw3 B (h2 v)
    rw [eh2, evalRaw3_act B (sh2 v) g]
  have hdiff : ∀ w : (Chains G).E (-3),
      evalChain3 c1 w - evalChain3 c2 w -
        evalChain2 cH2 ((Chains G).d (i := -3) (j := -2) (by decide) w) ∈ fiveTermPre K := by
    intro w
    induction w using Tuple.induction with
    | zero => simp
    | add a b ha hb =>
      have e : (evalChain3 c1 (a + b) - evalChain3 c2 (a + b) -
          evalChain2 cH2 ((Chains G).d (i := -3) (j := -2) (by decide) (a + b))) =
        (evalChain3 c1 a - evalChain3 c2 a -
          evalChain2 cH2 ((Chains G).d (i := -3) (j := -2) (by decide) a)) +
        (evalChain3 c1 b - evalChain3 c2 b -
          evalChain2 cH2 ((Chains G).d (i := -3) (j := -2) (by decide) b)) := by
        simp only [map_add]; abel
      rw [e]
      exact Submodule.add_mem _ ha hb
    | single n hn v q =>
      obtain rfl : n = 3 := by omega
      change evalChain3 c1 (barTuple3 v q) - evalChain3 c2 (barTuple3 v q) -
        evalChain2 cH2 ((Chains G).d (i := -3) (j := -2) (by decide) (barTuple3 v q)) ∈ _
      rw [evalChain3_barTuple3 c1 hc1_inv, evalChain3_barTuple3 c2 hc2_inv,
        d_barTuple3, map_sub, map_add, map_sub]
      simp only [evalChain2_barTuple2 cH2 hcH2_inv]
      have hv : c1 v - c2 v -
          (cH2 (v ∘ (0 : Fin 4).succAbove) - cH2 (v ∘ (1 : Fin 4).succAbove) +
           cH2 (v ∘ (2 : Fin 4).succAbove) - cH2 (v ∘ (3 : Fin 4).succAbove)) =
          evalRaw3 B (rawD (h3 v)) := by
        have h := congrArg (evalRaw3 B) (hhom v)
        simp only [map_sub, map_add, Fin.sum_univ_four] at h
        have h0 : Cx.sign (0 : Fin 4).val = 1 := by decide
        have h1 : Cx.sign (1 : Fin 4).val = -1 := by decide
        have h2' : Cx.sign (2 : Fin 4).val = 1 := by decide
        have h3' : Cx.sign (3 : Fin 4).val = -1 := by decide
        simp only [h0, h1, h2', h3', Int.cast_one, Int.cast_neg, one_smul, neg_smul, map_neg] at h
        change c1 v - c2 v = evalRaw3 B (rawD (h3 v)) +
          (cH2 (v ∘ (0 : Fin 4).succAbove) + -cH2 (v ∘ (1 : Fin 4).succAbove) +
           cH2 (v ∘ (2 : Fin 4).succAbove) + -cH2 (v ∘ (3 : Fin 4).succAbove)) at h
        rw [h]; abel
      rw [← smul_sub, ← smul_sub, ← smul_add, ← smul_sub, ← smul_sub, hv]
      exact Submodule.smul_mem _ _ (evalRaw3_rawD_mem_fiveTerm B (sh3 v))
  have hmem := hdiff z
  rw [hz', map_zero, sub_zero] at hmem
  exact (Submodule.Quotient.eq _).mpr hmem

/-- Canonical `ℚ`-linear map `GH G (-3) →ₗ[ℚ] BlochGroup K` induced by a `BlochCocycleOn K P`. -/
def evalBlochOn (B : BlochCocycleOn K P) : GH G (-3) →ₗ[ℚ] BlochGroup K :=
  evalBlochWithLift B (Classical.choice (exists_acyclicLift4 P))

lemma evalBlochOn_eq_withLift (L : AcyclicLift4 P) :
    evalBlochOn B = evalBlochWithLift B L :=
  evalBlochWithLift_indep B _ L

/-- Generalized equivariant fill along a group homomorphism `φ : H →* G`. -/
private lemma exists_hom_fill_zero {H : Type} [Group H] (φ : H →* G) (P : AcyclicSub G) {m : ℕ}
    (d : (Fin (m + 1) → H) → RawChain G 0)
    (hsub : ∀ v, InSub P (d v))
    (heq : ∀ v h, d (fun i => v i * h) = rawAct (φ h) (d v))
    (haug : ∀ v, rawAug (d v) = 0) :
    ∃ f : (Fin (m + 1) → H) → RawChain G 1,
      (∀ v, InSub P (f v)) ∧
      (∀ v h, f (fun i => v i * h) = rawAct (φ h) (f v)) ∧
      (∀ v, rawD (f v) = d v) := by
  let base (w : Fin (m + 1) → H) : G := Classical.choose (exists_cone_inSub P (hsub w))
  have hbase (w : Fin (m + 1) → H) : InSub P (rawCone (base w) (d w)) :=
    Classical.choose_spec (exists_cone_inSub P (hsub w))
  let norm (v : Fin (m + 1) → H) : Fin (m + 1) → H := fun i => v i * (v 0)⁻¹
  refine ⟨fun v => rawAct (φ (v 0)) (rawCone (base (norm v)) (d (norm v))), ?_, ?_, ?_⟩
  · intro v
    exact inSub_act P (φ (v 0)) (hbase (norm v))
  · intro v h
    have hnorm : norm (fun i => v i * h) = norm v := by
      ext i
      simp only [norm, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    dsimp only
    rw [hnorm, map_mul, rawAct_mul]
  · intro v
    rw [rawD_act, rawD_rawCone_zero, haug, zero_smul, sub_zero, ← heq]
    congr 1
    ext i
    simp [norm]

private lemma exists_hom_fill_succ {H : Type} [Group H] (φ : H →* G) (P : AcyclicSub G) {m k : ℕ}
    (d : (Fin (m + 1) → H) → RawChain G (k + 1))
    (hsub : ∀ v, InSub P (d v))
    (heq : ∀ v h, d (fun i => v i * h) = rawAct (φ h) (d v))
    (hcyc : ∀ v, rawD (d v) = 0) :
    ∃ f : (Fin (m + 1) → H) → RawChain G (k + 2),
      (∀ v, InSub P (f v)) ∧
      (∀ v h, f (fun i => v i * h) = rawAct (φ h) (f v)) ∧
      (∀ v, rawD (f v) = d v) := by
  let base (w : Fin (m + 1) → H) : G := Classical.choose (exists_cone_inSub P (hsub w))
  have hbase (w : Fin (m + 1) → H) : InSub P (rawCone (base w) (d w)) :=
    Classical.choose_spec (exists_cone_inSub P (hsub w))
  let norm (v : Fin (m + 1) → H) : Fin (m + 1) → H := fun i => v i * (v 0)⁻¹
  refine ⟨fun v => rawAct (φ (v 0)) (rawCone (base (norm v)) (d (norm v))), ?_, ?_, ?_⟩
  · intro v
    exact inSub_act P (φ (v 0)) (hbase (norm v))
  · intro v h
    have hnorm : norm (fun i => v i * h) = norm v := by
      ext i
      simp only [norm, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    dsimp only
    rw [hnorm, map_mul, rawAct_mul]
  · intro v
    rw [rawD_act, rawD_rawCone_succ, hcyc, map_zero, sub_zero, ← heq]
    congr 1
    ext i
    simp [norm]

/-- Push a `RawChain H k` forward along `φ : H →* G`. -/
def rawPush {H : Type} {k : ℕ} (φ : H → G) : RawChain H k →ₗ[ℚ] RawChain G k :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Fin (k + 1) → H => φ ∘ v)

omit [Group G] in
@[simp] lemma rawPush_single {H : Type} {k : ℕ} (φ : H → G) (v : Fin (k + 1) → H) (q : ℚ) :
    rawPush φ (Finsupp.single v q) = Finsupp.single (φ ∘ v) q :=
  Finsupp.mapDomain_single

lemma rawPush_act {H : Type} [Group H] {k : ℕ} (φ : H →* G) (h : H) (c : RawChain H k) :
    rawPush φ (rawAct h c) = rawAct (φ h) (rawPush φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single v q =>
    simp only [rawAct_single, rawPush_single]
    congr 1
    ext i
    exact map_mul φ (v i) h

omit [Group G] in
lemma rawPush_rawD {H : Type} {k : ℕ} (φ : H → G) (c : RawChain H (k + 1)) :
    rawD (rawPush φ c) = rawPush φ (rawD c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single v q =>
    simp only [rawPush_single, rawD_single, map_sum, map_smul]
    rfl

omit [Group G] in
lemma rawAug_rawPush {H : Type} (φ : H → G) (c : RawChain H 0) :
    rawAug (rawPush φ c) = rawAug c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single v q => simp

/-- Pull back a `BlochCocycleOn K PG` along a group homomorphism `φ : H →* G` that sends `PH` into `PG`. -/
def BlochCocycleOn.pullback {H : Type} [Group H] {PH : AcyclicSub H} {PG : AcyclicSub G}
    (φ : H →* G) (hφ : ∀ {k} (v : Fin (k + 1) → H), PH.mem v → PG.mem (φ ∘ v))
    (BG : BlochCocycleOn K PG) : BlochCocycleOn K PH where
  J v := BG.J (φ ∘ v)
  M v := BG.M (φ ∘ v)
  J_inv v h hv := by
    have e : (φ ∘ fun i => v i * h) = (fun i => (φ ∘ v) i * φ h) := by
      ext i; exact map_mul φ (v i) h
    rw [e, BG.J_inv (φ ∘ v) (φ h) (hφ v hv)]
  M_inv v h hv := by
    have e : (φ ∘ fun i => v i * h) = (fun i => (φ ∘ v) i * φ h) := by
      ext i; exact map_mul φ (v i) h
    rw [e, BG.M_inv (φ ∘ v) (φ h) (hφ v hv)]
  J_bdry v hv := BG.J_bdry (φ ∘ v) (hφ v hv)
  J_wedge v hv := BG.J_wedge (φ ∘ v) (hφ v hv)

/-- Functoriality of `evalBlochOn` along group homomorphisms `φ : H →* G`. -/
lemma evalBlochOn_push {H : Type} [Group H] {PH : AcyclicSub H} {PG : AcyclicSub G}
    (φ : H →* G) (hφ : ∀ {k} (v : Fin (k + 1) → H), PH.mem v → PG.mem (φ ∘ v))
    (BG : BlochCocycleOn K PG) (x : GH H (-3)) :
    evalBlochOn (BG.pullback φ hφ) x = evalBlochOn BG (GH.push φ x) := by
  classical
  let LH := Classical.choice (exists_acyclicLift4 PH)
  let LG := Classical.choice (exists_acyclicLift4 PG)
  rw [evalBlochOn_eq_withLift (BG.pullback φ hφ) LH, evalBlochOn_eq_withLift BG LG]
  obtain ⟨z, hz, rfl⟩ := Cx.cl_surj x
  have hz' : (Chains H).d (i := -3) (j := -2) (by decide) z = 0 :=
    (Cx.cycle_iff (X := Chains H) (i := -3) (j := -2) (by decide) z).mp hz
  have hpush_d : (Chains G).d (i := -3) (j := -2) (by decide) ((chainsMap φ).f (-3) z) = 0 := by
    rw [(chainsMap φ).comm (by decide), hz', map_zero]
  apply blochGroupToPreBlochQ_injective K
  have hcl : GH.push φ ((Chains H).cl z) = mkCycle3 ((chainsMap φ).f (-3) z) hpush_d :=
    mkCycle3_push φ z hz'
  rw [hcl, evalBlochWithLift_mkCycle3 BG LG]
  change blochGroupToPreBlochQ K (evalBlochWithLift (BG.pullback φ hφ) LH (mkCycle3 z hz')) = _
  rw [evalBlochWithLift_mkCycle3 (BG.pullback φ hφ) LH]
  -- Compare the two H-equivariant lifts `v ↦ rawPush φ (LH.f_k v)` and `v ↦ LG.f_k (φ ∘ v)` into PG.
  have hsubP : ∀ {k} (c : RawChain H k), InSub PH c → InSub PG (rawPush φ c) := by
    intro k c hc v hv
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hv) with ⟨w, hw, rfl⟩
    exact hφ w (hc w hw)
  have ⟨h0, sh0, eh0, dh0⟩ := exists_hom_fill_zero φ PG
    (fun v : Fin 1 → H => rawPush φ (LH.f0 v) - LG.f0 (φ ∘ v))
    (fun v => inSub_sub PG (hsubP _ (LH.sub0 v)) (LG.sub0 _))
    (fun v h => by
      have e : (φ ∘ fun i => v i * h) = fun i => (φ ∘ v) i * φ h := by
        ext i; exact map_mul φ (v i) h
      rw [LH.eq0, rawPush_act, e, LG.eq0, map_sub])
    (fun v => by rw [map_sub, rawAug_rawPush, LH.aug0, LG.aug0, sub_self])
  have ⟨h1, sh1, eh1, dh1⟩ := exists_hom_fill_succ φ PG
    (fun v : Fin 2 → H => rawPush φ (LH.f1 v) - LG.f1 (φ ∘ v) -
      ∑ p : Fin 2, (Cx.sign p.val : ℚ) • h0 (v ∘ p.succAbove))
    (fun v => inSub_sub PG (inSub_sub PG (hsubP _ (LH.sub1 v)) (LG.sub1 _))
      (inSub_sum PG _ _ fun p _ => inSub_smul PG _ (sh0 _)))
    (fun v h => by
      have e : (φ ∘ fun i => v i * h) = fun i => (φ ∘ v) i * φ h := by
        ext i; exact map_mul φ (v i) h
      simp only [map_sub, map_sum, map_smul, LH.eq1, rawPush_act, e, LG.eq1]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eh0]; rfl)
    (fun v => by
      simp only [map_sub, map_sum, map_smul, rawPush_rawD, LH.d1, LG.d1, dh0,
        smul_sub, Finset.sum_sub_distrib, Function.comp_assoc]
      abel)
  have ⟨h2, sh2, eh2, dh2⟩ := exists_hom_fill_succ φ PG
    (fun v : Fin 3 → H => rawPush φ (LH.f2 v) - LG.f2 (φ ∘ v) -
      ∑ p : Fin 3, (Cx.sign p.val : ℚ) • h1 (v ∘ p.succAbove))
    (fun v => inSub_sub PG (inSub_sub PG (hsubP _ (LH.sub2 v)) (LG.sub2 _))
      (inSub_sum PG _ _ fun p _ => inSub_smul PG _ (sh1 _)))
    (fun v h => by
      have e : (φ ∘ fun i => v i * h) = fun i => (φ ∘ v) i * φ h := by
        ext i; exact map_mul φ (v i) h
      simp only [map_sub, map_sum, map_smul, LH.eq2, rawPush_act, e, LG.eq2]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eh1]; rfl)
    (fun v => by
      simp only [map_sub, map_sum, map_smul, rawPush_rawD, LH.d2, LG.d2, dh1,
        smul_sub, Finset.sum_sub_distrib, Function.comp_assoc]
      have hc := alt_face_cancel h0 v
      simp only [Function.comp_assoc] at hc
      rw [hc]; abel)
  have ⟨h3, sh3, _, dh3⟩ := exists_hom_fill_succ φ PG
    (fun v : Fin 4 → H => rawPush φ (LH.f3 v) - LG.f3 (φ ∘ v) -
      ∑ p : Fin 4, (Cx.sign p.val : ℚ) • h2 (v ∘ p.succAbove))
    (fun v => inSub_sub PG (inSub_sub PG (hsubP _ (LH.sub3 v)) (LG.sub3 _))
      (inSub_sum PG _ _ fun p _ => inSub_smul PG _ (sh2 _)))
    (fun v h => by
      have e : (φ ∘ fun i => v i * h) = fun i => (φ ∘ v) i * φ h := by
        ext i; exact map_mul φ (v i) h
      simp only [map_sub, map_sum, map_smul, LH.eq3, rawPush_act, e, LG.eq3]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← eh2]; rfl)
    (fun v => by
      simp only [map_sub, map_sum, map_smul, rawPush_rawD, LH.d3, LG.d3, dh2,
        smul_sub, Finset.sum_sub_distrib, Function.comp_assoc]
      have hc := alt_face_cancel h1 v
      simp only [Function.comp_assoc] at hc
      rw [hc]; abel)
  let c1 : (Fin 4 → H) → PreBloch K := fun v => evalRaw3 (BG.pullback φ hφ) (LH.f3 v)
  let c2 : (Fin 4 → G) → PreBloch K := fun v => evalRaw3 BG (LG.f3 v)
  let cH2 : (Fin 3 → H) → PreBloch K := fun v => evalRaw3 BG (h2 v)
  have hc1_eq : ∀ v : Fin 4 → H, c1 v = evalRaw3 BG (rawPush φ (LH.f3 v)) := fun v => by
    change Finsupp.linearCombination ℚ (fun w => BG.J (φ ∘ w)) (LH.f3 v) =
      Finsupp.linearCombination ℚ BG.J (rawPush φ (LH.f3 v))
    induction LH.f3 v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single w q => simp [rawPush_single]
  have hc1_inv : ∀ v h, c1 (fun i => v i * h) = c1 v := fun v h => by
    change evalRaw3 (BG.pullback φ hφ) (LH.f3 (fun i => v i * h)) = _
    rw [LH.eq3, evalRaw3_act (BG.pullback φ hφ) (LH.sub3 v) h]
  have hc2_inv : ∀ v g, c2 (fun i => v i * g) = c2 v := fun v g => by
    change evalRaw3 BG (LG.f3 (fun i => v i * g)) = _
    rw [LG.eq3, evalRaw3_act BG (LG.sub3 v) g]
  have hcH2_inv : ∀ v h, cH2 (fun i => v i * h) = cH2 v := fun v h => by
    change evalRaw3 BG (h2 (fun i => v i * h)) = _
    rw [eh2, evalRaw3_act BG (sh2 v) (φ h)]
  have hdiff : ∀ w : (Chains H).E (-3),
      evalChain3 c1 w - evalChain3 c2 ((chainsMap φ).f (-3) w) -
        evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) w) ∈ fiveTermPre K := by
    intro w
    induction w using Tuple.induction with
    | zero => simp
    | add a b ha hb =>
      have e : (evalChain3 c1 (a + b) - evalChain3 c2 ((chainsMap φ).f (-3) (a + b)) -
          evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) (a + b))) =
        (evalChain3 c1 a - evalChain3 c2 ((chainsMap φ).f (-3) a) -
          evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) a)) +
        (evalChain3 c1 b - evalChain3 c2 ((chainsMap φ).f (-3) b) -
          evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) b)) := by
        simp only [map_add]; abel
      rw [e]; exact Submodule.add_mem _ ha hb
    | single n hn v q =>
      obtain rfl : n = 3 := by omega
      change evalChain3 c1 (barTuple3 v q) - evalChain3 c2 ((chainsMap φ).f (-3) (barTuple3 v q)) -
        evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) (barTuple3 v q)) ∈ _
      rw [barTuple3_map, evalChain3_barTuple3 c1 hc1_inv, evalChain3_barTuple3 c2 hc2_inv,
        d_barTuple3, map_sub, map_add, map_sub]
      simp only [evalChain2_barTuple2 cH2 hcH2_inv]
      have hv : c1 v - c2 (φ ∘ v) -
          (cH2 (v ∘ (0 : Fin 4).succAbove) - cH2 (v ∘ (1 : Fin 4).succAbove) +
           cH2 (v ∘ (2 : Fin 4).succAbove) - cH2 (v ∘ (3 : Fin 4).succAbove)) =
          evalRaw3 BG (rawD (h3 v)) := by
        have h := congrArg (evalRaw3 BG) (dh3 v)
        simp only [map_sub, Fin.sum_univ_four] at h
        have h0 : Cx.sign (0 : Fin 4).val = 1 := by decide
        have h1 : Cx.sign (1 : Fin 4).val = -1 := by decide
        have h2' : Cx.sign (2 : Fin 4).val = 1 := by decide
        have h3' : Cx.sign (3 : Fin 4).val = -1 := by decide
        simp only [h0, h1, h2', h3', Int.cast_one, Int.cast_neg, one_smul, neg_smul,
          map_add, map_neg] at h
        rw [hc1_eq v]
        change evalRaw3 BG (rawPush φ (LH.f3 v)) - c2 (φ ∘ v) -
          (cH2 (v ∘ (0 : Fin 4).succAbove) - cH2 (v ∘ (1 : Fin 4).succAbove) +
           cH2 (v ∘ (2 : Fin 4).succAbove) - cH2 (v ∘ (3 : Fin 4).succAbove)) = _
        rw [h]; abel
      rw [← smul_sub, ← smul_sub, ← smul_add, ← smul_sub, ← smul_sub, hv]
      exact Submodule.smul_mem _ _ (evalRaw3_rawD_mem_fiveTerm BG (sh3 v))
  have hmem := hdiff z
  rw [hz', map_zero, sub_zero] at hmem
  exact (Submodule.Quotient.eq _).mpr hmem

/-- Field-homomorphism naturality of `evalBlochOn`. -/
lemma evalBlochOn_send {F E : Type} [Field F] [Field E] (f : F →+* E)
    {P : AcyclicSub G} (BF : BlochCocycleOn F P) (BE : BlochCocycleOn E P)
    (hJ : ∀ v : Fin 4 → G, P.mem v → sendPre f (BF.J v) = BE.J v) (x : GH G (-3)) :
    sendBloch f (evalBlochOn BF x) = evalBlochOn BE x := by
  let L := Classical.choice (exists_acyclicLift4 P)
  rw [evalBlochOn_eq_withLift BF L, evalBlochOn_eq_withLift BE L]
  obtain ⟨z, hz, rfl⟩ := Cx.cl_surj x
  have hz' : (Chains G).d (i := -3) (j := -2) (by decide) z = 0 :=
    (Cx.cycle_iff (X := Chains G) (i := -3) (j := -2) (by decide) z).mp hz
  apply blochGroupToPreBlochQ_injective E
  have hcomm : ∀ β : BlochGroup F,
      blochGroupToPreBlochQ E (sendBloch f β) = sendPreQ f (blochGroupToPreBlochQ F β) := by
    intro β
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ β
    rfl
  rw [hcomm]
  change sendPreQ f (blochGroupToPreBlochQ F (evalBlochWithLift BF L (mkCycle3 z hz'))) =
    blochGroupToPreBlochQ E (evalBlochWithLift BE L (mkCycle3 z hz'))
  rw [evalBlochWithLift_mkCycle3 BF L, evalBlochWithLift_mkCycle3 BE L]
  change Submodule.Quotient.mk (sendPre f (evalChain3 (fun v => evalRaw3 BF (L.f3 v)) z)) =
    Submodule.Quotient.mk (evalChain3 (fun v => evalRaw3 BE (L.f3 v)) z)
  congr 1
  have hraw : ∀ (c : RawChain G 3), InSub P c → sendPre f (evalRaw3 BF c) = evalRaw3 BE c := by
    intro c hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [evalRaw3, Finsupp.linearCombination_single, map_smul, hJ v (hc v hv)]
  have hcF_inv : ∀ v g, evalRaw3 BF (L.f3 (fun i => v i * g)) = evalRaw3 BF (L.f3 v) := fun v g => by
    rw [L.eq3, evalRaw3_act BF (L.sub3 v) g]
  have hcE_inv : ∀ v g, evalRaw3 BE (L.f3 (fun i => v i * g)) = evalRaw3 BE (L.f3 v) := fun v g => by
    rw [L.eq3, evalRaw3_act BE (L.sub3 v) g]
  clear hz hz'
  induction z using Tuple.induction with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single n hn v q =>
    obtain rfl : n = 3 := by omega
    change sendPre f (evalChain3 _ (barTuple3 v q)) = evalChain3 _ (barTuple3 v q)
    rw [evalChain3_barTuple3 _ hcF_inv, evalChain3_barTuple3 _ hcE_inv, map_smul, hraw _ (L.sub3 v)]

/-- Two `BlochCocycleOn K P` whose `J` cochains differ on `P` by a right-invariant coboundary
(modulo `fiveTermPre K`) induce the same map `GH G (-3) →ₗ[ℚ] BlochGroup K`. -/
lemma evalBlochOn_eq_of_coboundary {P : AcyclicSub G} (B₁ B₂ : BlochCocycleOn K P)
    (H : (Fin 3 → G) → PreBloch K)
    (hH_inv : ∀ v g, P.mem v → H (fun i => v i * g) = H v)
    (hdiff : ∀ v : Fin 4 → G, P.mem v →
      B₁.J v - B₂.J v - ∑ p : Fin 4, (Cx.sign p.val : ℚ) • H (v ∘ p.succAbove) ∈ fiveTermPre K) :
    evalBlochOn B₁ = evalBlochOn B₂ := by
  let L := Classical.choice (exists_acyclicLift4 P)
  rw [evalBlochOn_eq_withLift B₁ L, evalBlochOn_eq_withLift B₂ L]
  ext x
  obtain ⟨z, hz, rfl⟩ := Cx.cl_surj x
  have hz' : (Chains G).d (i := -3) (j := -2) (by decide) z = 0 :=
    (Cx.cycle_iff (X := Chains G) (i := -3) (j := -2) (by decide) z).mp hz
  apply blochGroupToPreBlochQ_injective K
  change blochGroupToPreBlochQ K (evalBlochWithLift B₁ L (mkCycle3 z hz')) =
    blochGroupToPreBlochQ K (evalBlochWithLift B₂ L (mkCycle3 z hz'))
  rw [evalBlochWithLift_mkCycle3 B₁ L, evalBlochWithLift_mkCycle3 B₂ L]
  let evalH : RawChain G 2 →ₗ[ℚ] PreBloch K := Finsupp.linearCombination ℚ H
  have hevalH_act : ∀ {c : RawChain G 2}, InSub P c → ∀ g, evalH (rawAct g c) = evalH c := by
    intro c hc g
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [rawAct_single]
    simp only [evalH, Finsupp.linearCombination_single, hH_inv v g (hc v hv)]
  have hraw : ∀ {c : RawChain G 3}, InSub P c →
      evalRaw3 B₁ c - evalRaw3 B₂ c - evalH (rawD c) ∈ fiveTermPre K := by
    intro c hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v hv => ?_
    rw [rawD_single, map_sum]
    have hterm :
        evalRaw3 B₁ (Finsupp.single v (c v)) - evalRaw3 B₂ (Finsupp.single v (c v)) -
          ∑ p : Fin 4, evalH ((Cx.sign p.val : ℚ) • Finsupp.single (v ∘ p.succAbove) (c v)) =
        c v • (B₁.J v - B₂.J v - ∑ p : Fin 4, (Cx.sign p.val : ℚ) • H (v ∘ p.succAbove)) := by
      simp only [evalRaw3, evalH, Finsupp.linearCombination_single, map_smul,
        smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => smul_comm _ _ _
    rw [hterm]
    exact Submodule.smul_mem _ _ (hdiff v (hc v hv))
  let c1 : (Fin 4 → G) → PreBloch K := fun v => evalRaw3 B₁ (L.f3 v)
  let c2 : (Fin 4 → G) → PreBloch K := fun v => evalRaw3 B₂ (L.f3 v)
  let cH : (Fin 3 → G) → PreBloch K := fun v => evalH (L.f2 v)
  have hc1_inv : ∀ v g, c1 (fun i => v i * g) = c1 v := fun v g => by
    change evalRaw3 B₁ (L.f3 (fun i => v i * g)) = _; rw [L.eq3, evalRaw3_act B₁ (L.sub3 v) g]
  have hc2_inv : ∀ v g, c2 (fun i => v i * g) = c2 v := fun v g => by
    change evalRaw3 B₂ (L.f3 (fun i => v i * g)) = _; rw [L.eq3, evalRaw3_act B₂ (L.sub3 v) g]
  have hcH_inv : ∀ v g, cH (fun i => v i * g) = cH v := fun v g => by
    change evalH (L.f2 (fun i => v i * g)) = _; rw [L.eq2, hevalH_act (L.sub2 v) g]
  have hchain : ∀ w : (Chains G).E (-3),
      evalChain3 c1 w - evalChain3 c2 w -
        evalChain2 cH ((Chains G).d (i := -3) (j := -2) (by decide) w) ∈ fiveTermPre K := by
    intro w
    induction w using Tuple.induction with
    | zero => simp
    | add a b ha hb =>
      have e : (evalChain3 c1 (a + b) - evalChain3 c2 (a + b) -
          evalChain2 cH ((Chains G).d (i := -3) (j := -2) (by decide) (a + b))) =
        (evalChain3 c1 a - evalChain3 c2 a -
          evalChain2 cH ((Chains G).d (i := -3) (j := -2) (by decide) a)) +
        (evalChain3 c1 b - evalChain3 c2 b -
          evalChain2 cH ((Chains G).d (i := -3) (j := -2) (by decide) b)) := by
        simp only [map_add]; abel
      rw [e]; exact Submodule.add_mem _ ha hb
    | single n hn v q =>
      obtain rfl : n = 3 := by omega
      change evalChain3 c1 (barTuple3 v q) - evalChain3 c2 (barTuple3 v q) -
        evalChain2 cH ((Chains G).d (i := -3) (j := -2) (by decide) (barTuple3 v q)) ∈ _
      rw [evalChain3_barTuple3 c1 hc1_inv, evalChain3_barTuple3 c2 hc2_inv,
        d_barTuple3, map_sub, map_add, map_sub]
      simp only [evalChain2_barTuple2 cH hcH_inv]
      have hv : c1 v - c2 v -
          (cH (v ∘ (0 : Fin 4).succAbove) - cH (v ∘ (1 : Fin 4).succAbove) +
           cH (v ∘ (2 : Fin 4).succAbove) - cH (v ∘ (3 : Fin 4).succAbove)) =
          evalRaw3 B₁ (L.f3 v) - evalRaw3 B₂ (L.f3 v) - evalH (rawD (L.f3 v)) := by
        rw [L.d3, map_sum, Fin.sum_univ_four]
        have h0 : Cx.sign (0 : Fin 4).val = 1 := by decide
        have h1 : Cx.sign (1 : Fin 4).val = -1 := by decide
        have h2' : Cx.sign (2 : Fin 4).val = 1 := by decide
        have h3' : Cx.sign (3 : Fin 4).val = -1 := by decide
        simp only [h0, h1, h2', h3', Int.cast_one, Int.cast_neg, one_smul, neg_smul, map_neg]
        change evalRaw3 B₁ (L.f3 v) - evalRaw3 B₂ (L.f3 v) -
          (cH (v ∘ (0 : Fin 4).succAbove) - cH (v ∘ (1 : Fin 4).succAbove) +
           cH (v ∘ (2 : Fin 4).succAbove) - cH (v ∘ (3 : Fin 4).succAbove)) =
          evalRaw3 B₁ (L.f3 v) - evalRaw3 B₂ (L.f3 v) -
          (cH (v ∘ (0 : Fin 4).succAbove) + -cH (v ∘ (1 : Fin 4).succAbove) +
           cH (v ∘ (2 : Fin 4).succAbove) + -cH (v ∘ (3 : Fin 4).succAbove))
        abel
      rw [← smul_sub, ← smul_sub, ← smul_add, ← smul_sub, ← smul_sub, hv]
      exact Submodule.smul_mem _ _ (hraw (L.sub3 v))
  have hmem := hchain z
  rw [hz', map_zero, sub_zero] at hmem
  exact (Submodule.Quotient.eq _).mpr hmem

/-- Evaluation on a generic 3-cycle: if a raw 3-chain `c` is supported in `P` and its image
`z` in `(Chains G).E (-3)` is a cycle, then `evalBlochOn B (mkCycle3 z hz)` is directly given
by `evalRaw3 B c` in `PreBlochQ K`. -/
lemma evalBlochOn_of_inSub {P : AcyclicSub G} (B : BlochCocycleOn K P)
    (c : RawChain G 3) (hc : InSub P c)
    (hz : (Chains G).d (i := -3) (j := -2) (by decide)
      (Finsupp.linearCombination ℚ (fun v => barTuple3 v 1) c) = 0) :
    blochGroupToPreBlochQ K
      (evalBlochOn B (mkCycle3 (Finsupp.linearCombination ℚ (fun v => barTuple3 v 1) c) hz)) =
      Submodule.Quotient.mk (evalRaw3 B c) := by
  classical
  -- Construct an `AcyclicLift4 P` that is the identity on tuples already in `P`!
  -- Actually, even simpler: on `P`, `L.f_k v` and `single v 1` are homotopic inside `P`,
  -- OR just build `L'` with `L'.f_k v = single v 1` when `P.mem v`!
  let L0 := Classical.choice (exists_acyclicLift4 P)
  -- Build a lift L' which equals `Finsupp.single v 1` whenever `P.mem v`!
  let f0' : (Fin 1 → G) → RawChain G 0 := fun v =>
    if P.mem v then Finsupp.single v 1 else L0.f0 v
  have sub0' : ∀ v, InSub P (f0' v) := fun v => by
    dsimp only [f0']; split_ifs with h
    · exact inSub_single P h 1
    · exact L0.sub0 v
  have eq0' : ∀ v g, f0' (fun i => v i * g) = rawAct g (f0' v) := fun v g => by
    dsimp only [f0']
    have hiff : P.mem (fun i => v i * g) ↔ P.mem v :=
      ⟨fun h => by
        have := P.mul_right _ g⁻¹ h
        convert this using 1; ext i; simp,
       fun h => P.mul_right v g h⟩
    by_cases hv : P.mem v
    · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv, rawAct_single]
    · rw [ite_eq_right (fun h => hv (hiff.mp h)), ite_eq_right hv, L0.eq0 v g]
  have aug0' : ∀ v, rawAug (f0' v) = 1 := fun v => by
    dsimp only [f0']; split_ifs
    · simp
    · exact L0.aug0 v
  have step : ∀ {k : ℕ} (fk : (Fin (k + 1) → G) → RawChain G k)
      (hsub : ∀ v, InSub P (fk v))
      (heq : ∀ v g, fk (fun i => v i * g) = rawAct g (fk v))
      (hspec : ∀ v, P.mem v → fk v = Finsupp.single v 1)
      (hfill : ∃ f : (Fin (k + 2) → G) → RawChain G (k + 1),
        (∀ v, InSub P (f v)) ∧
        (∀ v g, f (fun i => v i * g) = rawAct g (f v)) ∧
        (∀ v, rawD (f v) = ∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) • fk (v ∘ p.succAbove))),
      ∃ f' : (Fin (k + 2) → G) → RawChain G (k + 1),
        (∀ v, InSub P (f' v)) ∧
        (∀ v g, f' (fun i => v i * g) = rawAct g (f' v)) ∧
        (∀ v, P.mem v → f' v = Finsupp.single v 1) ∧
        (∀ v, rawD (f' v) = ∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) • fk (v ∘ p.succAbove)) := by
    intro k fk _ _ hspec ⟨f, sf, ef, df⟩
    refine ⟨fun v => if P.mem v then Finsupp.single v 1 else f v, ?_, ?_, ?_, ?_⟩
    · intro v; dsimp only; split_ifs with h; exact inSub_single P h 1; exact sf v
    · intro v g
      dsimp only
      have hiff : P.mem (fun i => v i * g) ↔ P.mem v :=
        ⟨fun h => by have := P.mul_right _ g⁻¹ h; convert this using 1; ext i; simp,
         fun h => P.mul_right v g h⟩
      by_cases hv : P.mem v
      · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv, rawAct_single]
      · rw [ite_eq_right (fun h => hv (hiff.mp h)), ite_eq_right hv, ef v g]
    · intro v hv; dsimp only; exact ite_eq_left hv
    · intro v; dsimp only; split_ifs with hv
      · rw [rawD_single]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hspec _ (P.face v p hv)]
      · exact df v
  have ⟨f1', sub1', eq1', spec1', d1'⟩ := step f0' sub0' eq0'
    (fun v hv => by dsimp only [f0']; exact ite_eq_left hv)
    (exists_equivariant_fill_zero P
      (fun v : Fin 2 → G => ∑ p : Fin 2, (Cx.sign p.val : ℚ) • f0' (v ∘ p.succAbove))
      (fun v => inSub_sum P _ _ fun p _ => inSub_smul P _ (sub0' _))
      (fun v g => by
        simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun p _ => ?_; rw [← eq0']; rfl)
      (fun v => by
        rw [Fin.sum_univ_two, map_add, map_smul, map_smul, aug0', aug0']
        have h0 : Cx.sign (0 : Fin 2).val = 1 := by decide
        have h1 : Cx.sign (1 : Fin 2).val = -1 := by decide
        rw [h0, h1]; norm_num))
  have ⟨f2', sub2', eq2', spec2', d2'⟩ := step f1' sub1' eq1' spec1'
    (exists_equivariant_fill_succ P
      (fun v : Fin 3 → G => ∑ p : Fin 3, (Cx.sign p.val : ℚ) • f1' (v ∘ p.succAbove))
      (fun v => inSub_sum P _ _ fun p _ => inSub_smul P _ (sub1' _))
      (fun v g => by
        simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun p _ => ?_; rw [← eq1']; rfl)
      (fun v => by simp only [map_sum, map_smul, d1']; exact alt_face_cancel f0' v))
  have ⟨f3', sub3', eq3', spec3', d3'⟩ := step f2' sub2' eq2' spec2'
    (exists_equivariant_fill_succ P
      (fun v : Fin 4 → G => ∑ p : Fin 4, (Cx.sign p.val : ℚ) • f2' (v ∘ p.succAbove))
      (fun v => inSub_sum P _ _ fun p _ => inSub_smul P _ (sub2' _))
      (fun v g => by
        simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun p _ => ?_; rw [← eq2']; rfl)
      (fun v => by simp only [map_sum, map_smul, d2']; exact alt_face_cancel f1' v))
  have ⟨f4', sub4', eq4', _, d4'⟩ := step f3' sub3' eq3' spec3'
    (exists_equivariant_fill_succ P
      (fun v : Fin 5 → G => ∑ p : Fin 5, (Cx.sign p.val : ℚ) • f3' (v ∘ p.succAbove))
      (fun v => inSub_sum P _ _ fun p _ => inSub_smul P _ (sub3' _))
      (fun v g => by
        simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun p _ => ?_; rw [← eq3']; rfl)
      (fun v => by simp only [map_sum, map_smul, d3']; exact alt_face_cancel f2' v))
  let L' : AcyclicLift4 P :=
    ⟨f0', f1', f2', f3', f4', sub0', sub1', sub2', sub3', sub4',
      eq0', eq1', eq2', eq3', eq4', aug0', d1', d2', d3', d4'⟩
  rw [evalBlochOn_eq_withLift B L', evalBlochWithLift_mkCycle3 B L']
  congr 1
  have hc_inv : ∀ v g, evalRaw3 B (L'.f3 (fun i => v i * g)) = evalRaw3 B (L'.f3 v) := fun v g => by
    rw [L'.eq3, evalRaw3_act B (L'.sub3 v) g]
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finsupp.linearCombination_single]
  have hsm : c v • barTuple3 v 1 = barTuple3 v (c v) := by
    rw [← barTuple3_smul, mul_one]
  rw [hsm, evalChain3_barTuple3 _ hc_inv]
  change c v • evalRaw3 B (f3' v) = evalRaw3 B (Finsupp.single v (c v))
  rw [spec3' v (hc v hv)]
  simp [evalRaw3]

end EvalBlochCocycle

end AcyclicSubcomplex

/-! ## 2. Ptolemy determinants, generic subcomplex `C_gen`, and Dupont–Zickert acyclicity -/

section PtolemyAndCGen

/-- Prefix sum `∑_{j < i} t j` for a multi-index `t : Fin (k + 1) → ℕ`. -/
def prefixSum {k : ℕ} (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), t j

lemma prefixSum_add_lt {k n : ℕ} {t : Fin (k + 1) → ℕ} (ht : ∑ i, t i = n)
    (i : Fin (k + 1)) (r : Fin (t i)) : prefixSum t i + r.val < n := by
  have hle : prefixSum t i + t i ≤ ∑ j : Fin (k + 1), t j := by
    have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : i ∉ Finset.univ.filter (· < i) := by simp
    calc prefixSum t i + t i
        = ∑ j ∈ insert i (Finset.univ.filter (· < i)), t j := by
          rw [Finset.sum_insert hnot, prefixSum, add_comm]
      _ ≤ ∑ j : Fin (k + 1), t j := Finset.sum_le_sum_of_subset hsub
  omega

lemma prefixSum_add_le_prefixSum {k : ℕ} (t : Fin (k + 1) → ℕ)
    {i j : Fin (k + 1)} (hij : i < j) :
    prefixSum t i + t i ≤ prefixSum t j := by
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hm').2 hij⟩
  calc prefixSum t i + t i
      = ∑ m ∈ insert i (Finset.univ.filter (· < i)), t m := by
        rw [Finset.sum_insert hnot, prefixSum, add_comm]
    _ ≤ prefixSum t j := Finset.sum_le_sum_of_subset hsub

/-- Order-preserving bijection `(Σ i, Fin (t i)) ≃ Fin n` for `∑ t = n`. -/
def sigmaFinEquiv {k n : ℕ} (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    (Σ i : Fin (k + 1), Fin (t i)) ≃ Fin n :=
  Equiv.ofBijective
    (fun p => ⟨prefixSum t p.1 + p.2.val, prefixSum_add_lt ht p.1 p.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro p q hpq
      have hval : prefixSum t p.1 + p.2.val = prefixSum t q.1 + q.2.val :=
        congrArg Fin.val hpq
      rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
      · have := prefixSum_add_le_prefixSum t hlt
        omega
      · rcases p with ⟨i, r⟩; rcases q with ⟨j, s⟩
        dsimp only at heq hval
        subst heq
        have : r = s := Fin.ext (by omega)
        subst this; rfl
      · have := prefixSum_add_le_prefixSum t hgt
        omega, by
      simp [Fintype.card_sigma, ht]⟩)

@[simp] lemma sigmaFinEquiv_apply_val {k n : ℕ} (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n)
    (p : Σ i : Fin (k + 1), Fin (t i)) :
    (sigmaFinEquiv t ht p).val = prefixSum t p.1 + p.2.val := rfl

lemma fin_lt_of_sum_eq {k n : ℕ} {t : Fin (k + 1) → ℕ} (ht : ∑ i, t i = n)
    (i : Fin (k + 1)) (r : Fin (t i)) : r.val < n := by
  have hle : t i ≤ ∑ j : Fin (k + 1), t j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Row-stacked Ptolemy matrix: for `∑ t = n`, stack the first `t i` rows of `g i` in order. -/
def rowPtolemyMatrix {R : Type*} {k n : ℕ}
    (g : Fin (k + 1) → Matrix (Fin n) (Fin n) R)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) : Matrix (Fin n) (Fin n) R :=
  fun r c =>
    let p := (sigmaFinEquiv t ht).symm r
    g p.1 ⟨p.2.val, fin_lt_of_sum_eq ht p.1 p.2⟩ c

lemma rowPtolemyMatrix_apply_of_symm {R : Type*} {k n : ℕ}
    (g : Fin (k + 1) → Matrix (Fin n) (Fin n) R)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) (r c : Fin n)
    (p : Σ i : Fin (k + 1), Fin (t i)) (hp : (sigmaFinEquiv t ht).symm r = p) :
    rowPtolemyMatrix g t ht r c = g p.1 ⟨p.2.val, fin_lt_of_sum_eq ht p.1 p.2⟩ c := by
  dsimp only [rowPtolemyMatrix]
  cases hp
  rfl

/-- Row-stacked Ptolemy determinant `det(rowPtolemyMatrix g t ht)`. -/
def rowPtolemyDet {R : Type*} [CommRing R] {k n : ℕ}
    (g : Fin (k + 1) → Matrix (Fin n) (Fin n) R)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) : R :=
  (rowPtolemyMatrix g t ht).det

lemma rowPtolemyMatrix_mul {R : Type*} [CommRing R] {k n : ℕ}
    (g : Fin (k + 1) → Matrix (Fin n) (Fin n) R) (h : Matrix (Fin n) (Fin n) R)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    rowPtolemyMatrix (fun i => g i * h) t ht = rowPtolemyMatrix g t ht * h := by
  ext r c
  simp only [rowPtolemyMatrix, Matrix.mul_apply]

lemma rowPtolemyDet_mul {R : Type*} [CommRing R] {k n : ℕ}
    (g : Fin (k + 1) → Matrix (Fin n) (Fin n) R) (h : Matrix (Fin n) (Fin n) R)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    rowPtolemyDet (fun i => g i * h) t ht = rowPtolemyDet g t ht * h.det := by
  rw [rowPtolemyDet, rowPtolemyMatrix_mul, Matrix.det_mul, rowPtolemyDet]

lemma rowPtolemyMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {k n : ℕ}
    (g : Fin (k + 1) → Matrix (Fin n) (Fin n) R)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    (rowPtolemyMatrix g t ht).map f = rowPtolemyMatrix (fun i => (g i).map f) t ht := by
  ext r c
  rfl

lemma rowPtolemyDet_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {k n : ℕ}
    (g : Fin (k + 1) → Matrix (Fin n) (Fin n) R)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    f (rowPtolemyDet g t ht) = rowPtolemyDet (fun i => (g i).map f) t ht := by
  rw [rowPtolemyDet, RingHom.map_det, RingHom.mapMatrix_apply, rowPtolemyMatrix_map, rowPtolemyDet]

/-- Insert `0` at index `p : Fin (k + 2)` into a multi-index `t : Fin (k + 1) → ℕ`. -/
def insertZero {k : ℕ} (p : Fin (k + 2)) (t : Fin (k + 1) → ℕ) : Fin (k + 2) → ℕ :=
  Fin.insertNth (α := fun _ => ℕ) p 0 t

lemma insertZero_self {k : ℕ} (p : Fin (k + 2)) (t : Fin (k + 1) → ℕ) :
    insertZero p t p = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℕ) p 0 t

lemma insertZero_succAbove {k : ℕ} (p : Fin (k + 2)) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    insertZero p t (p.succAbove i) = t i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℕ) p 0 t i

lemma sum_insertZero {k : ℕ} (p : Fin (k + 2)) (t : Fin (k + 1) → ℕ) :
    ∑ j : Fin (k + 2), insertZero p t j = ∑ i : Fin (k + 1), t i := by
  rw [Fin.sum_univ_succAbove _ p, insertZero_self, zero_add]
  refine Finset.sum_congr rfl fun i _ => insertZero_succAbove p t i

lemma prefixSum_insertZero {k : ℕ} (p : Fin (k + 2)) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    prefixSum (insertZero p t) (p.succAbove i) = prefixSum t i := by
  unfold prefixSum
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· < p.succAbove i)) (· = p)]
  have h0 : (∑ x ∈ (Finset.univ.filter (· < p.succAbove i)).filter (· = p), insertZero p t x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, insertZero_self]
  rw [h0, zero_add]
  symm
  refine Finset.sum_nbij (fun j => p.succAbove j) ?_ ?_ ?_ ?_
  · intro j hj
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.succAbove_lt_succAbove_iff.mpr hlt⟩, Fin.succAbove_ne p j⟩
  · intro a _ b _ hab
    exact Fin.succAbove_right_injective hab
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx1, hxne⟩
    have hlt : x < p.succAbove i := (Finset.mem_filter.mp hx1).2
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.succAbove_lt_succAbove_iff.mp hlt⟩, rfl⟩
  · intro j _
    exact (insertZero_succAbove p t j).symm

lemma rowPtolemyMatrix_face {R : Type*} {k n : ℕ}
    (g : Fin (k + 2) → Matrix (Fin n) (Fin n) R) (p : Fin (k + 2))
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    rowPtolemyMatrix (g ∘ p.succAbove) t ht =
      rowPtolemyMatrix g (insertZero p t) ((sum_insertZero p t).trans ht) := by
  ext r c
  set ht' : ∑ j, insertZero p t j = n := (sum_insertZero p t).trans ht
  set a := (sigmaFinEquiv t ht).symm r
  have ha : sigmaFinEquiv t ht a = r := (sigmaFinEquiv t ht).apply_symm_apply r
  let b : Σ j : Fin (k + 2), Fin (insertZero p t j) :=
    ⟨p.succAbove a.1, ⟨a.2.val, by rw [insertZero_succAbove]; exact a.2.isLt⟩⟩
  have hb : sigmaFinEquiv (insertZero p t) ht' b = r := by
    apply Fin.ext
    rw [← ha, sigmaFinEquiv_apply_val, sigmaFinEquiv_apply_val]
    exact congrArg (· + a.2.val) (prefixSum_insertZero p t a.1)
  have hsymm : (sigmaFinEquiv (insertZero p t) ht').symm r = b :=
    (sigmaFinEquiv (insertZero p t) ht').symm_apply_eq.mpr hb.symm
  rw [rowPtolemyMatrix_apply_of_symm g (insertZero p t) ht' r c b hsymm]
  rfl

lemma rowPtolemyDet_face {R : Type*} [CommRing R] {k n : ℕ}
    (g : Fin (k + 2) → Matrix (Fin n) (Fin n) R) (p : Fin (k + 2))
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    rowPtolemyDet (g ∘ p.succAbove) t ht =
      rowPtolemyDet g (insertZero p t) ((sum_insertZero p t).trans ht) := by
  rw [rowPtolemyDet, rowPtolemyMatrix_face, rowPtolemyDet]

/-- Common non-vanishing of finitely many polynomials over an infinite field
(Dupont–Zickert Lemma 1.3). -/
lemma exists_matrix_forall_eval_ne_zero {K : Type*} [Field K] [Infinite K]
    {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n × Fin n) K)
    (hf : ∀ i ∈ s, ∃ M : Matrix (Fin n) (Fin n) K,
      MvPolynomial.eval (fun rc => M rc.1 rc.2) (f i) ≠ 0) :
    ∃ M : Matrix (Fin n) (Fin n) K,
      ∀ i ∈ s, MvPolynomial.eval (fun rc => M rc.1 rc.2) (f i) ≠ 0 := by
  classical
  let P : MvPolynomial (Fin n × Fin n) K := ∏ i ∈ s, f i
  have hP : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    obtain ⟨M, hM⟩ := hf i hi
    intro h0
    rw [h0, map_zero] at hM
    exact hM rfl
  have hex : ∃ x : Fin n × Fin n → K, MvPolynomial.eval x P ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP
    exact MvPolynomial.funext fun x => by rw [hall x, map_zero]
  obtain ⟨x, hx⟩ := hex
  refine ⟨fun r c => x (r, c), fun i hi h0 => hx ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hi h0

/-- Generic-tuple predicate for `GL (Fin n) K`: all Ptolemy determinants are nonzero. -/
def IsGeneric {K : Type} [Field K] {n k : ℕ} (g : Fin (k + 1) → GL (Fin n) K) : Prop :=
  ∀ (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n),
    rowPtolemyDet (fun i => (g i).val) t ht ≠ 0

lemma isGeneric_mul_right {K : Type} [Field K] {n k : ℕ}
    (g : Fin (k + 1) → GL (Fin n) K) (h : GL (Fin n) K) (hg : IsGeneric g) :
    IsGeneric (fun i => g i * h) := by
  intro t ht
  have heq : (fun i => (g i * h).val) = (fun i => (g i).val * h.val) := rfl
  rw [heq, rowPtolemyDet_mul]
  exact mul_ne_zero (hg t ht) h.det_ne_zero

lemma isGeneric_face {K : Type} [Field K] {n k : ℕ}
    (g : Fin (k + 2) → GL (Fin n) K) (p : Fin (k + 2)) (hg : IsGeneric g) :
    IsGeneric (g ∘ p.succAbove) := by
  intro t ht
  have heq : (fun i => ((g ∘ p.succAbove) i).val) = (fun i => (g i).val) ∘ p.succAbove := rfl
  rw [heq, rowPtolemyDet_face]
  exact hg _ _

lemma isGeneric_one {K : Type} [Field K] (n : ℕ) :
    IsGeneric (fun _ : Fin 1 => (1 : GL (Fin n) K)) := by
  intro t ht
  have hmat : rowPtolemyMatrix (fun _ : Fin 1 => ((1 : GL (Fin n) K)).val) t ht = 1 := by
    ext r c
    set p := (sigmaFinEquiv t ht).symm r
    have hp : sigmaFinEquiv t ht p = r := (sigmaFinEquiv t ht).apply_symm_apply r
    have hp1 : p.1 = 0 := Fin.eq_zero p.1
    have hpre : prefixSum t p.1 = 0 := by
      rw [hp1, prefixSum]
      have hemp : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by
        ext x; simp
      rw [hemp, Finset.sum_empty]
    have hrval : p.2.val = r.val := by
      have := congrArg Fin.val hp
      rw [sigmaFinEquiv_apply_val, hpre, zero_add] at this
      exact this
    have hfin : (⟨p.2.val, fin_lt_of_sum_eq ht p.1 p.2⟩ : Fin n) = r := Fin.ext hrval
    change (1 : Matrix (Fin n) (Fin n) K) ⟨p.2.val, _⟩ c = (1 : Matrix (Fin n) (Fin n) K) r c
    rw [hfin]
  rw [rowPtolemyDet, hmat, Matrix.det_one]
  exact one_ne_zero

/-- The polynomial `M ↦ rowPtolemyDet (Fin.cons M v) t ht` in `MvPolynomial (Fin n × Fin n) K`. -/
def ptolemyPoly {K : Type} [Field K] {n k : ℕ}
    (v : Fin (k + 1) → Matrix (Fin n) (Fin n) K)
    (t : Fin (k + 2) → ℕ) (ht : ∑ i, t i = n) : MvPolynomial (Fin n × Fin n) K :=
  let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    fun r c => MvPolynomial.X (r, c)
  let Cmat : Fin (k + 1) → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    fun i => (v i).map MvPolynomial.C
  rowPtolemyDet (Fin.cons Xmat Cmat) t ht

lemma eval_ptolemyPoly {K : Type} [Field K] {n k : ℕ}
    (v : Fin (k + 1) → Matrix (Fin n) (Fin n) K)
    (t : Fin (k + 2) → ℕ) (ht : ∑ i, t i = n) (M : Matrix (Fin n) (Fin n) K) :
    MvPolynomial.eval (fun rc => M rc.1 rc.2) (ptolemyPoly v t ht) =
      rowPtolemyDet (Fin.cons M v) t ht := by
  unfold ptolemyPoly
  rw [rowPtolemyDet_map]
  congr 1
  ext i r c
  cases i using Fin.cases with
  | zero =>
    change MvPolynomial.eval (fun rc : Fin n × Fin n => M rc.1 rc.2) (MvPolynomial.X (r, c)) = M r c
    exact MvPolynomial.eval_X (r, c)
  | succ j =>
    change MvPolynomial.eval (fun rc : Fin n × Fin n => M rc.1 rc.2) (MvPolynomial.C (v j r c)) = v j r c
    exact MvPolynomial.eval_C (v j r c)

/-- For any generic `v` and multi-index `t` with `∑ t = n`, `ptolemyPoly v t ht` is nonzero
at an explicit matrix `M₀` obtained by shifting rows of `v 0`. -/
lemma exists_matrix_ptolemyDet_cons_ne_zero {K : Type} [Field K] {n k : ℕ}
    (v : Fin (k + 1) → GL (Fin n) K) (hv : IsGeneric v)
    (t : Fin (k + 2) → ℕ) (ht : ∑ i, t i = n) :
    ∃ M : Matrix (Fin n) (Fin n) K,
      rowPtolemyDet (Fin.cons M (fun i => (v i).val)) t ht ≠ 0 := by
  -- Define t' : Fin (k + 1) → ℕ merging t 0 and t 1 into index 0.
  let t' : Fin (k + 1) → ℕ :=
    Fin.cases (t 0 + t 1) (fun j => t j.succ.succ)
  have ht' : ∑ i : Fin (k + 1), t' i = n := by
    rw [Fin.sum_univ_succ] at ht
    rw [Fin.sum_univ_succ] at ht
    rw [Fin.sum_univ_succ]
    simpa [t', add_assoc] using ht
  have ht01 : t 0 + t 1 ≤ n := by
    have := Finset.single_le_sum (f := t') (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
    simpa [t', ht'] using this
  -- Matrix M₀ whose first t 0 rows are rows t 1 .. t 1 + t 0 - 1 of v 0.
  let M₀ : Matrix (Fin n) (Fin n) K := fun r c =>
    if h : r.val < t 0 then (v 0).val ⟨t 1 + r.val, by omega⟩ c else 0
  refine ⟨M₀, ?_⟩
  -- Build a permutation σ : Fin n ≃ Fin n relating rowPtolemyMatrix (Fin.cons M₀ v) t
  -- and rowPtolemyMatrix v t'.
  let e1 := sigmaFinEquiv t ht
  let e2 := sigmaFinEquiv t' ht'
  let mapIdx : (Σ i : Fin (k + 2), Fin (t i)) → (Σ i : Fin (k + 1), Fin (t' i)) := fun p =>
    match p with
    | ⟨i, r⟩ =>
      Fin.cases
        (motive := fun i => Fin (t i) → Σ j : Fin (k + 1), Fin (t' j))
        (fun r => ⟨0, ⟨t 1 + r.val, by simp [t']; omega⟩⟩)
        (fun j =>
          Fin.cases
            (motive := fun j => Fin (t j.succ) → Σ j : Fin (k + 1), Fin (t' j))
            (fun r => ⟨0, ⟨r.val, by simp [t']; omega⟩⟩)
            (fun m r => ⟨m.succ, ⟨r.val, r.isLt⟩⟩)
            j)
        i r
  have hmap_inj : Function.Injective mapIdx := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
    cases i₁ using Fin.cases with
    | zero =>
      cases i₂ using Fin.cases with
      | zero =>
        simp only [mapIdx, Fin.cases_zero, Sigma.mk.inj_iff, heq_eq_eq, Fin.mk.injEq] at h
        have : r₁ = r₂ := Fin.ext (by omega)
        subst this; rfl
      | succ j₂ =>
        cases j₂ using Fin.cases with
        | zero =>
          simp only [mapIdx, Fin.cases_zero, Fin.cases_succ, Sigma.mk.inj_iff, heq_eq_eq,
            Fin.mk.injEq] at h
          have hr2 : r₂.val < t 1 := r₂.isLt
          omega
        | succ m₂ =>
          simp only [mapIdx, Fin.cases_zero, Fin.cases_succ, Sigma.mk.inj_iff] at h
          exact absurd h.1 (Fin.succ_ne_zero m₂).symm
    | succ j₁ =>
      cases j₁ using Fin.cases with
      | zero =>
        cases i₂ using Fin.cases with
        | zero =>
          simp only [mapIdx, Fin.cases_zero, Fin.cases_succ, Sigma.mk.inj_iff, heq_eq_eq,
            Fin.mk.injEq] at h
          have hr1 : r₁.val < t 1 := r₁.isLt
          omega
        | succ j₂ =>
          cases j₂ using Fin.cases with
          | zero =>
            simp only [mapIdx, Fin.cases_zero, Fin.cases_succ, Sigma.mk.inj_iff, heq_eq_eq,
              Fin.mk.injEq] at h
            have : r₁ = r₂ := Fin.ext h.2
            subst this; rfl
          | succ m₂ =>
            simp only [mapIdx, Fin.cases_zero, Fin.cases_succ, Sigma.mk.inj_iff] at h
            exact absurd h.1 (Fin.succ_ne_zero m₂).symm
      | succ m₁ =>
        cases i₂ using Fin.cases with
        | zero =>
          simp only [mapIdx, Fin.cases_zero, Fin.cases_succ, Sigma.mk.inj_iff] at h
          exact absurd h.1 (Fin.succ_ne_zero m₁)
        | succ j₂ =>
          cases j₂ using Fin.cases with
          | zero =>
            simp only [mapIdx, Fin.cases_zero, Fin.cases_succ, Sigma.mk.inj_iff] at h
            exact absurd h.1 (Fin.succ_ne_zero m₁)
          | succ m₂ =>
            simp only [mapIdx, Fin.cases_succ, Sigma.mk.inj_iff] at h
            obtain ⟨hm, hr⟩ := h
            have hm' : m₁ = m₂ := Fin.succ_injective _ hm
            subst hm'
            have hr' : r₁ = r₂ := Fin.ext (by
              have := eq_of_heq hr
              exact congrArg Fin.val this)
            subst hr'; rfl
  let equivIdx : (Σ i : Fin (k + 2), Fin (t i)) ≃ (Σ i : Fin (k + 1), Fin (t' i)) :=
    Equiv.ofBijective mapIdx
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hmap_inj, by
        simp [Fintype.card_sigma, ht, ht']⟩)
  let σ : Equiv.Perm (Fin n) := (e1.symm.trans equivIdx).trans e2
  have hsub : rowPtolemyMatrix (Fin.cons M₀ (fun i => (v i).val)) t ht =
      (rowPtolemyMatrix (fun i => (v i).val) t' ht').submatrix σ id := by
    ext r c
    change rowPtolemyMatrix (Fin.cons M₀ (fun i => (v i).val)) t ht r c =
      rowPtolemyMatrix (fun i => (v i).val) t' ht' (σ r) c
    have hsymm : (sigmaFinEquiv t' ht').symm (σ r) = equivIdx ((sigmaFinEquiv t ht).symm r) := by
      simp [σ, e1, e2]
    rw [rowPtolemyMatrix_apply_of_symm (fun i => (v i).val) t' ht' (σ r) c _ hsymm]
    dsimp only [rowPtolemyMatrix]
    have hstep : ∀ p : Σ i : Fin (k + 2), Fin (t i),
        (Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) K) M₀ (fun i => (v i).val) p.1)
          ⟨p.2.val, fin_lt_of_sum_eq ht p.1 p.2⟩ c =
          (v (equivIdx p).1).val ⟨(equivIdx p).2.val, fin_lt_of_sum_eq ht' (equivIdx p).1 (equivIdx p).2⟩ c := by
      rintro ⟨i, j⟩
      cases i using Fin.cases with
      | zero =>
        change M₀ ⟨j.val, _⟩ c = (v 0).val ⟨t 1 + j.val, _⟩ c
        exact dite_eq_left j.isLt
      | succ a =>
        cases a using Fin.cases with
        | zero => rfl
        | succ m => rfl
    exact hstep ((sigmaFinEquiv t ht).symm r)
  rw [rowPtolemyDet, hsub, Matrix.det_permute]
  exact mul_ne_zero (by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]) (hv t' ht')

/-- The generic ordered-basis bar complex `C_gen (GL (Fin n) K)` as an `AcyclicSub`. -/
def cgenSub (K : Type) [Field K] [CharZero K] (n : ℕ) : AcyclicSub (GL (Fin n) K) where
  mem := IsGeneric
  mul_right := isGeneric_mul_right
  face := isGeneric_face
  nonempty0 := ⟨1, isGeneric_one n⟩
  cone := by
    classical
    intro k S hS
    -- Index set: `Option (S × {t : Fin (k + 2) → Fin (n + 1) // ∑ i, (t i).val = n})`
    let T := {t : Fin (k + 2) → Fin (n + 1) // ∑ i, (t i).val = n}
    let ι := Option (↥S × T)
    let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
      fun r c => MvPolynomial.X (r, c)
    let f : ι → MvPolynomial (Fin n × Fin n) K := fun
      | none => Xmat.det
      | some (v, t) => ptolemyPoly (fun i => (v.1 i).val) (fun i => (t.1 i).val) t.2
    have hf : ∀ i ∈ (Finset.univ : Finset ι),
        ∃ M : Matrix (Fin n) (Fin n) K,
          MvPolynomial.eval (fun rc => M rc.1 rc.2) (f i) ≠ 0 := by
      rintro (⟨⟩ | ⟨v, t⟩) _
      · refine ⟨1, ?_⟩
        change MvPolynomial.eval (fun rc => (1 : Matrix (Fin n) (Fin n) K) rc.1 rc.2) Xmat.det ≠ 0
        rw [RingHom.map_det, RingHom.mapMatrix_apply]
        have h1 : Xmat.map (MvPolynomial.eval (fun rc => (1 : Matrix (Fin n) (Fin n) K) rc.1 rc.2)) = 1 := by
          ext r c
          change MvPolynomial.eval (fun rc => (1 : Matrix (Fin n) (Fin n) K) rc.1 rc.2) (MvPolynomial.X (r, c)) = _
          exact MvPolynomial.eval_X (r, c)
        rw [h1, Matrix.det_one]
        exact one_ne_zero
      · obtain ⟨M, hM⟩ := exists_matrix_ptolemyDet_cons_ne_zero v.1 (hS v.1 v.2)
          (fun i => (t.1 i).val) t.2
        exact ⟨M, by simpa [f, eval_ptolemyPoly] using hM⟩
    obtain ⟨M, hM⟩ := exists_matrix_forall_eval_ne_zero Finset.univ f hf
    have hdet : M.det ≠ 0 := by
      have h0 := hM none (Finset.mem_univ _)
      dsimp only [f] at h0
      rw [RingHom.map_det, RingHom.mapMatrix_apply] at h0
      have h1 : Xmat.map (MvPolynomial.eval (fun rc => M rc.1 rc.2)) = M := by
        ext r c
        change MvPolynomial.eval (fun rc => M rc.1 rc.2) (MvPolynomial.X (r, c)) = _
        exact MvPolynomial.eval_X (r, c)
      rwa [h1] at h0
    let g : GL (Fin n) K := Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr hdet)
    refine ⟨g, fun v hv t ht => ?_⟩
    have htle : ∀ i, t i < n + 1 := fun i => by
      have := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let tfin : T := ⟨fun i => ⟨t i, htle i⟩, ht⟩
    have hvt := hM (some (⟨v, hv⟩, tfin)) (Finset.mem_univ _)
    dsimp only [f] at hvt
    rw [eval_ptolemyPoly] at hvt
    have hcons : (fun i => (Fin.cons (α := fun _ => GL (Fin n) K) g v i).val) =
        Fin.cons M (fun i => (v i).val) := by
      ext i r c
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rwa [hcons]

end PtolemyAndCGen

/-! ## 3. Plücker identity, GTZ `J_3^n`, Lemmas 5.2 & 5.3, and `gtzMap` -/

section GTZCocycle

/-- Cyclic shift moving index `a` up to `b` (`a ≤ b`), shifting indices in `(a, b]` down by `1`
and fixing all other indices. -/
def moveTo {n : ℕ} (a b : Fin n) (hab : a ≤ b) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n =>
      if i < a then i
      else if i = a then b
      else if i ≤ b then ⟨i.val - 1, by have := i.isLt; omega⟩
      else i)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j hij
      dsimp only at hij
      have hab' : a.val ≤ b.val := hab
      have hval := congrArg Fin.val hij
      apply Fin.ext
      split_ifs at hval <;>
        simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;>
        omega, rfl⟩)

lemma moveTo_sign {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    (Equiv.Perm.sign (moveTo a b hab) : ℤ) = (-1 : ℤ) ^ (b.val - a.val) := by
  have hgen : ∀ (d : ℕ) (a : Fin n) (hab : a ≤ b), b.val - a.val = d →
      (Equiv.Perm.sign (moveTo a b hab) : ℤ) = (-1 : ℤ) ^ d := by
    intro d
    induction d with
    | zero =>
      intro a hab ha
      have ha_eq : a = b := Fin.ext (by have : a.val ≤ b.val := hab; omega)
      subst ha_eq
      have hone : moveTo a a le_rfl = 1 := by
        ext i
        change (if i < a then i else if i = a then a else if i ≤ a then ⟨i.val - 1, _⟩ else i).val = i.val
        split_ifs with h1 h2 h3
        · rfl
        · rw [h2]
        · exfalso; exact h2 (le_antisymm h3 (not_lt.mp h1))
        · rfl
      rw [hone, map_one]; simp
    | succ d ih =>
      intro a hab ha
      have ha_lt : a.val < b.val := by omega
      let a' : Fin n := ⟨a.val + 1, by have := b.isLt; omega⟩
      have ha'b : a' ≤ b := by change a.val + 1 ≤ b.val; omega
      have hne : a ≠ a' := by intro h; have := congrArg Fin.val h; dsimp [a'] at this; omega
      have hcomp : moveTo a b hab = moveTo a' b ha'b * Equiv.swap a a' := by
        ext i
        change (moveTo a b hab i).val = (moveTo a' b ha'b (Equiv.swap a a' i)).val
        by_cases hi1 : i = a
        · subst hi1
          rw [Equiv.swap_apply_left]
          simp only [moveTo, Equiv.ofBijective_apply, lt_irrefl, ↓reduceIte]
        · by_cases hi2 : i = a'
          · subst hi2
            rw [Equiv.swap_apply_right]
            have h1 : ¬ a' < a := by change ¬ a.val + 1 < a.val; omega
            have h2 : a' ≠ a := hne.symm
            have h3 : a' ≤ b := ha'b
            have h4 : a < a' := by change a.val < a.val + 1; omega
            simp only [moveTo, Equiv.ofBijective_apply, h1, h2, h3, h4, ↓reduceIte]
            dsimp [a']
          · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
            by_cases hlt : i < a
            · have hlt' : i < a' := lt_trans hlt (by change a.val < a.val + 1; omega)
              simp only [moveTo, Equiv.ofBijective_apply, hlt, hlt', ↓reduceIte]
            · have hgt' : ¬ i < a' := by
                intro h
                have : i.val < a.val + 1 := h; have : ¬ i.val < a.val := hlt
                exact hi1 (Fin.ext (by omega))
              simp only [moveTo, Equiv.ofBijective_apply, hlt, hi1, hgt', hi2, ↓reduceIte]
      rw [hcomp, map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Units.val_neg, Units.val_one,
        ih a' ha'b (by dsimp [a']; omega), pow_succ]
  exact hgen (b.val - a.val) a hab rfl

/-- Stack `n - 2` frozen rows `F` followed by two rows `v, w` into an `n × n` matrix. -/
def stackTwo {R : Type*} {n : ℕ} (_hn : 2 ≤ n)
    (F : Fin (n - 2) → (Fin n → R)) (v w : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun r =>
    if h1 : r.val < n - 2 then F ⟨r.val, h1⟩
    else if r.val = n - 2 then v
    else w

/-- 2-vector Plücker 3-term identity for `D(v, w) = det(stackTwo F v w)`. -/
lemma plucker_two_rows {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (F : Fin (n - 2) → (Fin n → K)) (v₀ v₁ v₂ v₃ : Fin n → K) :
    let D := fun v w => (stackTwo hn F v w).det
    D v₀ v₃ * D v₁ v₂ + D v₀ v₁ * D v₂ v₃ = D v₀ v₂ * D v₁ v₃ := by
  classical
  intro D
  let rA : Fin n := ⟨n - 2, by omega⟩
  let rB : Fin n := ⟨n - 1, by omega⟩
  have hrAB : rA ≠ rB := by intro h; have := congrArg Fin.val h; dsimp [rA, rB] at this; omega
  have hupdA : ∀ v w v', (stackTwo hn F v w).updateRow rA v' = stackTwo hn F v' w := by
    intro v w v'
    ext r c
    by_cases hr : r = rA
    · subst hr
      simp [Matrix.updateRow_self, stackTwo, rA]
    · rw [Matrix.updateRow_ne hr]
      simp only [stackTwo]
      split_ifs with h1 h2
      · rfl
      · exfalso; exact hr (Fin.ext h2)
      · rfl
  have hupdB : ∀ v w w', (stackTwo hn F v w).updateRow rB w' = stackTwo hn F v w' := by
    intro v w w'
    ext r c
    by_cases hr : r = rB
    · subst hr
      rw [Matrix.updateRow_self]
      have h1 : ¬ (n - 1) < n - 2 := by omega
      have h2 : ¬ (n - 1) = n - 2 := by omega
      simp [stackTwo, rB, h1, h2]
    · rw [Matrix.updateRow_ne hr]
      simp only [stackTwo]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exfalso; have := r.isLt; exact hr (Fin.ext (by dsimp [rB]; omega))
  -- Case 1: F is linearly dependent
  by_cases hli : LinearIndependent K F
  · -- Case 2: F is linearly independent; extend W = span F by a 2-dim complement U
    let W : Submodule K (Fin n → K) := Submodule.span K (Set.range F)
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    have hfinW : Module.finrank K W = n - 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hfinU : Module.finrank K U = 2 := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hWU
      rw [Module.finrank_fin_fun, hfinW] at hadd
      omega
    let bU : Module.Basis (Fin 2) K U := Module.finBasisOfFinrankEq K U hfinU
    let u₀ : Fin n → K := (bU 0).1
    let u₁ : Fin n → K := (bU 1).1
    -- D vanishes if either argument lies in W
    have hD_W_left : ∀ w ∈ W, ∀ y, D w y = 0 := by
      intro w hw y
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, rfl⟩
        apply Matrix.det_zero_of_row_eq (i := ⟨k.val, by have := k.isLt; omega⟩) (j := rA)
        · intro h; have h' := congrArg Fin.val h; change k.val = n - 2 at h'; have := k.isLt; omega
        · ext c
          simp only [stackTwo, rA, k.isLt, ↓reduceDIte, lt_irrefl, ↓reduceIte]
      · dsimp only [D]
        exact Matrix.det_eq_zero_of_row_eq_zero rA (fun c => by simp [stackTwo, rA])
      · intro a b _ _ ha hb
        dsimp only [D] at ha hb ⊢
        rw [← hupdA 0 y (a + b), Matrix.det_updateRow_add, hupdA, hupdA, ha, hb, add_zero]
      · intro c a _ ha
        dsimp only [D] at ha ⊢
        rw [← hupdA 0 y (c • a), Matrix.det_updateRow_smul, hupdA, ha, mul_zero]
    have hD_W_right : ∀ x, ∀ w ∈ W, D x w = 0 := by
      intro x w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, rfl⟩
        apply Matrix.det_zero_of_row_eq (i := ⟨k.val, by have := k.isLt; omega⟩) (j := rB)
        · intro h; have h' := congrArg Fin.val h; change k.val = n - 1 at h'; have := k.isLt; omega
        · ext c
          have h1 : ¬ (n - 1) < n - 2 := by omega
          have h2 : ¬ (n - 1) = n - 2 := by omega
          simp only [stackTwo, rB, k.isLt, ↓reduceDIte, h1, h2, ↓reduceIte]
      · dsimp only [D]
        have h1 : ¬ (n - 1) < n - 2 := by omega
        have h2 : ¬ (n - 1) = n - 2 := by omega
        exact Matrix.det_eq_zero_of_row_eq_zero rB (fun c => by simp [stackTwo, rB, h1, h2])
      · intro a b _ _ ha hb
        dsimp only [D] at ha hb ⊢
        rw [← hupdB x 0 (a + b), Matrix.det_updateRow_add, hupdB, hupdB, ha, hb, add_zero]
      · intro c a _ ha
        dsimp only [D] at ha ⊢
        rw [← hupdB x 0 (c • a), Matrix.det_updateRow_smul, hupdB, ha, mul_zero]
    have hD_add_left : ∀ a b y, D (a + b) y = D a y + D b y := fun a b y => by
      dsimp only [D]; rw [← hupdA 0 y (a + b), Matrix.det_updateRow_add, hupdA, hupdA]
    have hD_smul_left : ∀ c a y, D (c • a) y = c * D a y := fun c a y => by
      dsimp only [D]; rw [← hupdA 0 y (c • a), Matrix.det_updateRow_smul, hupdA]
    have hD_add_right : ∀ x a b, D x (a + b) = D x a + D x b := fun x a b => by
      dsimp only [D]; rw [← hupdB x 0 (a + b), Matrix.det_updateRow_add, hupdB, hupdB]
    have hD_smul_right : ∀ x c a, D x (c • a) = c * D x a := fun x c a => by
      dsimp only [D]; rw [← hupdB x 0 (c • a), Matrix.det_updateRow_smul, hupdB]
    have hD_self : ∀ x, D x x = 0 := fun x => by
      apply Matrix.det_zero_of_row_eq hrAB
      ext c
      have h1 : ¬ (n - 1) < n - 2 := by omega
      have h2 : ¬ (n - 1) = n - 2 := by omega
      simp [stackTwo, rA, rB, h1, h2]
    have hD_swap : ∀ x y, D y x = -D x y := fun x y => by
      have h0 : D (x + y) (x + y) = 0 := hD_self (x + y)
      rw [hD_add_left, hD_add_right, hD_add_right, hD_self, hD_self, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    -- Project every vector onto U and expand in bU
    have hdecomp : ∀ x : Fin n → K, ∃ (w : Fin n → K) (_ : w ∈ W) (c₀ c₁ : K),
        x = w + c₀ • u₀ + c₁ • u₁ := by
      intro x
      have hx : x ∈ W ⊔ U := by rw [hWU.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨w, hw, u, hu, rfl⟩
      have hu_eq : (⟨u, hu⟩ : U) = bU.repr ⟨u, hu⟩ 0 • bU 0 + bU.repr ⟨u, hu⟩ 1 • bU 1 := by
        conv_lhs => rw [← bU.sum_repr ⟨u, hu⟩]
        rw [Fin.sum_univ_two]
      have hu_val : u = bU.repr ⟨u, hu⟩ 0 • u₀ + bU.repr ⟨u, hu⟩ 1 • u₁ :=
        congrArg Subtype.val hu_eq
      exact ⟨w, hw, bU.repr ⟨u, hu⟩ 0, bU.repr ⟨u, hu⟩ 1, by
        calc w + u = w + (bU.repr ⟨u, hu⟩ 0 • u₀ + bU.repr ⟨u, hu⟩ 1 • u₁) :=
              congrArg (w + ·) hu_val
          _ = w + bU.repr ⟨u, hu⟩ 0 • u₀ + bU.repr ⟨u, hu⟩ 1 • u₁ := (add_assoc _ _ _).symm⟩
    have hD_eval : ∀ (x y : Fin n → K) (wx wy : Fin n → K) (_ : wx ∈ W) (_ : wy ∈ W)
        (a₀ a₁ b₀ b₁ : K),
        x = wx + a₀ • u₀ + a₁ • u₁ → y = wy + b₀ • u₀ + b₁ • u₁ →
        D x y = (a₀ * b₁ - a₁ * b₀) * D u₀ u₁ := by
      intro x y wx wy hwx hwy a₀ a₁ b₀ b₁ hx hy
      rw [hx, hy]
      simp only [hD_add_left, hD_add_right, hD_smul_left, hD_smul_right,
        hD_W_left wx hwx, hD_W_right _ wy hwy, hD_self, hD_swap u₀ u₁]
      ring
    obtain ⟨w₀, hw₀, a₀, b₀, hv₀⟩ := hdecomp v₀
    obtain ⟨w₁, hw₁, a₁, b₁, hv₁⟩ := hdecomp v₁
    obtain ⟨w₂, hw₂, a₂, b₂, hv₂⟩ := hdecomp v₂
    obtain ⟨w₃, hw₃, a₃, b₃, hv₃⟩ := hdecomp v₃
    rw [hD_eval v₀ v₃ w₀ w₃ hw₀ hw₃ a₀ b₀ a₃ b₃ hv₀ hv₃,
        hD_eval v₁ v₂ w₁ w₂ hw₁ hw₂ a₁ b₁ a₂ b₂ hv₁ hv₂,
        hD_eval v₀ v₁ w₀ w₁ hw₀ hw₁ a₀ b₀ a₁ b₁ hv₀ hv₁,
        hD_eval v₂ v₃ w₂ w₃ hw₂ hw₃ a₂ b₂ a₃ b₃ hv₂ hv₃,
        hD_eval v₀ v₂ w₀ w₂ hw₀ hw₂ a₀ b₀ a₂ b₂ hv₀ hv₂,
        hD_eval v₁ v₃ w₁ w₃ hw₁ hw₃ a₁ b₁ a₃ b₃ hv₁ hv₃]
    ring
  · -- Case 1: F is linearly dependent -> every D v w = 0
    have hzero : ∀ v w, D v w = 0 := by
      intro v w
      by_contra hne
      have hli_all : LinearIndependent K (stackTwo hn F v w) :=
        Matrix.linearIndependent_rows_of_det_ne_zero hne
      apply hli
      let emb : Fin (n - 2) ↪ Fin n := ⟨fun k => ⟨k.val, by have := k.isLt; omega⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hcomp : stackTwo hn F v w ∘ emb = F := by
        ext k c
        change stackTwo hn F v w ⟨k.val, by have := k.isLt; omega⟩ c = F k c
        simp [stackTwo, k.isLt]
      rw [← hcomp]
      exact hli_all.comp emb emb.injective
    simp [hzero]

/-- Unit multi-index `e_i : Fin (k + 1) → ℕ`. -/
def unitIdx {k : ℕ} (i : Fin (k + 1)) : Fin (k + 1) → ℕ :=
  fun j => if j = i then 1 else 0

lemma sum_unitIdx {k : ℕ} (i : Fin (k + 1)) : ∑ j : Fin (k + 1), unitIdx i j = 1 := by
  simp [unitIdx]

lemma sum_add_two_unitIdx {k n : ℕ} (α : Fin (k + 1) → ℕ) (hα : ∑ m, α m + 2 = n)
    (i j : Fin (k + 1)) :
    ∑ m : Fin (k + 1), (α m + unitIdx i m + unitIdx j m) = n := by
  simp only [Finset.sum_add_distrib, sum_unitIdx]
  omega

/-- All-rank Ptolemy 3-term relation for `rowPtolemyDet` on any 4 strictly increasing
vertex indices `u : Fin 4 → Fin (k + 1)`:
`c_{α+e_{u 0}+e_{u 3}} c_{α+e_{u 1}+e_{u 2}} + c_{α+e_{u 0}+e_{u 1}} c_{α+e_{u 2}+e_{u 3}} = c_{α+e_{u 0}+e_{u 2}} c_{α+e_{u 1}+e_{u 3}}`. -/
lemma rowPtolemyDet_plucker {K : Type*} [Field K] {k n : ℕ} (hn : 2 ≤ n)
    (g : Fin (k + 1) → Matrix (Fin n) (Fin n) K)
    (α : Fin (k + 1) → ℕ) (hα : ∑ m, α m + 2 = n)
    (u : Fin 4 → Fin (k + 1)) (hu : StrictMono u) :
    let c (i j : Fin 4) : K :=
      rowPtolemyDet g (fun m => α m + unitIdx (u i) m + unitIdx (u j) m)
        (sum_add_two_unitIdx α hα (u i) (u j))
    c 0 3 * c 1 2 + c 0 1 * c 2 3 = c 0 2 * c 1 3 := by
  intro c
  have hα_sum : ∑ m : Fin (k + 1), α m = n - 2 := by omega
  let eα := sigmaFinEquiv α hα_sum
  let F : Fin (n - 2) → (Fin n → K) := fun r =>
    let p := eα.symm r
    g p.1 ⟨p.2.val, by have := fin_lt_of_sum_eq hα_sum p.1 p.2; omega⟩
  have hα_lt : ∀ i : Fin (k + 1), α i < n := fun i => by
    have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let v : Fin (k + 1) → (Fin n → K) := fun i => g i ⟨α i, hα_lt i⟩
  let D : (Fin n → K) → (Fin n → K) → K := fun x y => (stackTwo hn F x y).det
  have hrel : ∀ (i j : Fin (k + 1)), i < j →
      rowPtolemyDet g (fun m => α m + unitIdx i m + unitIdx j m) (sum_add_two_unitIdx α hα i j) =
        ((-1 : ℤ) ^ (prefixSum α i + α i + (prefixSum α j + α j)) : K) * D (v i) (v j) := by
    intro i j hij
    let t : Fin (k + 1) → ℕ := fun m => α m + unitIdx i m + unitIdx j m
    have ht : ∑ m, t m = n := sum_add_two_unitIdx α hα i j
    let et := sigmaFinEquiv t ht
    have hpos_i_lt : prefixSum α i + α i < n - 1 := by
      have hle := prefixSum_add_le_prefixSum α hij
      have hlt_j : prefixSum α j + α j ≤ n - 2 := by
        have hnot : j ∉ Finset.univ.filter (· < j) := by simp
        calc prefixSum α j + α j
            = ∑ m ∈ insert j (Finset.univ.filter (· < j)), α m := by
              rw [Finset.sum_insert hnot, prefixSum, add_comm]
          _ ≤ ∑ m : Fin (k + 1), α m := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = n - 2 := hα_sum
      omega
    have hpos_j_lt : prefixSum α j + α j + 1 < n := by
      have hnot : j ∉ Finset.univ.filter (· < j) := by simp
      have hlt_j : prefixSum α j + α j ≤ n - 2 := by
        calc prefixSum α j + α j
            = ∑ m ∈ insert j (Finset.univ.filter (· < j)), α m := by
              rw [Finset.sum_insert hnot, prefixSum, add_comm]
          _ ≤ ∑ m : Fin (k + 1), α m := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = n - 2 := hα_sum
      omega
    let posJ : Fin n := ⟨prefixSum α j + α j + 1, hpos_j_lt⟩
    let lastN : Fin n := ⟨n - 1, by omega⟩
    let posI : Fin n := ⟨prefixSum α i + α i, by omega⟩
    let penultN : Fin n := ⟨n - 2, by omega⟩
    have hposJ_le : posJ ≤ lastN := by change prefixSum α j + α j + 1 ≤ n - 1; omega
    have hposI_le : posI ≤ penultN := by change prefixSum α i + α i ≤ n - 2; omega
    let σ₁ : Equiv.Perm (Fin n) := moveTo posJ lastN hposJ_le
    let σ₂ : Equiv.Perm (Fin n) := moveTo posI penultN hposI_le
    let σ : Equiv.Perm (Fin n) := σ₁.trans σ₂
    have hsign : (Equiv.Perm.sign σ : ℤ) =
        (-1 : ℤ) ^ (prefixSum α i + α i + (prefixSum α j + α j)) := by
      have hmul : σ = σ₂ * σ₁ := rfl
      rw [hmul, map_mul, Units.val_mul, moveTo_sign, moveTo_sign]
      change (-1 : ℤ) ^ (n - 2 - (prefixSum α i + α i)) *
          (-1 : ℤ) ^ (n - 1 - (prefixSum α j + α j + 1)) = _
      rw [← pow_add]
      have hpar : (n - 2 - (prefixSum α i + α i)) + (n - 1 - (prefixSum α j + α j + 1)) +
          (prefixSum α i + α i + (prefixSum α j + α j)) = 2 * (n - 2) := by omega
      have h2 : (-1 : ℤ) ^ (2 * (n - 2)) = 1 := by
        rw [pow_mul]; norm_num
      have hinv : (-1 : ℤ) ^ ((n - 2 - (prefixSum α i + α i)) + (n - 1 - (prefixSum α j + α j + 1))) *
          (-1 : ℤ) ^ (prefixSum α i + α i + (prefixSum α j + α j)) = 1 := by
        rw [← pow_add, hpar, h2]
      have hsq : ((-1 : ℤ) ^ (prefixSum α i + α i + (prefixSum α j + α j))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc (-1 : ℤ) ^ ((n - 2 - (prefixSum α i + α i)) + (n - 1 - (prefixSum α j + α j + 1)))
          = (-1 : ℤ) ^ ((n - 2 - (prefixSum α i + α i)) + (n - 1 - (prefixSum α j + α j + 1))) *
              ((-1 : ℤ) ^ (prefixSum α i + α i + (prefixSum α j + α j)) *
               (-1 : ℤ) ^ (prefixSum α i + α i + (prefixSum α j + α j))) := by
            rw [← sq, hsq, mul_one]
        _ = ((-1 : ℤ) ^ ((n - 2 - (prefixSum α i + α i)) + (n - 1 - (prefixSum α j + α j + 1))) *
              (-1 : ℤ) ^ (prefixSum α i + α i + (prefixSum α j + α j))) *
              (-1 : ℤ) ^ (prefixSum α i + α i + (prefixSum α j + α j)) := by ring
        _ = (-1 : ℤ) ^ (prefixSum α i + α i + (prefixSum α j + α j)) := by rw [hinv, one_mul]
    have hpre_of : ∀ m : Fin (k + 1),
        prefixSum t m = prefixSum α m + (if i < m then 1 else 0) + (if j < m then 1 else 0) := by
      intro m
      unfold prefixSum
      have hsum : (∑ q ∈ Finset.univ.filter (· < m), t q) =
          (∑ q ∈ Finset.univ.filter (· < m), α q) +
          (∑ q ∈ Finset.univ.filter (· < m), unitIdx i q) +
          (∑ q ∈ Finset.univ.filter (· < m), unitIdx j q) := by
        simp only [t, Finset.sum_add_distrib]
      rw [hsum]
      have hi_sum : (∑ q ∈ Finset.univ.filter (· < m), unitIdx i q) = if i < m then 1 else 0 := by
        split_ifs with h
        · rw [Finset.sum_eq_single i]
          · simp [unitIdx]
          · intro q _ hqi; simp [unitIdx, hqi]
          · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hmem
        · refine Finset.sum_eq_zero fun q hq => ?_
          have hqm : q < m := (Finset.mem_filter.mp hq).2
          simp [unitIdx, show q ≠ i from fun e => h (e ▸ hqm)]
      have hj_sum : (∑ q ∈ Finset.univ.filter (· < m), unitIdx j q) = if j < m then 1 else 0 := by
        split_ifs with h
        · rw [Finset.sum_eq_single j]
          · simp [unitIdx]
          · intro q _ hqj; simp [unitIdx, hqj]
          · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩) hmem
        · refine Finset.sum_eq_zero fun q hq => ?_
          have hqm : q < m := (Finset.mem_filter.mp hq).2
          simp [unitIdx, show q ≠ j from fun e => h (e ▸ hqm)]
      rw [hi_sum, hj_sum]
    have hsub : rowPtolemyMatrix g t ht = (stackTwo hn F (v i) (v j)).submatrix σ id := by
      ext r col
      change rowPtolemyMatrix g t ht r col = stackTwo hn F (v i) (v j) (σ r) col
      set p := et.symm r
      have hp : et p = r := et.apply_symm_apply r
      rw [rowPtolemyMatrix_apply_of_symm g t ht r col p rfl]
      have hrval : r.val = prefixSum t p.1 + p.2.val := by
        rw [← hp]; rfl
      rw [hpre_of p.1] at hrval
      have hpos_le_ij : prefixSum α i + α i ≤ prefixSum α j := prefixSum_add_le_prefixSum α hij
      by_cases hpi : p.1 = i ∧ p.2.val = α i
      · rcases hpi with ⟨h1, h2⟩
        have hlt_ij : ¬ i < i := lt_irrefl _
        have hlt_ji : ¬ j < i := not_lt.mpr (le_of_lt hij)
        simp only [h1, h2, hlt_ij, hlt_ji, ↓reduceIte, add_zero] at hrval
        have hr_eq : r = posI := Fin.ext (by dsimp [posI]; omega)
        have hlt_rJ : r < posJ := by change r.val < prefixSum α j + α j + 1; omega
        have hσ1 : σ₁ r = r := by
          simp only [σ₁, moveTo, Equiv.ofBijective_apply, hlt_rJ, ↓reduceIte]
        have hσ : σ r = penultN := by
          change σ₂ (σ₁ r) = penultN
          rw [hσ1, hr_eq]
          simp only [σ₂, moveTo, Equiv.ofBijective_apply, lt_irrefl, ↓reduceIte]
        rw [hσ]
        simp only [stackTwo, penultN, lt_irrefl, ↓reduceDIte, ↓reduceIte, v]
        have hfin : (⟨p.2.val, fin_lt_of_sum_eq ht p.1 p.2⟩ : Fin n) = ⟨α i, hα_lt i⟩ := Fin.ext h2
        rw [hfin]
        exact congrArg (fun m => g m ⟨α i, hα_lt i⟩ col) h1
      · by_cases hpj : p.1 = j ∧ p.2.val = α j
        · rcases hpj with ⟨h1, h2⟩
          have hlt_jj : ¬ j < j := lt_irrefl _
          simp only [h1, h2, hij, hlt_jj, ↓reduceIte, add_zero] at hrval
          have hr_eq : r = posJ := Fin.ext (by dsimp [posJ]; omega)
          have hσ1 : σ₁ r = lastN := by
            rw [hr_eq]
            simp only [σ₁, moveTo, Equiv.ofBijective_apply, lt_irrefl, ↓reduceIte]
          have hσ : σ r = lastN := by
            change σ₂ (σ₁ r) = lastN
            rw [hσ1]
            have h1' : ¬ lastN < posI := by change ¬ n - 1 < prefixSum α i + α i; omega
            have h2' : lastN ≠ posI := by intro h; have := congrArg Fin.val h; dsimp [lastN, posI] at this; omega
            have h3' : ¬ lastN ≤ penultN := by change ¬ n - 1 ≤ n - 2; omega
            simp only [σ₂, moveTo, Equiv.ofBijective_apply, h1', h2', h3', ↓reduceIte]
          rw [hσ]
          have h1' : ¬ (n - 1) < n - 2 := by omega
          have h2' : ¬ (n - 1) = n - 2 := by omega
          simp only [stackTwo, lastN, h1', h2', ↓reduceDIte, ↓reduceIte, v]
          have hfin : (⟨p.2.val, fin_lt_of_sum_eq ht p.1 p.2⟩ : Fin n) = ⟨α j, hα_lt j⟩ := Fin.ext h2
          rw [hfin]
          exact congrArg (fun m => g m ⟨α j, hα_lt j⟩ col) h1
        · have hp2_lt : p.2.val < α p.1 := by
            have hlt : p.2.val < t p.1 := p.2.isLt
            dsimp only [t, unitIdx] at hlt
            by_cases h1 : p.1 = i
            · have hne_ij : i ≠ j := ne_of_lt hij
              simp only [h1, hne_ij, ↓reduceIte, add_zero] at hlt
              have hne : p.2.val ≠ α i := fun e => hpi ⟨h1, e⟩
              have ha := congrArg α h1
              omega
            · by_cases h2 : p.1 = j
              · have hne_ji : j ≠ i := (ne_of_lt hij).symm
                simp only [h2, hne_ji, ↓reduceIte, add_zero] at hlt
                have hne : p.2.val ≠ α j := fun e => hpj ⟨h2, e⟩
                have ha := congrArg α h2
                omega
              · simp only [h1, h2, ↓reduceIte, add_zero] at hlt
                exact hlt
          let p' : Σ m : Fin (k + 1), Fin (α m) := ⟨p.1, ⟨p.2.val, hp2_lt⟩⟩
          let q : Fin (n - 2) := eα p'
          have hqval : q.val = prefixSum α p.1 + p.2.val := rfl
          have hqlt : q.val < n - 2 := q.isLt
          have hσ_val : (σ r).val = q.val := by
            by_cases hle1 : p.1 ≤ i
            · have hni : ¬ i < p.1 := not_lt.mpr hle1
              have hnj : ¬ j < p.1 := not_lt.mpr (le_trans hle1 (le_of_lt hij))
              simp only [hni, hnj, ↓reduceIte, add_zero] at hrval
              have hlt_rI : r < posI := by
                change r.val < prefixSum α i + α i
                rcases lt_or_eq_of_le hle1 with hlt | heq
                · have := prefixSum_add_le_prefixSum α hlt; omega
                · have h1 := congrArg (prefixSum α) heq
                  have h2 := congrArg α heq
                  omega
              have hlt_rJ : r < posJ := lt_trans hlt_rI (by change prefixSum α i + α i < prefixSum α j + α j + 1; omega)
              have hσ1 : σ₁ r = r := by simp only [σ₁, moveTo, Equiv.ofBijective_apply, hlt_rJ, ↓reduceIte]
              have hσ2 : σ₂ r = r := by simp only [σ₂, moveTo, Equiv.ofBijective_apply, hlt_rI, ↓reduceIte]
              change (σ₂ (σ₁ r)).val = q.val
              rw [hσ1, hσ2]; omega
            · push Not at hle1
              by_cases hle2 : p.1 ≤ j
              · have hnj : ¬ j < p.1 := not_lt.mpr hle2
                simp only [hle1, hnj, ↓reduceIte, add_zero] at hrval
                have hgt_rI : posI < r := by
                  change prefixSum α i + α i < r.val
                  have := prefixSum_add_le_prefixSum α hle1; omega
                have hlt_rJ : r < posJ := by
                  change r.val < prefixSum α j + α j + 1
                  rcases lt_or_eq_of_le hle2 with hlt | heq
                  · have := prefixSum_add_le_prefixSum α hlt; omega
                  · have h1 := congrArg (prefixSum α) heq
                    have h2 := congrArg α heq
                    omega
                have hσ1 : σ₁ r = r := by simp only [σ₁, moveTo, Equiv.ofBijective_apply, hlt_rJ, ↓reduceIte]
                have h1' : ¬ r < posI := not_lt.mpr (le_of_lt hgt_rI)
                have h2' : r ≠ posI := (ne_of_lt hgt_rI).symm
                have h3' : r ≤ penultN := by change r.val ≤ n - 2; omega
                have hσ2 : (σ₂ r).val = r.val - 1 := by
                  simp only [σ₂, moveTo, Equiv.ofBijective_apply, h1', h2', h3', ↓reduceIte]
                change (σ₂ (σ₁ r)).val = q.val
                rw [hσ1, hσ2]; omega
              · push Not at hle2
                simp only [hle1, hle2, ↓reduceIte] at hrval
                have hgt_rJ : posJ < r := by
                  change prefixSum α j + α j + 1 < r.val
                  have := prefixSum_add_le_prefixSum α hle2; omega
                have h1' : ¬ r < posJ := not_lt.mpr (le_of_lt hgt_rJ)
                have h2' : r ≠ posJ := (ne_of_lt hgt_rJ).symm
                have h3' : r ≤ lastN := by change r.val ≤ n - 1; have := r.isLt; omega
                have hσ1_val : (σ₁ r).val = r.val - 1 := by
                  simp only [σ₁, moveTo, Equiv.ofBijective_apply, h1', h2', h3', ↓reduceIte]
                have hgt_s1I : posI < σ₁ r := by
                  change prefixSum α i + α i < (σ₁ r).val
                  have := prefixSum_add_le_prefixSum α hle1; omega
                have h4' : ¬ σ₁ r < posI := not_lt.mpr (le_of_lt hgt_s1I)
                have h5' : σ₁ r ≠ posI := (ne_of_lt hgt_s1I).symm
                have h6' : σ₁ r ≤ penultN := by change (σ₁ r).val ≤ n - 2; omega
                have hσ2_val : (σ₂ (σ₁ r)).val = (σ₁ r).val - 1 := by
                  simp only [σ₂, moveTo, Equiv.ofBijective_apply, h4', h5', h6', ↓reduceIte]
                change (σ₂ (σ₁ r)).val = q.val
                rw [hσ2_val, hσ1_val]; omega
          have hσ_lt : (σ r).val < n - 2 := by omega
          simp only [stackTwo, hσ_lt, ↓reduceDIte]
          have hfin_eq : (⟨(σ r).val, hσ_lt⟩ : Fin (n - 2)) = q := Fin.ext hσ_val
          rw [hfin_eq]
          have hF : ∀ (r' : Fin (n - 2)) (x : Σ m : Fin (k + 1), Fin (α m)), eα.symm r' = x →
              F r' col = g x.1 ⟨x.2.val, by have := fin_lt_of_sum_eq hα_sum x.1 x.2; omega⟩ col := by
            intro r' x hx
            dsimp only [F]
            cases hx
            rfl
          exact (hF q p' (eα.symm_apply_apply p')).symm
    change (rowPtolemyMatrix g t ht).det = _
    rw [hsub, Matrix.det_permute, hsign]
    push_cast
    rfl
  have h03 := hrel (u 0) (u 3) (hu (by decide))
  have h12 := hrel (u 1) (u 2) (hu (by decide))
  have h01 := hrel (u 0) (u 1) (hu (by decide))
  have h23 := hrel (u 2) (u 3) (hu (by decide))
  have h02 := hrel (u 0) (u 2) (hu (by decide))
  have h13 := hrel (u 1) (u 3) (hu (by decide))
  dsimp only [c]
  rw [h03, h12, h01, h23, h02, h13]
  have hpl := plucker_two_rows hn F (v (u 0)) (v (u 1)) (v (u 2)) (v (u 3))
  set s0 := prefixSum α (u 0) + α (u 0)
  set s1 := prefixSum α (u 1) + α (u 1)
  set s2 := prefixSum α (u 2) + α (u 2)
  set s3 := prefixSum α (u 3) + α (u 3)
  have hpow : ∀ a b : ℕ, ((-1 : K) ^ a) * ((-1 : K) ^ b) = (-1 : K) ^ (a + b) := fun a b =>
    (pow_add (-1 : K) a b).symm
  have he1 : s0 + s3 + (s1 + s2) = s0 + s1 + s2 + s3 := by omega
  have he2 : s0 + s1 + (s2 + s3) = s0 + s1 + s2 + s3 := by omega
  have he3 : s0 + s2 + (s1 + s3) = s0 + s1 + s2 + s3 := by omega
  push_cast
  calc (-1 : K) ^ (s0 + s3) * D (v (u 0)) (v (u 3)) * ((-1 : K) ^ (s1 + s2) * D (v (u 1)) (v (u 2))) +
        (-1 : K) ^ (s0 + s1) * D (v (u 0)) (v (u 1)) * ((-1 : K) ^ (s2 + s3) * D (v (u 2)) (v (u 3)))
      = ((-1 : K) ^ (s0 + s3) * (-1 : K) ^ (s1 + s2)) * (D (v (u 0)) (v (u 3)) * D (v (u 1)) (v (u 2))) +
        ((-1 : K) ^ (s0 + s1) * (-1 : K) ^ (s2 + s3)) * (D (v (u 0)) (v (u 1)) * D (v (u 2)) (v (u 3))) := by ring
    _ = (-1 : K) ^ (s0 + s1 + s2 + s3) *
          (D (v (u 0)) (v (u 3)) * D (v (u 1)) (v (u 2)) + D (v (u 0)) (v (u 1)) * D (v (u 2)) (v (u 3))) := by
        rw [hpow, hpow, he1, he2]; ring
    _ = (-1 : K) ^ (s0 + s1 + s2 + s3) * (D (v (u 0)) (v (u 2)) * D (v (u 1)) (v (u 3))) := by rw [hpl]
    _ = ((-1 : K) ^ (s0 + s2) * (-1 : K) ^ (s1 + s3)) * (D (v (u 0)) (v (u 2)) * D (v (u 1)) (v (u 3))) := by
        rw [hpow, he3]
    _ = (-1 : K) ^ (s0 + s2) * D (v (u 0)) (v (u 2)) * ((-1 : K) ^ (s1 + s3) * D (v (u 1)) (v (u 3))) := by ring

/-! ### Abstract Ptolemy cross-ratio, five-term, and wedge identities -/

/-- Construct a `Punc K` from 6 nonzero Ptolemy coordinates satisfying the Plücker relation
`c03 * c12 + c01 * c23 = c02 * c13`. -/
def ptolemyCrossRatio {K : Type*} [Field K]
    (c01 c02 c03 c12 c13 c23 : K)
    (h01 : c01 ≠ 0) (h02 : c02 ≠ 0) (h03 : c03 ≠ 0)
    (h12 : c12 ≠ 0) (h13 : c13 ≠ 0) (h23 : c23 ≠ 0)
    (hpl : c03 * c12 + c01 * c23 = c02 * c13) : Punc K :=
  ⟨(c03 * c12) / (c02 * c13),
    div_ne_zero (mul_ne_zero h03 h12) (mul_ne_zero h02 h13),
    fun h => by
      have heq := (div_eq_one_iff_eq (mul_ne_zero h02 h13)).mp h
      have h0 : c01 * c23 = 0 := by linear_combination hpl - heq
      exact mul_ne_zero h01 h23 h0⟩

lemma ptolemyCrossRatio_one_sub {K : Type*} [Field K]
    (c01 c02 c03 c12 c13 c23 : K)
    (h01 : c01 ≠ 0) (h02 : c02 ≠ 0) (h03 : c03 ≠ 0)
    (h12 : c12 ≠ 0) (h13 : c13 ≠ 0) (h23 : c23 ≠ 0)
    (hpl : c03 * c12 + c01 * c23 = c02 * c13) :
    1 - (ptolemyCrossRatio c01 c02 c03 c12 c13 c23 h01 h02 h03 h12 h13 h23 hpl).1 =
      (c01 * c23) / (c02 * c13) := by
  change 1 - (c03 * c12) / (c02 * c13) = (c01 * c23) / (c02 * c13)
  field_simp [h02, h13]
  linear_combination -hpl

/-- Generic 5-term check: if `z₀..z₄ : Punc K` satisfy `z₂ = z₁ / z₀`,
`z₄ = (1 - z₀) / (1 - z₁)`, and `z₃ = (1 - z₀⁻¹) / (1 - z₁⁻¹)`, then
`[z₀] - [z₁] + [z₂] - [z₃] + [z₄] ∈ fiveTermPre K`. -/
lemma fiveTerm_of_ratios {K : Type*} [Field K] (z₀ z₁ z₂ z₃ z₄ : Punc K)
    (h2 : z₂.1 = z₁.1 / z₀.1)
    (h3 : z₃.1 = (1 - z₀.1⁻¹) / (1 - z₁.1⁻¹))
    (h4 : z₄.1 = (1 - z₀.1) / (1 - z₁.1)) :
    Finsupp.single z₀ (1 : ℚ) - Finsupp.single z₁ 1 + Finsupp.single z₂ 1 -
      Finsupp.single z₃ 1 + Finsupp.single z₄ 1 ∈ fiveTermPre K := by
  have h01 : z₀.1 ≠ z₁.1 := fun e => by
    have : z₂.1 = 1 := by rw [h2, e, div_self z₁.2.1]
    exact z₂.2.2 this
  have e2 : z₂ = puncDiv h01 := Subtype.ext h2
  have e3 : z₃ = puncInvSubDiv h01 := Subtype.ext h3
  have e4 : z₄ = puncOneSubDiv h01 := Subtype.ext h4
  rw [e2, e3, e4]
  exact fiveTermElem_mem_fiveTermPre z₀ z₁ h01

/-- Rationalized wedge `a ⊗ b - b ⊗ a` for `a, b ∈ ℚ ⊗_ℤ Kˣ`. -/
abbrev WedgeSpace (K : Type*) [Field K] :=
  TensorProduct ℚ (TensorProduct ℤ ℚ (Additive Kˣ)) (TensorProduct ℤ ℚ (Additive Kˣ))

def uWedge {K : Type*} [Field K] (a b : TensorProduct ℤ ℚ (Additive Kˣ)) : WedgeSpace K :=
  a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a

lemma uWedge_self {K : Type*} [Field K] (a : TensorProduct ℤ ℚ (Additive Kˣ)) :
    uWedge a a = 0 := sub_self _

lemma uWedge_antisymm {K : Type*} [Field K] (a b : TensorProduct ℤ ℚ (Additive Kˣ)) :
    uWedge b a = -uWedge a b := by
  unfold uWedge; abel

lemma uWedge_add_left {K : Type*} [Field K] (a b c : TensorProduct ℤ ℚ (Additive Kˣ)) :
    uWedge (a + b) c = uWedge a c + uWedge b c := by
  unfold uWedge; rw [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel

lemma uWedge_add_right {K : Type*} [Field K] (a b c : TensorProduct ℤ ℚ (Additive Kˣ)) :
    uWedge a (b + c) = uWedge a b + uWedge a c := by
  unfold uWedge; rw [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel

lemma uWedge_sub_left {K : Type*} [Field K] (a b c : TensorProduct ℤ ℚ (Additive Kˣ)) :
    uWedge (a - b) c = uWedge a c - uWedge b c := by
  unfold uWedge; rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel

lemma uWedge_sub_right {K : Type*} [Field K] (a b c : TensorProduct ℤ ℚ (Additive Kˣ)) :
    uWedge a (b - c) = uWedge a b - uWedge a c := by
  unfold uWedge; rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel

lemma unitTensor_mul {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    unitTensor (Units.mk0 (x * y) (mul_ne_zero hx hy)) =
      unitTensor (Units.mk0 x hx) + unitTensor (Units.mk0 y hy) := by
  unfold unitTensor
  rw [← TensorProduct.tmul_add]
  congr 1
  apply Additive.toMul.injective
  apply Units.ext
  rfl

lemma unitTensor_div {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    unitTensor (Units.mk0 (x / y) (div_ne_zero hx hy)) =
      unitTensor (Units.mk0 x hx) - unitTensor (Units.mk0 y hy) := by
  have hmul : (x / y) * y = x := div_mul_cancel₀ x hy
  have h := unitTensor_mul (x / y) y (div_ne_zero hx hy) hy
  have heq : Units.mk0 ((x / y) * y) (mul_ne_zero (div_ne_zero hx hy) hy) = Units.mk0 x hx :=
    Units.ext hmul
  rw [heq] at h
  exact eq_sub_of_add_eq h.symm

/-- GTZ 2-simplex wedge cochain `μ(c01, c02, c12) = -c01∧c02 + c01∧c12 - c02∧c12`. -/
def wedgeMu {K : Type*} [Field K] (c01 c02 c12 : K)
    (h01 : c01 ≠ 0) (h02 : c02 ≠ 0) (h12 : c12 ≠ 0) : WedgeSpace K :=
  let a01 := unitTensor (Units.mk0 c01 h01)
  let a02 := unitTensor (Units.mk0 c02 h02)
  let a12 := unitTensor (Units.mk0 c12 h12)
  (-uWedge a01 a02) + uWedge a01 a12 - uWedge a02 a12

/-- `wedgeMu` is strictly invariant under scaling all 3 coordinates by a nonzero scalar `d`
(gives `GL_n`-invariance!). -/
lemma wedgeMu_mul {K : Type*} [Field K] (c01 c02 c12 d : K)
    (h01 : c01 ≠ 0) (h02 : c02 ≠ 0) (h12 : c12 ≠ 0) (hd : d ≠ 0) :
    wedgeMu (c01 * d) (c02 * d) (c12 * d) (mul_ne_zero h01 hd) (mul_ne_zero h02 hd)
      (mul_ne_zero h12 hd) = wedgeMu c01 c02 c12 h01 h02 h12 := by
  unfold wedgeMu
  rw [unitTensor_mul c01 d h01 hd, unitTensor_mul c02 d h02 hd, unitTensor_mul c12 d h12 hd]
  simp only [uWedge_add_left, uWedge_add_right, uWedge_self]
  have h2 := uWedge_antisymm (unitTensor (Units.mk0 c02 h02)) (unitTensor (Units.mk0 d hd))
  have h3 := uWedge_antisymm (unitTensor (Units.mk0 c12 h12)) (unitTensor (Units.mk0 d hd))
  rw [h2, h3]
  abel

/-- GTZ Lemma 5.1 (`I3Bhat`): `wedgeTerm(z)` equals the alternating sum of `wedgeMu` on the 4 faces. -/
lemma wedgeTerm_ptolemyCrossRatio {K : Type*} [Field K]
    (c01 c02 c03 c12 c13 c23 : K)
    (h01 : c01 ≠ 0) (h02 : c02 ≠ 0) (h03 : c03 ≠ 0)
    (h12 : c12 ≠ 0) (h13 : c13 ≠ 0) (h23 : c23 ≠ 0)
    (hpl : c03 * c12 + c01 * c23 = c02 * c13) :
    wedgeTerm (ptolemyCrossRatio c01 c02 c03 c12 c13 c23 h01 h02 h03 h12 h13 h23 hpl) =
      wedgeMu c12 c13 c23 h12 h13 h23 - wedgeMu c02 c03 c23 h02 h03 h23 +
      wedgeMu c01 c03 c13 h01 h03 h13 - wedgeMu c01 c02 c12 h01 h02 h12 := by
  let z := ptolemyCrossRatio c01 c02 c03 c12 c13 c23 h01 h02 h03 h12 h13 h23 hpl
  have hz : z.1 = (c03 * c12) / (c02 * c13) := rfl
  have homz : 1 - z.1 = (c01 * c23) / (c02 * c13) :=
    ptolemyCrossRatio_one_sub c01 c02 c03 c12 c13 c23 h01 h02 h03 h12 h13 h23 hpl
  have hu : unitTensor (Units.mk0 z.1 z.2.1) =
      unitTensor (Units.mk0 c03 h03) + unitTensor (Units.mk0 c12 h12) -
      (unitTensor (Units.mk0 c02 h02) + unitTensor (Units.mk0 c13 h13)) := by
    have e : Units.mk0 z.1 z.2.1 =
        Units.mk0 ((c03 * c12) / (c02 * c13)) (div_ne_zero (mul_ne_zero h03 h12) (mul_ne_zero h02 h13)) :=
      Units.ext hz
    rw [e, unitTensor_div _ _ (mul_ne_zero h03 h12) (mul_ne_zero h02 h13),
      unitTensor_mul, unitTensor_mul]
  have hv : unitTensor (Units.mk0 (1 - z.1) (sub_ne_zero.mpr z.2.2.symm)) =
      unitTensor (Units.mk0 c01 h01) + unitTensor (Units.mk0 c23 h23) -
      (unitTensor (Units.mk0 c02 h02) + unitTensor (Units.mk0 c13 h13)) := by
    have e : Units.mk0 (1 - z.1) (sub_ne_zero.mpr z.2.2.symm) =
        Units.mk0 ((c01 * c23) / (c02 * c13)) (div_ne_zero (mul_ne_zero h01 h23) (mul_ne_zero h02 h13)) :=
      Units.ext homz
    rw [e, unitTensor_div _ _ (mul_ne_zero h01 h23) (mul_ne_zero h02 h13),
      unitTensor_mul, unitTensor_mul]
  change uWedge (unitTensor (Units.mk0 z.1 z.2.1))
    (unitTensor (Units.mk0 (1 - z.1) (sub_ne_zero.mpr z.2.2.symm))) = _
  rw [hu, hv]
  unfold wedgeMu
  simp only [uWedge_sub_left, uWedge_sub_right, uWedge_add_left, uWedge_add_right, uWedge_self]
  set a01 := unitTensor (Units.mk0 c01 h01)
  set a02 := unitTensor (Units.mk0 c02 h02)
  set a03 := unitTensor (Units.mk0 c03 h03)
  set a12 := unitTensor (Units.mk0 c12 h12)
  set a13 := unitTensor (Units.mk0 c13 h13)
  set a23 := unitTensor (Units.mk0 c23 h23)
  rw [uWedge_antisymm a01 a03, uWedge_antisymm a02 a03, uWedge_antisymm a01 a12,
      uWedge_antisymm a02 a12, uWedge_antisymm a01 a02, uWedge_antisymm a01 a13,
      uWedge_antisymm a02 a13]
  abel

/-- GTZ Lemma 5.3 (`beta3`): alternating sum of `wedgeMu` on the 4 inner faces vanishes. -/
lemma wedgeMu_beta3 {K : Type*} [Field K] (a b c d : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    wedgeMu a b c ha hb hc - wedgeMu a b d ha hb hd +
      wedgeMu a c d ha hc hd - wedgeMu b c d hb hc hd = 0 := by
  unfold wedgeMu
  dsimp only
  abel

/-! ### Simplicial lattice `Δ(k, m)` and GTZ Proposition 5.1 (`DeltaJ`) -/

/-- The finite simplex lattice `Δ^k_m = {α : Fin (k + 1) → Fin (m + 1) // ∑ i, α i = m}`. -/
abbrev LatticeIdx (k m : ℕ) := {α : Fin (k + 1) → Fin (m + 1) // ∑ i, (α i).val = m}

/-- Insert `0` at position `p` in `LatticeIdx k m` to get an element of `LatticeIdx (k + 1) m`. -/
def latticeInsertZero {k m : ℕ} (p : Fin (k + 2)) (α : LatticeIdx k m) : LatticeIdx (k + 1) m :=
  ⟨fun j => ⟨insertZero p (fun i => (α.1 i).val) j, by
      by_cases hj : j = p
      · subst hj; rw [insertZero_self]; omega
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [insertZero_succAbove]; exact (α.1 i).isLt⟩,
    (sum_insertZero p (fun i => (α.1 i).val)).trans α.2⟩

/-- Add `1` at position `p` in `LatticeIdx k m` to get an element of `LatticeIdx k (m + 1)`. -/
def latticeAddOne {k m : ℕ} (p : Fin (k + 1)) (β : LatticeIdx k m) : LatticeIdx k (m + 1) :=
  ⟨fun j => ⟨(β.1 j).val + unitIdx p j, by
      have := (β.1 j).isLt; dsimp [unitIdx]; split_ifs <;> omega⟩,
    by
      simp only [Finset.sum_add_distrib, sum_unitIdx, β.2]⟩

/-- GTZ Proposition 5.1 (`DeltaJ`) combinatorial splitting identity on `LatticeIdx` (common core). -/
private lemma deltaJ_split_core {k m : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (F : LatticeIdx (k + 1) m → Fin (k + 2) → M) :
    (∑ α : LatticeIdx (k + 1) m, ∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) • F α p) -
      (∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) •
        ∑ α' : LatticeIdx k m, F (latticeInsertZero p α') p) =
      ∑ p : Fin (k + 2), ∑ α : LatticeIdx (k + 1) m with (α.1 p).val ≠ 0,
        (Cx.sign p.val : ℚ) • F α p := by
  rw [Finset.sum_comm]
  have hsplit : ∀ p : Fin (k + 2),
      (∑ α : LatticeIdx (k + 1) m, (Cx.sign p.val : ℚ) • F α p) =
        (∑ α : LatticeIdx (k + 1) m with (α.1 p).val = 0, (Cx.sign p.val : ℚ) • F α p) +
        (∑ α : LatticeIdx (k + 1) m with (α.1 p).val ≠ 0, (Cx.sign p.val : ℚ) • F α p) := by
    intro p
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : LatticeIdx (k + 1) m => (α.1 p).val = 0) _).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hzero : ∀ p : Fin (k + 2),
      (∑ α : LatticeIdx (k + 1) m with (α.1 p).val = 0, (Cx.sign p.val : ℚ) • F α p) =
        (Cx.sign p.val : ℚ) • ∑ α' : LatticeIdx k m, F (latticeInsertZero p α') p := by
    intro p
    rw [Finset.smul_sum]
    symm
    refine Finset.sum_nbij (fun α' => latticeInsertZero p α') ?_ ?_ ?_ ?_
    · intro α' _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change insertZero p (fun i => (α'.1 i).val) p = 0
      exact insertZero_self p _
    · intro a _ b _ hab
      apply Subtype.ext; ext i
      have h := congrArg (fun x : LatticeIdx (k + 1) m => (x.1 (p.succAbove i)).val) hab
      simpa [latticeInsertZero, insertZero_succAbove] using h
    · intro α hα
      have hp0 : (α.1 p).val = 0 := (Finset.mem_filter.mp hα).2
      let α' : LatticeIdx k m :=
        ⟨fun i => α.1 (p.succAbove i), by
          have h := α.2
          rw [Fin.sum_univ_succAbove _ p, hp0, zero_add] at h
          exact h⟩
      refine ⟨α', Finset.mem_univ _, ?_⟩
      apply Subtype.ext; ext j
      by_cases hj : j = p
      · subst hj
        change insertZero j (fun i => (α'.1 i).val) j = (α.1 j).val
        rw [insertZero_self, hp0]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        change insertZero p (fun i => (α'.1 i).val) (p.succAbove i) = (α.1 (p.succAbove i)).val
        rw [insertZero_succAbove]
    · intro α' _; rfl
  simp_rw [hzero]
  rw [add_sub_cancel_left]

lemma deltaJ_split_zero {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (F : LatticeIdx (k + 1) 0 → Fin (k + 2) → M) :
    (∑ α : LatticeIdx (k + 1) 0, ∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) • F α p) -
      (∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) •
        ∑ α' : LatticeIdx k 0, F (latticeInsertZero p α') p) = 0 := by
  rw [deltaJ_split_core]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun α hα => ?_
  exfalso
  have hne : (α.1 p).val ≠ 0 := (Finset.mem_filter.mp hα).2
  have hle := Finset.single_le_sum (f := fun j => (α.1 j).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  rw [α.2] at hle
  omega

lemma deltaJ_split_succ {k m' : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (F : LatticeIdx (k + 1) (m' + 1) → Fin (k + 2) → M) :
    (∑ α : LatticeIdx (k + 1) (m' + 1), ∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) • F α p) -
      (∑ p : Fin (k + 2), (Cx.sign p.val : ℚ) •
        ∑ α' : LatticeIdx k (m' + 1), F (latticeInsertZero p α') p) =
      ∑ β : LatticeIdx (k + 1) m', ∑ p : Fin (k + 2),
        (Cx.sign p.val : ℚ) • F (latticeAddOne p β) p := by
  rw [deltaJ_split_core, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun p _ => ?_
  symm
  refine Finset.sum_nbij (fun β => latticeAddOne p β) ?_ ?_ ?_ ?_
  · intro β _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (β.1 p).val + unitIdx p p ≠ 0
    simp [unitIdx]
  · intro a _ b _ hab
    apply Subtype.ext; ext j
    have h := congrArg (fun x : LatticeIdx (k + 1) (m' + 1) => (x.1 j).val) hab
    dsimp only [latticeAddOne] at h
    omega
  · intro α hα
    have hne : (α.1 p).val ≠ 0 := (Finset.mem_filter.mp hα).2
    have hsum_sub : (∑ j : Fin (k + 2), ((α.1 j).val - unitIdx p j)) = m' := by
      have h1 : ∀ j : Fin (k + 2), (α.1 j).val - unitIdx p j + unitIdx p j = (α.1 j).val := by
        intro j; dsimp [unitIdx]; split_ifs with h
        · subst h; omega
        · omega
      have h2 := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => h1 j)
      rw [Finset.sum_add_distrib, sum_unitIdx, α.2] at h2
      omega
    let β : LatticeIdx (k + 1) m' :=
      ⟨fun j => ⟨(α.1 j).val - unitIdx p j, by
          have hle := Finset.single_le_sum (f := fun i => (α.1 i).val - unitIdx p i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          rw [hsum_sub] at hle; omega⟩,
        hsum_sub⟩
    refine ⟨β, Finset.mem_univ _, ?_⟩
    apply Subtype.ext; ext j
    change (α.1 j).val - unitIdx p j + unitIdx p j = (α.1 j).val
    dsimp [unitIdx]; split_ifs with h
    · subst h; omega
    · omega
  · intro β _; rfl

/-! ### GTZ 3-cochain `gtzJ3`, 2-cochain `gtzM2`, and `gtzMapN` / `gtzMap` -/

/-- Cross-ratio `z_α(g)` for a generic 3-simplex `g : Fin 4 → GL (Fin n) K` and `α ∈ LatticeIdx 3 (n - 2)`. -/
def gtzCrossRatio {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 4 → GL (Fin n) K) (hg : IsGeneric g) (α : LatticeIdx 3 (n - 2)) : Punc K :=
  let αf : Fin 4 → ℕ := fun i => (α.1 i).val
  have hα : ∑ m, αf m + 2 = n := by dsimp [αf]; rw [α.2]; omega
  let c (i j : Fin 4) : K :=
    rowPtolemyDet (fun m => (g m).val) (fun m => αf m + unitIdx i m + unitIdx j m)
      (sum_add_two_unitIdx αf hα i j)
  ptolemyCrossRatio (c 0 1) (c 0 2) (c 0 3) (c 1 2) (c 1 3) (c 2 3)
    (hg _ _) (hg _ _) (hg _ _) (hg _ _) (hg _ _) (hg _ _)
    (rowPtolemyDet_plucker hn (fun m => (g m).val) αf hα id strictMono_id)

lemma gtzCrossRatio_mul_right {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 4 → GL (Fin n) K) (hg : IsGeneric g) (h : GL (Fin n) K)
    (α : LatticeIdx 3 (n - 2)) :
    gtzCrossRatio hn (fun i => g i * h) (isGeneric_mul_right g h hg) α =
      gtzCrossRatio hn g hg α := by
  apply Subtype.ext
  change (rowPtolemyDet (fun m => (g m * h).val) _ _ * rowPtolemyDet (fun m => (g m * h).val) _ _) /
      (rowPtolemyDet (fun m => (g m * h).val) _ _ * rowPtolemyDet (fun m => (g m * h).val) _ _) =
    (rowPtolemyDet (fun m => (g m).val) _ _ * rowPtolemyDet (fun m => (g m).val) _ _) /
      (rowPtolemyDet (fun m => (g m).val) _ _ * rowPtolemyDet (fun m => (g m).val) _ _)
  have hmul : (fun m => (g m * h).val) = (fun m => (g m).val * h.val) := rfl
  simp only [hmul, rowPtolemyDet_mul]
  have hd : h.val.det ≠ 0 := h.det_ne_zero
  field_simp [hd]

lemma gtzCrossRatio_map {F E : Type} [Field F] [Field E] (f : F →+* E) {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 4 → GL (Fin n) F) (hg : IsGeneric g)
    (hgE : IsGeneric (Matrix.GeneralLinearGroup.map f ∘ g))
    (α : LatticeIdx 3 (n - 2)) :
    sendPoint f (gtzCrossRatio hn g hg α) =
      gtzCrossRatio hn (Matrix.GeneralLinearGroup.map f ∘ g) hgE α := by
  apply Subtype.ext
  change f ((rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) /
      (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _)) =
    (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) /
      (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _)
  simp only [map_div₀, map_mul, rowPtolemyDet_map]
  rfl

/-- GTZ 3-cochain `J_3^n : (Fin 4 → GL (Fin n) K) → PreBloch K`. -/
def gtzJ3 {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n) (g : Fin 4 → GL (Fin n) K) : PreBloch K :=
  by
    classical
    exact if hg : IsGeneric g then
      ∑ α : LatticeIdx 3 (n - 2), Finsupp.single (gtzCrossRatio hn g hg α) (1 : ℚ)
    else 0

/-- GTZ 2-cochain `M_2^n : (Fin 3 → GL (Fin n) K) → WedgeSpace K`. -/
def gtzM2 {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n) (g : Fin 3 → GL (Fin n) K) : WedgeSpace K :=
  by
    classical
    exact if hg : IsGeneric g then
      ∑ α : LatticeIdx 2 (n - 2),
        let αf : Fin 3 → ℕ := fun i => (α.1 i).val
        have hα : ∑ m, αf m + 2 = n := by dsimp [αf]; rw [α.2]; omega
        wedgeMu
          (rowPtolemyDet (fun m => (g m).val) (fun m => αf m + unitIdx 0 m + unitIdx 1 m)
            (sum_add_two_unitIdx αf hα 0 1))
          (rowPtolemyDet (fun m => (g m).val) (fun m => αf m + unitIdx 0 m + unitIdx 2 m)
            (sum_add_two_unitIdx αf hα 0 2))
          (rowPtolemyDet (fun m => (g m).val) (fun m => αf m + unitIdx 1 m + unitIdx 2 m)
            (sum_add_two_unitIdx αf hα 1 2))
          (hg _ _) (hg _ _) (hg _ _)
    else 0

lemma gtzJ3_of_generic {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 4 → GL (Fin n) K) (hg : IsGeneric g) :
    gtzJ3 hn g = ∑ α : LatticeIdx 3 (n - 2), Finsupp.single (gtzCrossRatio hn g hg α) (1 : ℚ) := by
  classical
  unfold gtzJ3
  exact dite_eq_left hg

lemma gtzJ3_mul_right {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 4 → GL (Fin n) K) (h : GL (Fin n) K) (hg : IsGeneric g) :
    gtzJ3 hn (fun i => g i * h) = gtzJ3 hn g := by
  rw [gtzJ3_of_generic hn _ (isGeneric_mul_right g h hg), gtzJ3_of_generic hn g hg]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [gtzCrossRatio_mul_right]

lemma gtzM2_mul_right {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 3 → GL (Fin n) K) (h : GL (Fin n) K) (hg : IsGeneric g) :
    gtzM2 hn (fun i => g i * h) = gtzM2 hn g := by
  classical
  unfold gtzM2
  rw [dite_eq_left (isGeneric_mul_right g h hg), dite_eq_left hg]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hmul : (fun m => (g m * h).val) = (fun m => (g m).val * h.val) := rfl
  simp only [hmul, rowPtolemyDet_mul]
  exact wedgeMu_mul _ _ _ h.val.det (hg _ _) (hg _ _) (hg _ _) h.det_ne_zero

/-- Helper: `rowPtolemyDet` of a 5-tuple at `α` with `2` extra vectors from face `p`. -/
private def faceSubZ {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 5 → GL (Fin n) K) (hg : IsGeneric g)
    (α : LatticeIdx 4 (n - 2)) (p : Fin 5) : Punc K :=
  let αf : Fin 5 → ℕ := fun m => (α.1 m).val
  have hα : ∑ m, αf m + 2 = n := by dsimp [αf]; rw [α.2]; omega
  let u : Fin 4 → Fin 5 := p.succAbove
  let c (i j : Fin 4) : K :=
    rowPtolemyDet (fun m => (g m).val) (fun m => αf m + unitIdx (u i) m + unitIdx (u j) m)
      (sum_add_two_unitIdx αf hα (u i) (u j))
  ptolemyCrossRatio (c 0 1) (c 0 2) (c 0 3) (c 1 2) (c 1 3) (c 2 3)
    (hg _ _) (hg _ _) (hg _ _) (hg _ _) (hg _ _) (hg _ _)
    (rowPtolemyDet_plucker hn (fun m => (g m).val) αf hα u (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h))

private lemma faceSubZ_insertZero {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 5 → GL (Fin n) K) (hg : IsGeneric g)
    (p : Fin 5) (α' : LatticeIdx 3 (n - 2)) :
    faceSubZ hn g hg (latticeInsertZero p α') p =
      gtzCrossRatio hn (g ∘ p.succAbove) (isGeneric_face g p hg) α' := by
  apply Subtype.ext
  have hdet : ∀ (i j : Fin 4),
      rowPtolemyDet (fun m => (g m).val)
        (fun m => ((latticeInsertZero p α').1 m).val + unitIdx (p.succAbove i) m + unitIdx (p.succAbove j) m)
        (sum_add_two_unitIdx _ (by rw [(latticeInsertZero p α').2]; omega) (p.succAbove i) (p.succAbove j)) =
      rowPtolemyDet (fun m => ((g ∘ p.succAbove) m).val)
        (fun m => (α'.1 m).val + unitIdx i m + unitIdx j m)
        (sum_add_two_unitIdx _ (by rw [α'.2]; omega) i j) := by
    intro i j
    rw [show (fun m => ((g ∘ p.succAbove) m).val) = (fun m => (g m).val) ∘ p.succAbove from rfl,
      rowPtolemyDet_face]
    congr 1
    ext m
    by_cases hm : m = p
    · subst hm
      simp [latticeInsertZero, insertZero_self, unitIdx, (Fin.succAbove_ne m i).symm,
        (Fin.succAbove_ne m j).symm]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hm
      simp [latticeInsertZero, insertZero_succAbove, unitIdx, Fin.succAbove_right_injective.eq_iff]
  change (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) =
    (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _)
  rw [hdet 0 3, hdet 1 2, hdet 0 2, hdet 1 3]

/-- GTZ `I3Bhat` (5-term relation for `α ∈ LatticeIdx 4 (n - 2)`). -/
private lemma faceSubZ_sum_mem_fiveTerm {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 5 → GL (Fin n) K) (hg : IsGeneric g) (α : LatticeIdx 4 (n - 2)) :
    (∑ p : Fin 5, (Cx.sign p.val : ℚ) • Finsupp.single (faceSubZ hn g hg α p) (1 : ℚ)) ∈
      fiveTermPre K := by
  rw [Fin.sum_univ_five]
  have h0 : Cx.sign (0 : Fin 5).val = 1 := by decide
  have h1 : Cx.sign (1 : Fin 5).val = -1 := by decide
  have h2 : Cx.sign (2 : Fin 5).val = 1 := by decide
  have h3 : Cx.sign (3 : Fin 5).val = -1 := by decide
  have h4 : Cx.sign (4 : Fin 5).val = 1 := by decide
  simp only [h0, h1, h2, h3, h4, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
  have hrew : Finsupp.single (faceSubZ hn g hg α 0) (1 : ℚ) +
      -Finsupp.single (faceSubZ hn g hg α 1) 1 +
      Finsupp.single (faceSubZ hn g hg α 2) 1 +
      -Finsupp.single (faceSubZ hn g hg α 3) 1 +
      Finsupp.single (faceSubZ hn g hg α 4) 1 =
    Finsupp.single (faceSubZ hn g hg α 0) 1 -
      Finsupp.single (faceSubZ hn g hg α 1) 1 +
      Finsupp.single (faceSubZ hn g hg α 2) 1 -
      Finsupp.single (faceSubZ hn g hg α 3) 1 +
      Finsupp.single (faceSubZ hn g hg α 4) 1 := by abel
  rw [hrew]
  let αf : Fin 5 → ℕ := fun m => (α.1 m).val
  have hα : ∑ m, αf m + 2 = n := by dsimp [αf]; rw [α.2]; omega
  let c (i j : Fin 5) : K :=
    rowPtolemyDet (fun m => (g m).val) (fun m => αf m + unitIdx i m + unitIdx j m)
      (sum_add_two_unitIdx αf hα i j)
  have hc : ∀ i j, c i j ≠ 0 := fun i j => hg _ _
  have hpl0 := rowPtolemyDet_plucker hn (fun m => (g m).val) αf hα (0 : Fin 5).succAbove (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h)
  have hpl1 := rowPtolemyDet_plucker hn (fun m => (g m).val) αf hα (1 : Fin 5).succAbove (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h)
  refine fiveTerm_of_ratios _ _ _ _ _ ?_ ?_ ?_
  · change (c 0 4 * c 1 3) / (c 0 3 * c 1 4) =
      ((c 0 4 * c 2 3) / (c 0 3 * c 2 4)) / ((c 1 4 * c 2 3) / (c 1 3 * c 2 4))
    field_simp [hc 0 3, hc 1 4, hc 2 4, hc 1 3, hc 2 3]
  · change (c 0 4 * c 1 2) / (c 0 2 * c 1 4) =
      (1 - ((c 1 4 * c 2 3) / (c 1 3 * c 2 4))⁻¹) / (1 - ((c 0 4 * c 2 3) / (c 0 3 * c 2 4))⁻¹)
    have h0' : c 1 4 * c 2 3 - c 1 3 * c 2 4 = -(c 1 2 * c 3 4) := by
      change c 1 4 * c 2 3 + c 1 2 * c 3 4 = c 1 3 * c 2 4 at hpl0; linear_combination hpl0
    have h1' : c 0 4 * c 2 3 - c 0 3 * c 2 4 = -(c 0 2 * c 3 4) := by
      change c 0 4 * c 2 3 + c 0 2 * c 3 4 = c 0 3 * c 2 4 at hpl1; linear_combination hpl1
    rw [inv_div, inv_div]
    have hd0 : 1 - (c 0 3 * c 2 4) / (c 0 4 * c 2 3) = -(c 0 2 * c 3 4) / (c 0 4 * c 2 3) := by
      field_simp [hc 0 4, hc 2 3]; linear_combination h1'
    have hd1 : 1 - (c 1 3 * c 2 4) / (c 1 4 * c 2 3) = -(c 1 2 * c 3 4) / (c 1 4 * c 2 3) := by
      field_simp [hc 1 4, hc 2 3]; linear_combination h0'
    rw [hd0, hd1]
    field_simp [hc 0 2, hc 1 4, hc 0 4, hc 2 3, hc 3 4]
  · change (c 0 3 * c 1 2) / (c 0 2 * c 1 3) =
      (1 - (c 1 4 * c 2 3) / (c 1 3 * c 2 4)) / (1 - (c 0 4 * c 2 3) / (c 0 3 * c 2 4))
    have h0' : c 1 3 * c 2 4 - c 1 4 * c 2 3 = c 1 2 * c 3 4 := by
      change c 1 4 * c 2 3 + c 1 2 * c 3 4 = c 1 3 * c 2 4 at hpl0; linear_combination -hpl0
    have h1' : c 0 3 * c 2 4 - c 0 4 * c 2 3 = c 0 2 * c 3 4 := by
      change c 0 4 * c 2 3 + c 0 2 * c 3 4 = c 0 3 * c 2 4 at hpl1; linear_combination -hpl1
    have hd0 : 1 - (c 0 4 * c 2 3) / (c 0 3 * c 2 4) = (c 0 2 * c 3 4) / (c 0 3 * c 2 4) := by
      field_simp [hc 0 3, hc 2 4]; linear_combination h1'
    have hd1 : 1 - (c 1 4 * c 2 3) / (c 1 3 * c 2 4) = (c 1 2 * c 3 4) / (c 1 3 * c 2 4) := by
      field_simp [hc 1 3, hc 2 4]; linear_combination h0'
    rw [hd0, hd1]
    field_simp [hc 0 2, hc 1 3, hc 0 3, hc 2 4, hc 3 4]

/-- GTZ Lemma 5.2 (`beta4`): for `β ∈ LatticeIdx 4 m'` with `n = m' + 3`, the alternating sum of
`faceSubZ (β + e_p) p` lies in `fiveTermPre K`. -/
private lemma faceSubZ_beta4_mem_fiveTerm {K : Type} [Field K] {m' : ℕ}
    (g : Fin 5 → GL (Fin (m' + 3)) K) (hg : IsGeneric g) (β : LatticeIdx 4 m') :
    (∑ p : Fin 5, (Cx.sign p.val : ℚ) •
      Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne p β) p) (1 : ℚ)) ∈
      fiveTermPre K := by
  rw [Fin.sum_univ_five]
  have h0 : Cx.sign (0 : Fin 5).val = 1 := by decide
  have h1 : Cx.sign (1 : Fin 5).val = -1 := by decide
  have h2 : Cx.sign (2 : Fin 5).val = 1 := by decide
  have h3 : Cx.sign (3 : Fin 5).val = -1 := by decide
  have h4 : Cx.sign (4 : Fin 5).val = 1 := by decide
  simp only [h0, h1, h2, h3, h4, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
  have hrew : Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 0 β) 0) (1 : ℚ) +
      -Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 1 β) 1) 1 +
      Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 2 β) 2) 1 +
      -Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 3 β) 3) 1 +
      Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 4 β) 4) 1 =
    Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 0 β) 0) 1 -
      Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 1 β) 1) 1 +
      Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 2 β) 2) 1 -
      Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 3 β) 3) 1 +
      Finsupp.single (faceSubZ (by omega : 2 ≤ m' + 3) g hg (latticeAddOne 4 β) 4) 1 := by abel
  rw [hrew]
  let βf : Fin 5 → ℕ := fun m => (β.1 m).val
  have hβ : ∑ m, βf m + 3 = m' + 3 := by dsimp [βf]; rw [β.2]
  let d (a b c : Fin 5) : K :=
    rowPtolemyDet (fun m => (g m).val) (fun m => βf m + unitIdx a m + unitIdx b m + unitIdx c m)
      (by simp only [Finset.sum_add_distrib, sum_unitIdx]; omega)
  have hd_ne : ∀ a b c, d a b c ≠ 0 := fun a b c => hg _ _
  have hd_comm : ∀ a b c a' b' c' : Fin 5,
      (∀ m, unitIdx a m + unitIdx b m + unitIdx c m = unitIdx a' m + unitIdx b' m + unitIdx c' m) →
      d a b c = d a' b' c' := by
    intro a b c a' b' c' h
    dsimp only [d]
    congr 1; ext m; have := h m; omega
  have hpl0 := rowPtolemyDet_plucker (by omega : 2 ≤ m' + 3) (fun m => (g m).val)
    (fun m => βf m + unitIdx 0 m) (by simp [Finset.sum_add_distrib, sum_unitIdx]; omega)
    (0 : Fin 5).succAbove (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h)
  have hpl1 := rowPtolemyDet_plucker (by omega : 2 ≤ m' + 3) (fun m => (g m).val)
    (fun m => βf m + unitIdx 1 m) (by simp [Finset.sum_add_distrib, sum_unitIdx]; omega)
    (1 : Fin 5).succAbove (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h)
  -- Express symmetry of d(a, b, c) for the needed permutations
  have e_014 : d 1 0 4 = d 0 1 4 := hd_comm 1 0 4 0 1 4 (by intro m; omega)
  have e_013 : d 1 0 3 = d 0 1 3 := hd_comm 1 0 3 0 1 3 (by intro m; omega)
  have e_012 : d 1 0 2 = d 0 1 2 := hd_comm 1 0 2 0 1 2 (by intro m; omega)
  have e_024 : d 2 0 4 = d 0 2 4 := hd_comm 2 0 4 0 2 4 (by intro m; omega)
  have e_123 : d 2 1 3 = d 1 2 3 := hd_comm 2 1 3 1 2 3 (by intro m; omega)
  have e_023 : d 2 0 3 = d 0 2 3 := hd_comm 2 0 3 0 2 3 (by intro m; omega)
  have e_124 : d 2 1 4 = d 1 2 4 := hd_comm 2 1 4 1 2 4 (by intro m; omega)
  have e_034 : d 3 0 4 = d 0 3 4 := hd_comm 3 0 4 0 3 4 (by intro m; omega)
  have e_123' : d 3 1 2 = d 1 2 3 := hd_comm 3 1 2 1 2 3 (by intro m; omega)
  have e_023' : d 3 0 2 = d 0 2 3 := hd_comm 3 0 2 0 2 3 (by intro m; omega)
  have e_134 : d 3 1 4 = d 1 3 4 := hd_comm 3 1 4 1 3 4 (by intro m; omega)
  have e_034' : d 4 0 3 = d 0 3 4 := hd_comm 4 0 3 0 3 4 (by intro m; omega)
  have e_124' : d 4 1 2 = d 1 2 4 := hd_comm 4 1 2 1 2 4 (by intro m; omega)
  have e_024' : d 4 0 2 = d 0 2 4 := hd_comm 4 0 2 0 2 4 (by intro m; omega)
  have e_134' : d 4 1 3 = d 1 3 4 := hd_comm 4 1 3 1 3 4 (by intro m; omega)
  have hpl0' : d 0 1 4 * d 0 2 3 + d 0 1 2 * d 0 3 4 = d 0 1 3 * d 0 2 4 := hpl0
  have hpl1' : d 0 1 4 * d 1 2 3 + d 0 1 2 * d 1 3 4 = d 0 1 3 * d 1 2 4 := by
    have h : d 1 0 4 * d 1 2 3 + d 1 0 2 * d 1 3 4 = d 1 0 3 * d 1 2 4 := hpl1
    rwa [e_014, e_012, e_013] at h
  refine fiveTerm_of_ratios _ _ _ _ _ ?_ ?_ ?_
  · change (d 2 0 4 * d 2 1 3) / (d 2 0 3 * d 2 1 4) =
      ((d 1 0 4 * d 1 2 3) / (d 1 0 3 * d 1 2 4)) / ((d 0 1 4 * d 0 2 3) / (d 0 1 3 * d 0 2 4))
    rw [e_024, e_123, e_023, e_124, e_014, e_013]
    field_simp [hd_ne 0 2 3, hd_ne 1 2 4, hd_ne 0 1 3, hd_ne 0 1 4, hd_ne 0 2 4]
  · change (d 3 0 4 * d 3 1 2) / (d 3 0 2 * d 3 1 4) =
      (1 - ((d 0 1 4 * d 0 2 3) / (d 0 1 3 * d 0 2 4))⁻¹) /
      (1 - ((d 1 0 4 * d 1 2 3) / (d 1 0 3 * d 1 2 4))⁻¹)
    rw [e_034, e_123', e_023', e_134, e_014, e_013, inv_div, inv_div]
    have hnum : 1 - (d 0 1 3 * d 0 2 4) / (d 0 1 4 * d 0 2 3) = -(d 0 1 2 * d 0 3 4) / (d 0 1 4 * d 0 2 3) := by
      field_simp [hd_ne 0 1 4, hd_ne 0 2 3]; linear_combination hpl0'
    have hden : 1 - (d 0 1 3 * d 1 2 4) / (d 0 1 4 * d 1 2 3) = -(d 0 1 2 * d 1 3 4) / (d 0 1 4 * d 1 2 3) := by
      field_simp [hd_ne 0 1 4, hd_ne 1 2 3]; linear_combination hpl1'
    rw [hnum, hden]
    field_simp [hd_ne 0 2 3, hd_ne 1 3 4, hd_ne 0 1 4, hd_ne 1 2 3, hd_ne 0 1 2]
  · change (d 4 0 3 * d 4 1 2) / (d 4 0 2 * d 4 1 3) =
      (1 - (d 0 1 4 * d 0 2 3) / (d 0 1 3 * d 0 2 4)) /
      (1 - (d 1 0 4 * d 1 2 3) / (d 1 0 3 * d 1 2 4))
    rw [e_034', e_124', e_024', e_134', e_014, e_013]
    have hnum : 1 - (d 0 1 4 * d 0 2 3) / (d 0 1 3 * d 0 2 4) = (d 0 1 2 * d 0 3 4) / (d 0 1 3 * d 0 2 4) := by
      field_simp [hd_ne 0 1 3, hd_ne 0 2 4]; linear_combination -hpl0'
    have hden : 1 - (d 0 1 4 * d 1 2 3) / (d 0 1 3 * d 1 2 4) = (d 0 1 2 * d 1 3 4) / (d 0 1 3 * d 1 2 4) := by
      field_simp [hd_ne 0 1 3, hd_ne 1 2 4]; linear_combination -hpl1'
    rw [hnum, hden]
    field_simp [hd_ne 0 2 4, hd_ne 1 3 4, hd_ne 0 1 3, hd_ne 1 2 4, hd_ne 0 1 2]

/-- GTZ 4-simplex boundary lands in `fiveTermPre K`. -/
lemma gtzJ3_bdry_mem_fiveTerm {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 5 → GL (Fin n) K) (hg : IsGeneric g) :
    (∑ p : Fin 5, (Cx.sign p.val : ℚ) • gtzJ3 hn (g ∘ p.succAbove)) ∈ fiveTermPre K := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hbdry_eq : (∑ p : Fin 5, (Cx.sign p.val : ℚ) • gtzJ3 hn (g ∘ p.succAbove)) =
      ∑ p : Fin 5, (Cx.sign p.val : ℚ) •
        ∑ α' : LatticeIdx 3 m, Finsupp.single (faceSubZ hn g hg (latticeInsertZero p α') p) (1 : ℚ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [gtzJ3_of_generic hn _ (isGeneric_face g p hg)]
    congr 1
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [faceSubZ_insertZero]
  have hlhs : (∑ α : LatticeIdx 4 m, ∑ p : Fin 5,
      (Cx.sign p.val : ℚ) • Finsupp.single (faceSubZ hn g hg α p) (1 : ℚ)) ∈ fiveTermPre K :=
    Submodule.sum_mem _ fun α _ => faceSubZ_sum_mem_fiveTerm hn g hg α
  rw [hbdry_eq]
  cases m with
  | zero =>
    have h0 := deltaJ_split_zero (k := 3)
      (fun α p => Finsupp.single (faceSubZ hn g hg α p) (1 : ℚ))
    have heq := sub_eq_zero.mp h0
    rwa [← heq]
  | succ m' =>
    have hdiff := deltaJ_split_succ (k := 3) (m' := m')
      (fun α p => Finsupp.single (faceSubZ hn g hg α p) (1 : ℚ))
    have hrhs : (∑ β : LatticeIdx 4 m', ∑ p : Fin 5,
        (Cx.sign p.val : ℚ) • Finsupp.single (faceSubZ hn g hg (latticeAddOne p β) p) (1 : ℚ)) ∈
        fiveTermPre K :=
      Submodule.sum_mem _ fun β _ => faceSubZ_beta4_mem_fiveTerm g hg β
    rw [← hdiff] at hrhs
    have hsub := Submodule.sub_mem (fiveTermPre K) hlhs hrhs
    simpa only [sub_sub_cancel] using hsub

/-- GTZ 3-simplex wedge equals alternating sum of `gtzM2` on the 4 faces. -/
lemma gtzJ3_wedge_eq_dM2 {K : Type} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin 4 → GL (Fin n) K) (hg : IsGeneric g) :
    wedgeMap K (gtzJ3 hn g) =
      ∑ p : Fin 4, (Cx.sign p.val : ℚ) • gtzM2 hn (g ∘ p.succAbove) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let F : LatticeIdx 3 m → Fin 4 → WedgeSpace K := fun α p =>
    let αf : Fin 4 → ℕ := fun i => (α.1 i).val
    have hα : ∑ i, αf i + 2 = m + 2 := by dsimp [αf]; rw [α.2]
    let u := p.succAbove
    wedgeMu
      (rowPtolemyDet (fun i => (g i).val) (fun i => αf i + unitIdx (u 0) i + unitIdx (u 1) i)
        (sum_add_two_unitIdx αf hα (u 0) (u 1)))
      (rowPtolemyDet (fun i => (g i).val) (fun i => αf i + unitIdx (u 0) i + unitIdx (u 2) i)
        (sum_add_two_unitIdx αf hα (u 0) (u 2)))
      (rowPtolemyDet (fun i => (g i).val) (fun i => αf i + unitIdx (u 1) i + unitIdx (u 2) i)
        (sum_add_two_unitIdx αf hα (u 1) (u 2)))
      (hg _ _) (hg _ _) (hg _ _)
  have hlhs : wedgeMap K (gtzJ3 hn g) =
      ∑ α : LatticeIdx 3 m, ∑ p : Fin 4, (Cx.sign p.val : ℚ) • F α p := by
    rw [gtzJ3_of_generic hn g hg, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [wedgeMap, Finsupp.linearCombination_single, one_smul]
    rw [Fin.sum_univ_four]
    have h0 : (Cx.sign (0 : Fin 4).val : ℚ) = 1 := by decide
    have h1 : (Cx.sign (1 : Fin 4).val : ℚ) = -1 := by decide
    have h2 : (Cx.sign (2 : Fin 4).val : ℚ) = 1 := by decide
    have h3 : (Cx.sign (3 : Fin 4).val : ℚ) = -1 := by decide
    rw [h0, h1, h2, h3, one_smul, one_smul, neg_one_smul ℚ (F α 1), neg_one_smul ℚ (F α 3)]
    rw [gtzCrossRatio, wedgeTerm_ptolemyCrossRatio]
    let αf : Fin 4 → ℕ := fun i => (α.1 i).val
    have hα : ∑ i, αf i + 2 = m + 2 := by dsimp [αf]; rw [α.2]; omega
    let c (i j : Fin 4) : K :=
      rowPtolemyDet (fun q => (g q).val) (fun q => αf q + unitIdx i q + unitIdx j q)
        (sum_add_two_unitIdx αf hα i j)
    have e0 : F α 0 = wedgeMu (c 1 2) (c 1 3) (c 2 3) (hg _ _) (hg _ _) (hg _ _) := rfl
    have e1 : F α 1 = wedgeMu (c 0 2) (c 0 3) (c 2 3) (hg _ _) (hg _ _) (hg _ _) := rfl
    have e2 : F α 2 = wedgeMu (c 0 1) (c 0 3) (c 1 3) (hg _ _) (hg _ _) (hg _ _) := rfl
    have e3 : F α 3 = wedgeMu (c 0 1) (c 0 2) (c 1 2) (hg _ _) (hg _ _) (hg _ _) := rfl
    rw [e0, e1, e2, e3]
    change wedgeMu (c 1 2) (c 1 3) (c 2 3) _ _ _ - wedgeMu (c 0 2) (c 0 3) (c 2 3) _ _ _ +
      wedgeMu (c 0 1) (c 0 3) (c 1 3) _ _ _ - wedgeMu (c 0 1) (c 0 2) (c 1 2) _ _ _ = _
    abel
  have hrhs : (∑ p : Fin 4, (Cx.sign p.val : ℚ) • gtzM2 hn (g ∘ p.succAbove)) =
      ∑ p : Fin 4, (Cx.sign p.val : ℚ) •
        ∑ α' : LatticeIdx 2 m, F (latticeInsertZero p α') p := by
    classical
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    unfold gtzM2
    rw [dite_eq_left (isGeneric_face g p hg)]
    refine Finset.sum_congr rfl fun α' _ => ?_
    have hdet : ∀ (i j : Fin 3),
        rowPtolemyDet (fun q => ((g ∘ p.succAbove) q).val)
          (fun q => (α'.1 q).val + unitIdx i q + unitIdx j q)
          (sum_add_two_unitIdx _ (by rw [α'.2]; omega) i j) =
        rowPtolemyDet (fun q => (g q).val)
          (fun q => ((latticeInsertZero p α').1 q).val + unitIdx (p.succAbove i) q + unitIdx (p.succAbove j) q)
          (sum_add_two_unitIdx _ (by rw [(latticeInsertZero p α').2]; omega) (p.succAbove i) (p.succAbove j)) := by
      intro i j
      rw [show (fun q => ((g ∘ p.succAbove) q).val) = (fun q => (g q).val) ∘ p.succAbove from rfl,
        rowPtolemyDet_face]
      congr 1; ext q
      by_cases hq : q = p
      · subst hq
        simp [latticeInsertZero, insertZero_self, unitIdx, (Fin.succAbove_ne q i).symm,
          (Fin.succAbove_ne q j).symm]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hq
        simp [latticeInsertZero, insertZero_succAbove, unitIdx, Fin.succAbove_right_injective.eq_iff]
    dsimp only [F]
    simp only [wedgeMu, hdet 0 1, hdet 0 2, hdet 1 2]
  rw [hlhs, hrhs]
  apply sub_eq_zero.mp
  cases m with
  | zero => exact deltaJ_split_zero (k := 2) F
  | succ m' =>
    rw [deltaJ_split_succ (k := 2) (m' := m') F]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [Fin.sum_univ_four]
    have h0 : Cx.sign (0 : Fin 4).val = 1 := by decide
    have h1 : Cx.sign (1 : Fin 4).val = -1 := by decide
    have h2 : Cx.sign (2 : Fin 4).val = 1 := by decide
    have h3 : Cx.sign (3 : Fin 4).val = -1 := by decide
    simp only [h0, h1, h2, h3, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    let βf : Fin 4 → ℕ := fun q => (β.1 q).val
    let d (a b c : Fin 4) : K :=
      rowPtolemyDet (fun q => (g q).val) (fun q => βf q + unitIdx a q + unitIdx b q + unitIdx c q)
        (by simp only [Finset.sum_add_distrib, sum_unitIdx, βf, β.2])
    have hd_comm : ∀ a b c a' b' c' : Fin 4,
        (∀ q, unitIdx a q + unitIdx b q + unitIdx c q = unitIdx a' q + unitIdx b' q + unitIdx c' q) →
        d a b c = d a' b' c' := by
      intro a b c a' b' c' h; dsimp only [d]; congr 1; ext q; have := h q; omega
    have e012 : d 1 0 2 = d 0 1 2 := hd_comm 1 0 2 0 1 2 (by intro q; omega)
    have e013 : d 1 0 3 = d 0 1 3 := hd_comm 1 0 3 0 1 3 (by intro q; omega)
    have e012' : d 2 0 1 = d 0 1 2 := hd_comm 2 0 1 0 1 2 (by intro q; omega)
    have e023 : d 2 0 3 = d 0 2 3 := hd_comm 2 0 3 0 2 3 (by intro q; omega)
    have e123 : d 2 1 3 = d 1 2 3 := hd_comm 2 1 3 1 2 3 (by intro q; omega)
    have e013' : d 3 0 1 = d 0 1 3 := hd_comm 3 0 1 0 1 3 (by intro q; omega)
    have e023' : d 3 0 2 = d 0 2 3 := hd_comm 3 0 2 0 2 3 (by intro q; omega)
    have e123' : d 3 1 2 = d 1 2 3 := hd_comm 3 1 2 1 2 3 (by intro q; omega)
    have hterm : F (latticeAddOne 0 β) 0 + -F (latticeAddOne 1 β) 1 +
        F (latticeAddOne 2 β) 2 + -F (latticeAddOne 3 β) 3 =
      wedgeMu (d 0 1 2) (d 0 1 3) (d 0 2 3) (hg _ _) (hg _ _) (hg _ _) -
      wedgeMu (d 0 1 2) (d 0 1 3) (d 1 2 3) (hg _ _) (hg _ _) (hg _ _) +
      wedgeMu (d 0 1 2) (d 0 2 3) (d 1 2 3) (hg _ _) (hg _ _) (hg _ _) -
      wedgeMu (d 0 1 3) (d 0 2 3) (d 1 2 3) (hg _ _) (hg _ _) (hg _ _) := by
      dsimp only [F, latticeAddOne]
      change wedgeMu (d 0 1 2) (d 0 1 3) (d 0 2 3) _ _ _ +
        -wedgeMu (d 1 0 2) (d 1 0 3) (d 1 2 3) _ _ _ +
        wedgeMu (d 2 0 1) (d 2 0 3) (d 2 1 3) _ _ _ +
        -wedgeMu (d 3 0 1) (d 3 0 2) (d 3 1 2) _ _ _ = _
      simp only [wedgeMu, e012, e013, e012', e023, e123, e013', e023', e123']
      abel
    rw [hterm]
    exact wedgeMu_beta3 (d 0 1 2) (d 0 1 3) (d 0 2 3) (d 1 2 3) (hg _ _) (hg _ _) (hg _ _) (hg _ _)

/-- The GTZ Bloch cocycle on `cgenSub K n` for any `n ≥ 2`. -/
def gtzBlochCocycle (K : Type) [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    BlochCocycleOn K (cgenSub K n) where
  J := gtzJ3 hn
  M := gtzM2 hn
  J_inv := gtzJ3_mul_right hn
  M_inv := gtzM2_mul_right hn
  J_bdry := gtzJ3_bdry_mem_fiveTerm hn
  J_wedge := gtzJ3_wedge_eq_dM2 hn

/-- The GTZ all-rank `GL_n(K)` cross-ratio homomorphism `GH (GL (Fin n) K) (-3) →ₗ[ℚ] BlochGroup K`
(zero for `n < 2`). -/
def gtzMapN (K : Type) [Field K] [CharZero K] (n : ℕ) :
    GH (GL (Fin n) K) (-3) →ₗ[ℚ] BlochGroup K :=
  if hn : 2 ≤ n then evalBlochOn (gtzBlochCocycle K n hn) else 0

/-- The GTZ dyadic-stage homomorphism `GH (GL (Rows r) K) (-3) →ₗ[ℚ] BlochGroup K`.
At `r = 0` (`Rows 0 = Fin 1`), this is `0`; at `r = 1` (`Rows 1 = Fin 2`), this is the
classical `GL_2(K)` cross-ratio map into `BlochGroup K`. -/
def gtzMap (K : Type) [Field K] [CharZero K] (r : ℕ) :
    GH (GL (Rows r) K) (-3) →ₗ[ℚ] BlochGroup K :=
  gtzMapN K (size r)

lemma gtzMap_zero (K : Type) [Field K] [CharZero K] :
    gtzMap K 0 = 0 := by
  unfold gtzMap gtzMapN
  rw [dite_eq_right (by decide : ¬ 2 ≤ size 0)]

/-- Naturality of `gtzMapN` along field homomorphisms `f : F →+* E`. -/
theorem gtzMapN_natural {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]
    (f : F →+* E) (n : ℕ) (x : GH (GL (Fin n) F) (-3)) :
    sendBloch f (gtzMapN F n x) =
      gtzMapN E n (GH.push (Matrix.GeneralLinearGroup.map f) x) := by
  unfold gtzMapN
  by_cases hn : 2 ≤ n
  · rw [dite_eq_left hn, dite_eq_left hn]
    have hmap_gen : ∀ {k} (v : Fin (k + 1) → GL (Fin n) F),
        (cgenSub F n).mem v → (cgenSub E n).mem (Matrix.GeneralLinearGroup.map f ∘ v) := by
      intro k v hv t ht
      have hdet : rowPtolemyDet (fun i => ((Matrix.GeneralLinearGroup.map f ∘ v) i).val) t ht =
          f (rowPtolemyDet (fun i => (v i).val) t ht) := (rowPtolemyDet_map f _ t ht).symm
      rw [hdet]
      exact (map_ne_zero f).mpr (hv t ht)
    rw [← evalBlochOn_push (Matrix.GeneralLinearGroup.map f) hmap_gen (gtzBlochCocycle E n hn) x]
    refine evalBlochOn_send f (gtzBlochCocycle F n hn)
      ((gtzBlochCocycle E n hn).pullback (Matrix.GeneralLinearGroup.map f) hmap_gen) ?_ x
    intro v hv
    change sendPre f (gtzJ3 hn v) = gtzJ3 hn (Matrix.GeneralLinearGroup.map f ∘ v)
    rw [gtzJ3_of_generic hn v hv, gtzJ3_of_generic hn _ (hmap_gen v hv), map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [sendPre_single, gtzCrossRatio_map f hn v hv (hmap_gen v hv) α]
  · rw [dite_eq_right hn, dite_eq_right hn]
    simp

/-- Naturality of `gtzMap` along field homomorphisms `f : F →+* E`. -/
theorem gtzMap_natural {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]
    (f : F →+* E) (r : ℕ) (x : GH (GL (Rows r) F) (-3)) :
    sendBloch f (gtzMap F r x) =
      gtzMap E r (GH.push (Matrix.GeneralLinearGroup.map f) x) :=
  gtzMapN_natural f (size r) x

/-- Direct evaluation of `gtzMap K 1` on any generic `GL (Fin 2) K` 3-cycle, used in `BorelGL2Surj`. -/
theorem gtzMap_one_of_generic (K : Type) [Field K] [CharZero K]
    (c : RawChain (GL (Rows 1) K) 3) (hc : InSub (cgenSub K 2) c)
    (hz : (Chains (GL (Rows 1) K)).d (i := -3) (j := -2) (by decide)
      (Finsupp.linearCombination ℚ (fun v => barTuple3 v 1) c) = 0) :
    blochGroupToPreBlochQ K
      (gtzMap K 1 (mkCycle3 (Finsupp.linearCombination ℚ (fun v => barTuple3 v 1) c) hz)) =
      Submodule.Quotient.mk (Finsupp.linearCombination ℚ (gtzJ3 (n := 2) (by decide)) c) := by
  unfold gtzMap gtzMapN
  rw [dite_eq_left (by decide : 2 ≤ size 1)]
  exact evalBlochOn_of_inSub (gtzBlochCocycle K 2 (by decide)) c hc hz

end GTZCocycle

/-! ## 4. Master Theorem: `gtzMapN_blockOne` (GTZ Lemma 5.6 for `Kˣ × GL_n → GL_{n+1}`) -/

section BlockOneMaster

/-- Block-diagonal inclusion `blockOne K n : Kˣ × GL (Fin n) K →* GL (Fin (n + 1)) K`
placing `a : Kˣ` in entry `(0, 0)` and `M : GL (Fin n) K` in the bottom-right `n × n` block. -/
def blockOneMat {R : Type*} [CommRing R] (n : ℕ) (a : R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun r c =>
    Fin.cases
      (Fin.cases a (fun _ => 0) c)
      (fun i => Fin.cases 0 (fun j => M i j) c)
      r

lemma blockOneMat_one {R : Type*} [CommRing R] (n : ℕ) :
    blockOneMat n (1 : R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext r c
  cases r using Fin.cases with
  | zero =>
    cases c using Fin.cases with
    | zero => simp [blockOneMat]
    | succ j => simp [blockOneMat, (Fin.succ_ne_zero j).symm]
  | succ i =>
    cases c using Fin.cases with
    | zero => simp [blockOneMat, Fin.succ_ne_zero i]
    | succ j => simp [blockOneMat, Matrix.one_apply, Fin.succ_inj]

lemma blockOneMat_mul {R : Type*} [CommRing R] (n : ℕ)
    (a₁ a₂ : R) (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    blockOneMat n (a₁ * a₂) (M₁ * M₂) = blockOneMat n a₁ M₁ * blockOneMat n a₂ M₂ := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases r using Fin.cases with
  | zero =>
    cases c using Fin.cases with
    | zero => simp [blockOneMat]
    | succ j => simp [blockOneMat]
  | succ i =>
    cases c using Fin.cases with
    | zero => simp [blockOneMat]
    | succ j =>
      simp only [blockOneMat, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add, Matrix.mul_apply]

def blockOne (K : Type) [CommRing K] (n : ℕ) : Kˣ × GL (Fin n) K →* GL (Fin (n + 1)) K :=
  MonoidHom.toHomUnits (M := Matrix (Fin (n + 1)) (Fin (n + 1)) K) {
    toFun := fun p => blockOneMat n p.1.val p.2.val
    map_one' := blockOneMat_one n
    map_mul' := fun p q => blockOneMat_mul n p.1.val q.1.val p.2.val q.2.val
  }

@[simp] lemma blockOne_val {K : Type} [CommRing K] (n : ℕ) (p : Kˣ × GL (Fin n) K) :
    (blockOne K n p).val = blockOneMat n p.1.val p.2.val := rfl

/-- Projection `π : M_{n+1}(R) → M_n(R)` dropping the last row and column `0`. -/
def dropLastRowCol0 {R : Type*} {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  fun r c => M r.castSucc c.succ

lemma dropLastRowCol0_mul_blockOne {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (a : R) (B : Matrix (Fin n) (Fin n) R) :
    dropLastRowCol0 (M * blockOneMat n a B) = dropLastRowCol0 M * B := by
  ext r c
  simp only [dropLastRowCol0, Matrix.mul_apply, Fin.sum_univ_succ, blockOneMat,
    Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]

lemma dropLastRowCol0_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (dropLastRowCol0 M).map f = dropLastRowCol0 (M.map f) := rfl

/-- Key determinant identity: prepending `1` with multiplicity `1` to `g` gives the
Ptolemy determinant of `dropLastRowCol0 ∘ g`. -/
lemma rowPtolemyDet_cons_one {R : Type*} [CommRing R] {k n : ℕ}
    (g : Fin (k + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (b : Fin (k + 1) → ℕ) (hb : ∑ i, b i = n) :
    rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) g)
      (Fin.cons 1 b) (by rw [Fin.sum_univ_succ]; simp [hb, add_comm]) =
      rowPtolemyDet (fun i => dropLastRowCol0 (g i)) b hb := by
  set t : Fin (k + 2) → ℕ := Fin.cons 1 b
  have ht : ∑ i, t i = n + 1 := by rw [Fin.sum_univ_succ]; simp [t, hb, add_comm]
  let M := rowPtolemyMatrix (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) g) t ht
  change M.det = _
  rw [Matrix.det_succ_row_zero]
  have hrow0 : ∀ c : Fin (n + 1), M 0 c = if c = 0 then 1 else 0 := by
    intro c
    have hsymm : (sigmaFinEquiv t ht).symm 0 = ⟨0, ⟨0, by simp [t]⟩⟩ := by
      apply (sigmaFinEquiv t ht).symm_apply_eq.mpr
      apply Fin.ext
      change 0 = prefixSum t 0 + 0
      unfold prefixSum
      have hemp : Finset.univ.filter (· < (0 : Fin (k + 2))) = ∅ := by ext x; simp
      rw [hemp, Finset.sum_empty]
    dsimp only [M]
    rw [rowPtolemyMatrix_apply_of_symm _ t ht 0 c _ hsymm]
    change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 c = if c = 0 then 1 else 0
    simp [Matrix.one_apply, eq_comm]
  rw [Fin.sum_univ_succ, hrow0 0, ite_eq_left rfl]
  have hrest : (∑ j : Fin n, (-1 : R) ^ j.succ.val * M 0 j.succ *
      (M.submatrix Fin.succ j.succ.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hrow0 j.succ, ite_eq_right (Fin.succ_ne_zero j), mul_zero, zero_mul]
  rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, one_mul]
  congr 1
  ext r c
  change M r.succ c.succ = rowPtolemyMatrix (fun i => dropLastRowCol0 (g i)) b hb r c
  set p := (sigmaFinEquiv b hb).symm r
  have hp : sigmaFinEquiv b hb p = r := (sigmaFinEquiv b hb).apply_symm_apply r
  have hpre : prefixSum t p.1.succ = 1 + prefixSum b p.1 := by
    unfold prefixSum
    have hsub : Finset.univ.filter (· < p.1.succ) =
        insert 0 ((Finset.univ.filter (· < p.1)).image Fin.succ) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      cases x using Fin.cases with
      | zero => simp
      | succ y => simp [Fin.succ_lt_succ_iff, Fin.succ_ne_zero]
    rw [hsub, Finset.sum_insert (by simp [Fin.succ_ne_zero]),
      Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
    rfl
  let q : Σ i : Fin (k + 2), Fin (t i) := ⟨p.1.succ, ⟨p.2.val, p.2.isLt⟩⟩
  have hq : sigmaFinEquiv t ht q = r.succ := by
    apply Fin.ext
    change prefixSum t p.1.succ + p.2.val = r.val + 1
    rw [hpre]
    have hr : prefixSum b p.1 + p.2.val = r.val := congrArg Fin.val hp
    omega
  have hsymm : (sigmaFinEquiv t ht).symm r.succ = q :=
    (sigmaFinEquiv t ht).symm_apply_eq.mpr hq.symm
  dsimp only [M]
  rw [rowPtolemyMatrix_apply_of_symm _ t ht r.succ c.succ q hsymm]
  rfl

/-- Stabilization-generic predicate `D_k(n)` on tuples `g : Fin (k + 1) → GL (Fin (n + 1)) K`:
both `g` is generic in `GL_{n+1}` and `dropLastRowCol0 ∘ g` has all nonzero `n × n` Ptolemy
determinants. -/
def IsStabGeneric {K : Type} [Field K] {n k : ℕ}
    (g : Fin (k + 1) → GL (Fin (n + 1)) K) : Prop :=
  IsGeneric g ∧
  ∀ (b : Fin (k + 1) → ℕ) (hb : ∑ i, b i = n),
    rowPtolemyDet (fun i => dropLastRowCol0 (g i).val) b hb ≠ 0

lemma isStabGeneric_mul_blockOne {K : Type} [Field K] {n k : ℕ}
    (g : Fin (k + 1) → GL (Fin (n + 1)) K) (p : Kˣ × GL (Fin n) K)
    (hg : IsStabGeneric g) :
    IsStabGeneric (fun i => g i * blockOne K n p) := by
  refine ⟨isGeneric_mul_right g (blockOne K n p) hg.1, fun b hb => ?_⟩
  have heq : (fun i => dropLastRowCol0 (g i * blockOne K n p).val) =
      (fun i => dropLastRowCol0 (g i).val * p.2.val) := by
    ext i r c
    exact congrFun (congrFun (dropLastRowCol0_mul_blockOne (g i).val p.1.val p.2.val) r) c
  rw [heq, rowPtolemyDet_mul]
  exact mul_ne_zero (hg.2 b hb) p.2.det_ne_zero

lemma isStabGeneric_face {K : Type} [Field K] {n k : ℕ}
    (g : Fin (k + 2) → GL (Fin (n + 1)) K) (p : Fin (k + 2)) (hg : IsStabGeneric g) :
    IsStabGeneric (g ∘ p.succAbove) := by
  refine ⟨isGeneric_face g p hg.1, fun b hb => ?_⟩
  have heq : (fun i => dropLastRowCol0 ((g ∘ p.succAbove) i).val) =
      (fun i => dropLastRowCol0 (g i).val) ∘ p.succAbove := rfl
  rw [heq, rowPtolemyDet_face]
  exact hg.2 _ _

/-- Cyclic shift permutation matrix `M` with `det(M) ≠ 0` and `dropLastRowCol0 M = 1`. -/
private def stabBaseMat (K : Type) [Field K] (n : ℕ) : GL (Fin (n + 1)) K :=
  permMatrix K (moveTo 0 (Fin.last n) (Fin.zero_le _))

private lemma isStabGeneric_base (K : Type) [Field K] (n : ℕ) :
    IsStabGeneric (fun _ : Fin 1 => stabBaseMat K n) := by
  constructor
  · intro t ht
    have hmat : rowPtolemyMatrix (fun _ : Fin 1 => (stabBaseMat K n).val) t ht = (stabBaseMat K n).val := by
      ext r c
      set p := (sigmaFinEquiv t ht).symm r
      have hp : sigmaFinEquiv t ht p = r := (sigmaFinEquiv t ht).apply_symm_apply r
      have hp1 : p.1 = 0 := Fin.eq_zero p.1
      have hpre : prefixSum t p.1 = 0 := by
        rw [hp1, prefixSum]
        have hemp : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by ext x; simp
        rw [hemp, Finset.sum_empty]
      have hrval : p.2.val = r.val := by
        have := congrArg Fin.val hp; rw [sigmaFinEquiv_apply_val, hpre, zero_add] at this; exact this
      have hfin : (⟨p.2.val, fin_lt_of_sum_eq ht p.1 p.2⟩ : Fin (n + 1)) = r := Fin.ext hrval
      change (stabBaseMat K n).val ⟨p.2.val, _⟩ c = (stabBaseMat K n).val r c
      rw [hfin]
    rw [rowPtolemyDet, hmat]
    exact (stabBaseMat K n).det_ne_zero
  · intro b hb
    have hdrop : dropLastRowCol0 (stabBaseMat K n).val = 1 := by
      ext r c
      change permMatrix K (moveTo 0 (Fin.last n) (Fin.zero_le _)) r.castSucc c.succ =
        (1 : Matrix (Fin n) (Fin n) K) r c
      rw [permMatrix_apply]
      have hmove : moveTo 0 (Fin.last n) (Fin.zero_le _) c.succ = c.castSucc := by
        apply Fin.ext
        have h1 : ¬ c.succ < 0 := Fin.not_lt_zero _
        have h2 : c.succ ≠ 0 := Fin.succ_ne_zero c
        have h3 : c.succ ≤ Fin.last n := Fin.le_last _
        simp only [moveTo, Equiv.ofBijective_apply, h1, h2, h3, ↓reduceIte]
        change c.val + 1 - 1 = c.val; omega
      rw [hmove]
      simp [Matrix.one_apply, Fin.castSucc_inj]
    have hmat : rowPtolemyMatrix (fun _ : Fin 1 => dropLastRowCol0 (stabBaseMat K n).val) b hb = 1 := by
      ext r c
      set p := (sigmaFinEquiv b hb).symm r
      have hp : sigmaFinEquiv b hb p = r := (sigmaFinEquiv b hb).apply_symm_apply r
      have hp1 : p.1 = 0 := Fin.eq_zero p.1
      have hpre : prefixSum b p.1 = 0 := by
        rw [hp1, prefixSum]
        have hemp : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by ext x; simp
        rw [hemp, Finset.sum_empty]
      have hrval : p.2.val = r.val := by
        have := congrArg Fin.val hp; rw [sigmaFinEquiv_apply_val, hpre, zero_add] at this; exact this
      have hfin : (⟨p.2.val, fin_lt_of_sum_eq hb p.1 p.2⟩ : Fin n) = r := Fin.ext hrval
      change dropLastRowCol0 (stabBaseMat K n).val ⟨p.2.val, _⟩ c = (1 : Matrix (Fin n) (Fin n) K) r c
      rw [hdrop, hfin]
    rw [rowPtolemyDet, hmat, Matrix.det_one]
    exact one_ne_zero

/-- Finite-cone acyclicity of `IsStabGeneric` over characteristic-zero fields. -/
private lemma isStabGeneric_cone {K : Type} [Field K] [CharZero K] {n k : ℕ}
    (S : Finset (Fin (k + 1) → GL (Fin (n + 1)) K))
    (hS : ∀ v ∈ S, IsStabGeneric v) :
    ∃ g : GL (Fin (n + 1)) K, ∀ v ∈ S, IsStabGeneric (Fin.cons g v) := by
  classical
  let T1 := {t : Fin (k + 2) → Fin (n + 2) // ∑ i, (t i).val = n + 1}
  let T2 := {b : Fin (k + 2) → Fin (n + 1) // ∑ i, (b i).val = n}
  let ι := Option ((↥S × T1) ⊕ (↥S × T2))
  let Xmat : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) :=
    fun r c => MvPolynomial.X (r, c)
  let f : ι → MvPolynomial (Fin (n + 1) × Fin (n + 1)) K := fun
    | none => Xmat.det
    | some (.inl (v, t)) => ptolemyPoly (fun i => (v.1 i).val) (fun i => (t.1 i).val) t.2
    | some (.inr (v, b)) =>
      rowPtolemyDet
        (Fin.cons (dropLastRowCol0 Xmat) (fun i => (dropLastRowCol0 (v.1 i).val).map MvPolynomial.C))
        (fun i => (b.1 i).val) b.2
  have hf : ∀ i ∈ (Finset.univ : Finset ι),
      ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
        MvPolynomial.eval (fun rc => M rc.1 rc.2) (f i) ≠ 0 := by
    rintro (⟨⟩ | ⟨v, t⟩ | ⟨v, b⟩) _
    · refine ⟨1, ?_⟩
      change MvPolynomial.eval (fun rc => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) rc.1 rc.2) Xmat.det ≠ 0
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      have h1 : Xmat.map (MvPolynomial.eval (fun rc => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) rc.1 rc.2)) = 1 := by
        ext r c
        change MvPolynomial.eval (fun rc : Fin (n + 1) × Fin (n + 1) => (1 : Matrix _ _ K) rc.1 rc.2) (MvPolynomial.X (r, c)) = _
        exact MvPolynomial.eval_X (r, c)
      rw [h1, Matrix.det_one]; exact one_ne_zero
    · obtain ⟨M, hM⟩ := exists_matrix_ptolemyDet_cons_ne_zero v.1 (hS v.1 v.2).1
        (fun i => (t.1 i).val) t.2
      exact ⟨M, by simpa [f, eval_ptolemyPoly] using hM⟩
    · -- Witness M for dropLastRowCol0: take a GL_n matrix M' from exists_matrix_ptolemyDet_cons_ne_zero
      -- and lift M' to M with dropLastRowCol0 M = M'!
      have hdet_v : ∀ i : Fin (k + 1), (dropLastRowCol0 (v.1 i).val).det ≠ 0 := by
        intro i
        let bi : Fin (k + 1) → ℕ := fun j => if j = i then n else 0
        have hbi : ∑ j, bi j = n := by simp [bi]
        have hmat : rowPtolemyMatrix (fun j => dropLastRowCol0 (v.1 j).val) bi hbi =
            dropLastRowCol0 (v.1 i).val := by
          ext r c
          have hpre : prefixSum bi i = 0 := by
            unfold prefixSum
            refine Finset.sum_eq_zero fun j hj => ?_
            simp [bi, ne_of_lt (Finset.mem_filter.mp hj).2]
          have hsymm : (sigmaFinEquiv bi hbi).symm r = ⟨i, ⟨r.val, by simp [bi]⟩⟩ := by
            apply (sigmaFinEquiv bi hbi).symm_apply_eq.mpr
            apply Fin.ext
            change r.val = prefixSum bi i + r.val
            rw [hpre, zero_add]
          rw [rowPtolemyMatrix_apply_of_symm _ bi hbi r c _ hsymm]
        have hne := (hS v.1 v.2).2 bi hbi
        rwa [rowPtolemyDet, hmat] at hne
      let vGL : Fin (k + 1) → GL (Fin n) K :=
        fun i => Matrix.nonsingInvUnit (dropLastRowCol0 (v.1 i).val) (isUnit_iff_ne_zero.mpr (hdet_v i))
      have hvGL : IsGeneric vGL := fun c hc => (hS v.1 v.2).2 c hc
      obtain ⟨M', hM'⟩ := exists_matrix_ptolemyDet_cons_ne_zero vGL hvGL (fun i => (b.1 i).val) b.2
      -- Lift M' : Matrix (Fin n) (Fin n) K to M : Matrix (Fin (n + 1)) (Fin (n + 1)) K
      -- with dropLastRowCol0 M = M'
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun r c =>
        if hr : r.val < n then
          Fin.cases 0 (fun j => M' ⟨r.val, hr⟩ j) c
        else 0
      have hdropM : dropLastRowCol0 M = M' := by
        ext r c
        change M r.castSucc c.succ = M' r c
        simp only [M, Fin.val_castSucc, r.isLt, ↓reduceDIte, Fin.cases_succ]
      refine ⟨M, ?_⟩
      dsimp only [f]
      rw [rowPtolemyDet_map]
      have hcons : (fun i => (Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K))
          (dropLastRowCol0 Xmat)
          (fun j => (dropLastRowCol0 (v.1 j).val).map MvPolynomial.C) i).map
          (MvPolynomial.eval (fun rc => M rc.1 rc.2))) =
        Fin.cons M' (fun j => (vGL j).val) := by
        ext i r c
        cases i using Fin.cases with
        | zero =>
          change MvPolynomial.eval (fun rc : Fin (n + 1) × Fin (n + 1) => M rc.1 rc.2)
            (MvPolynomial.X (r.castSucc, c.succ)) = M' r c
          rw [MvPolynomial.eval_X]
          exact congrFun (congrFun hdropM r) c
        | succ j =>
          change MvPolynomial.eval (fun rc : Fin (n + 1) × Fin (n + 1) => M rc.1 rc.2)
            (MvPolynomial.C (dropLastRowCol0 (v.1 j).val r c)) = (vGL j).val r c
          rw [MvPolynomial.eval_C]
          rfl
      rwa [hcons]
  obtain ⟨M, hM⟩ := exists_matrix_forall_eval_ne_zero Finset.univ f hf
  have hdet : M.det ≠ 0 := by
    have h0 := hM none (Finset.mem_univ _)
    dsimp only [f] at h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at h0
    have h1 : Xmat.map (MvPolynomial.eval (fun rc => M rc.1 rc.2)) = M := by
      ext r c
      change MvPolynomial.eval (fun rc : Fin (n + 1) × Fin (n + 1) => M rc.1 rc.2)
        (MvPolynomial.X (r, c)) = _
      exact MvPolynomial.eval_X (r, c)
    rwa [h1] at h0
  let g : GL (Fin (n + 1)) K := Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨g, fun v hv => ⟨?_, ?_⟩⟩
  · intro t ht
    have htle : ∀ i, t i < n + 2 := fun i => by
      have := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
    have hvt := hM (some (.inl (⟨v, hv⟩, ⟨fun i => ⟨t i, htle i⟩, ht⟩))) (Finset.mem_univ _)
    dsimp only [f] at hvt
    rw [eval_ptolemyPoly] at hvt
    have hcons : (fun i => (Fin.cons (α := fun _ => GL (Fin (n + 1)) K) g v i).val) =
        Fin.cons M (fun i => (v i).val) := by
      ext i r c; cases i using Fin.cases <;> rfl
    rwa [hcons]
  · intro b hb
    have hble : ∀ i, b i < n + 1 := fun i => by
      have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
    have hvb := hM (some (.inr (⟨v, hv⟩, ⟨fun i => ⟨b i, hble i⟩, hb⟩))) (Finset.mem_univ _)
    dsimp only [f] at hvb
    rw [rowPtolemyDet_map] at hvb
    have hcons : (fun i => (Fin.cons (α := fun _ => Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K))
        (dropLastRowCol0 Xmat)
        (fun j => (dropLastRowCol0 (v j).val).map MvPolynomial.C) i).map
        (MvPolynomial.eval (fun rc => M rc.1 rc.2))) =
      fun i => dropLastRowCol0 (Fin.cons (α := fun _ => GL (Fin (n + 1)) K) g v i).val := by
      ext i r c
      cases i using Fin.cases with
      | zero =>
        change MvPolynomial.eval (fun rc : Fin (n + 1) × Fin (n + 1) => M rc.1 rc.2)
          (MvPolynomial.X (r.castSucc, c.succ)) = M r.castSucc c.succ
        exact MvPolynomial.eval_X _
      | succ j =>
        change MvPolynomial.eval (fun rc : Fin (n + 1) × Fin (n + 1) => M rc.1 rc.2)
          (MvPolynomial.C (dropLastRowCol0 (v j).val r c)) = dropLastRowCol0 (v j).val r c
        exact MvPolynomial.eval_C _
    rwa [hcons] at hvb

/-- Project `g : GL (Fin (n + 1)) K` to `GL (Fin n) K` via `dropLastRowCol0` when invertible. -/
def piGL {K : Type} [Field K] {n : ℕ} (g : GL (Fin (n + 1)) K) : GL (Fin n) K :=
  by
    classical
    exact if h : (dropLastRowCol0 g.val).det ≠ 0 then
      Matrix.nonsingInvUnit (dropLastRowCol0 g.val) (isUnit_iff_ne_zero.mpr h)
    else 1

lemma piGL_val_of_det_ne_zero {K : Type} [Field K] {n : ℕ} (g : GL (Fin (n + 1)) K)
    (h : (dropLastRowCol0 g.val).det ≠ 0) :
    (piGL g).val = dropLastRowCol0 g.val := by
  classical
  unfold piGL
  rw [dite_eq_left h]
  rfl

lemma isStabGeneric_det_drop {K : Type} [Field K] {n k : ℕ}
    (g : Fin (k + 1) → GL (Fin (n + 1)) K) (hg : IsStabGeneric g) (i : Fin (k + 1)) :
    (dropLastRowCol0 (g i).val).det ≠ 0 := by
  let bi : Fin (k + 1) → ℕ := fun j => if j = i then n else 0
  have hbi : ∑ j, bi j = n := by simp [bi]
  have hmat : rowPtolemyMatrix (fun j => dropLastRowCol0 (g j).val) bi hbi =
      dropLastRowCol0 (g i).val := by
    ext r c
    have hpre : prefixSum bi i = 0 := by
      unfold prefixSum
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [bi, ne_of_lt (Finset.mem_filter.mp hj).2]
    have hsymm : (sigmaFinEquiv bi hbi).symm r = ⟨i, ⟨r.val, by simp [bi]⟩⟩ := by
      apply (sigmaFinEquiv bi hbi).symm_apply_eq.mpr
      apply Fin.ext
      change r.val = prefixSum bi i + r.val
      rw [hpre, zero_add]
    rw [rowPtolemyMatrix_apply_of_symm _ bi hbi r c _ hsymm]
  have hne := hg.2 bi hbi
  rwa [rowPtolemyDet, hmat] at hne

lemma piGL_isGeneric {K : Type} [Field K] {n k : ℕ}
    (g : Fin (k + 1) → GL (Fin (n + 1)) K) (hg : IsStabGeneric g) :
    IsGeneric (piGL ∘ g) := by
  intro b hb
  have heq : (fun i => (piGL (g i)).val) = (fun i => dropLastRowCol0 (g i).val) := by
    ext i r c
    exact congrFun (congrFun (piGL_val_of_det_ne_zero (g i) (isStabGeneric_det_drop g hg i)) r) c
  change rowPtolemyDet (fun i => (piGL (g i)).val) b hb ≠ 0
  rw [heq]
  exact hg.2 b hb

lemma piGL_mul_blockOne {K : Type} [Field K] {n : ℕ}
    (g : GL (Fin (n + 1)) K) (hg : (dropLastRowCol0 g.val).det ≠ 0)
    (p : Kˣ × GL (Fin n) K) :
    piGL (g * blockOne K n p) = piGL g * p.2 := by
  have hdrop : dropLastRowCol0 (g * blockOne K n p).val = dropLastRowCol0 g.val * p.2.val :=
    dropLastRowCol0_mul_blockOne g.val p.1.val p.2.val
  have hdet : (dropLastRowCol0 (g * blockOne K n p).val).det ≠ 0 := by
    rw [hdrop, Matrix.det_mul]
    exact mul_ne_zero hg p.2.det_ne_zero
  apply Units.ext
  rw [piGL_val_of_det_ne_zero _ hdet, hdrop, Units.val_mul, piGL_val_of_det_ne_zero _ hg]

/-- Key non-vanishing for `(1, g_0, ..., g_k)` whenever `t 0 ≤ 1` and `g` is `IsStabGeneric`. -/
lemma rowPtolemyDet_cons_one_ne_zero {K : Type} [Field K] {n k : ℕ}
    (g : Fin (k + 1) → GL (Fin (n + 1)) K) (hg : IsStabGeneric g)
    (t : Fin (k + 2) → ℕ) (ht : ∑ i, t i = n + 1) (ht0 : t 0 ≤ 1) :
    rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (fun i => (g i).val)) t ht ≠ 0 := by
  by_cases h0 : t 0 = 0
  · have ht' : ∑ i : Fin (k + 1), t i.succ = n + 1 := by
      rw [Fin.sum_univ_succ, h0, zero_add] at ht; exact ht
    have hteq : t = insertZero 0 (fun i => t i.succ) := by
      ext i; cases i using Fin.cases with
      | zero => simp [insertZero_self, h0]
      | succ j => rw [show j.succ = (0 : Fin (k + 2)).succAbove j from rfl, insertZero_succAbove]; rfl
    have hdet : rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (fun i => (g i).val)) t ht =
        rowPtolemyDet (fun i => (g i).val) (fun i => t i.succ) ht' := by
      have hface := rowPtolemyDet_face
        (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (fun i => (g i).val)) 0
        (fun i => t i.succ) ht'
      have hcomp : Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (fun i => (g i).val) ∘ (0 : Fin (k + 2)).succAbove =
          fun i => (g i).val := by ext i r c; rfl
      rw [hcomp] at hface
      rw [hface]
      congr 1
    rw [hdet]
    exact hg.1 _ _
  · have h1 : t 0 = 1 := by omega
    have hb : ∑ i : Fin (k + 1), t i.succ = n := by
      rw [Fin.sum_univ_succ, h1] at ht; omega
    have hteq : t = Fin.cons 1 (fun i => t i.succ) := by
      ext i; cases i using Fin.cases with
      | zero => simp [h1]
      | succ j => simp
    have hdet : rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (fun i => (g i).val)) t ht =
        rowPtolemyDet (fun i => dropLastRowCol0 (g i).val) (fun i => t i.succ) hb := by
      have hc := rowPtolemyDet_cons_one (fun i => (g i).val) (fun i => t i.succ) hb
      rw [← hc]
      congr 1
    rw [hdet]
    exact hg.2 _ _

/-- Scaling law for `(1, g * blockOne(a, B))` when `t 0 ≤ 1`. -/
lemma rowPtolemyDet_cons_one_mul_blockOne {K : Type} [Field K] {n k : ℕ}
    (g : Fin (k + 1) → GL (Fin (n + 1)) K) (p : Kˣ × GL (Fin n) K)
    (t : Fin (k + 2) → ℕ) (ht : ∑ i, t i = n + 1) (ht0 : t 0 ≤ 1) :
    rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
      (fun i => (g i * blockOne K n p).val)) t ht =
    rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
      (fun i => (g i).val)) t ht *
    (if t 0 = 0 then (blockOne K n p).val.det else p.2.val.det) := by
  by_cases h0 : t 0 = 0
  · rw [ite_eq_left h0]
    have ht' : ∑ i : Fin (k + 1), t i.succ = n + 1 := by
      rw [Fin.sum_univ_succ, h0, zero_add] at ht; exact ht
    have hteq : t = insertZero 0 (fun i => t i.succ) := by
      ext i; cases i using Fin.cases with
      | zero => simp [insertZero_self, h0]
      | succ j => rw [show j.succ = (0 : Fin (k + 2)).succAbove j from rfl, insertZero_succAbove]; rfl
    have h1 : rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        (fun i => (g i * blockOne K n p).val)) t ht =
        rowPtolemyDet (fun i => (g i * blockOne K n p).val) (fun i => t i.succ) ht' := by
      have hf := rowPtolemyDet_face (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        (fun i => (g i * blockOne K n p).val)) 0 (fun i => t i.succ) ht'
      rw [show Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        (fun i => (g i * blockOne K n p).val) ∘ (0 : Fin (k + 2)).succAbove =
        fun i => (g i * blockOne K n p).val from by ext i r c; rfl] at hf
      rw [hf]; congr 1
    have h2 : rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        (fun i => (g i).val)) t ht =
        rowPtolemyDet (fun i => (g i).val) (fun i => t i.succ) ht' := by
      have hf := rowPtolemyDet_face (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        (fun i => (g i).val)) 0 (fun i => t i.succ) ht'
      rw [show Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        (fun i => (g i).val) ∘ (0 : Fin (k + 2)).succAbove =
        fun i => (g i).val from by ext i r c; rfl] at hf
      rw [hf]; congr 1
    rw [h1, h2]
    exact rowPtolemyDet_mul (fun i => (g i).val) (blockOne K n p).val (fun i => t i.succ) ht'
  · rw [ite_eq_right h0]
    have h1 : t 0 = 1 := by omega
    have hb : ∑ i : Fin (k + 1), t i.succ = n := by
      rw [Fin.sum_univ_succ, h1] at ht; omega
    have hteq : t = Fin.cons 1 (fun i => t i.succ) := by
      ext i; cases i using Fin.cases with
      | zero => simp [h1]
      | succ j => simp
    have hd1 : rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        (fun i => (g i * blockOne K n p).val)) t ht =
        rowPtolemyDet (fun i => dropLastRowCol0 (g i * blockOne K n p).val) (fun i => t i.succ) hb := by
      rw [← rowPtolemyDet_cons_one]; congr 1
    have hd2 : rowPtolemyDet (Fin.cons (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
        (fun i => (g i).val)) t ht =
        rowPtolemyDet (fun i => dropLastRowCol0 (g i).val) (fun i => t i.succ) hb := by
      rw [← rowPtolemyDet_cons_one]; congr 1
    rw [hd1, hd2]
    have hmul : (fun i => dropLastRowCol0 (g i * blockOne K n p).val) =
        fun i => dropLastRowCol0 (g i).val * p.2.val := by
      ext i r c; exact congrFun (congrFun (dropLastRowCol0_mul_blockOne (g i).val p.1.val p.2.val) r) c
    rw [hmul, rowPtolemyDet_mul]

/-- The GTZ Lemma 5.6 homotopy 2-cochain `P : (Fin 3 → GL (Fin (n + 1)) K) → PreBloch K`
defined for `n ≥ 1` by summing cross-ratios of `(1, g 0, g 1, g 2)` over `α ∈ LatticeIdx 2 (n - 1)`
with `0`-th coordinate `0`. -/
private def stabCrossRatio3 {K : Type} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin 3 → GL (Fin (n + 1)) K) (hg : IsStabGeneric g)
    (α : LatticeIdx 2 (n - 1)) : Punc K :=
  let gI : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) K := Fin.cons 1 (fun i => (g i).val)
  let α₀ : Fin 4 → ℕ := insertZero 0 (fun i => (α.1 i).val)
  have hα₀ : ∑ m, α₀ m + 2 = n + 1 := by
    dsimp [α₀]; rw [sum_insertZero, α.2]; omega
  let c (i j : Fin 4) : K :=
    rowPtolemyDet gI (fun m => α₀ m + unitIdx i m + unitIdx j m)
      (sum_add_two_unitIdx α₀ hα₀ i j)
  have hne : ∀ (i j : Fin 4), i < j → c i j ≠ 0 := fun i j hij =>
    rowPtolemyDet_cons_one_ne_zero g hg _ _ (by
      have h0 : α₀ 0 = 0 := insertZero_self 0 _
      have hj0 : (0 : Fin 4) ≠ j := ne_of_lt (lt_of_le_of_lt (Fin.zero_le i) hij)
      dsimp [unitIdx]; simp [h0, hj0]; split_ifs <;> omega)
  ptolemyCrossRatio (c 0 1) (c 0 2) (c 0 3) (c 1 2) (c 1 3) (c 2 3)
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
    (rowPtolemyDet_plucker (by omega) gI α₀ hα₀ id strictMono_id)

private def stabP {K : Type} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin 3 → GL (Fin (n + 1)) K) : PreBloch K :=
  by
    classical
    exact if hg : IsStabGeneric g then
      ∑ α : LatticeIdx 2 (n - 1), Finsupp.single (stabCrossRatio3 hn g hg α) (1 : ℚ)
    else 0

private lemma stabP_mul_blockOne {K : Type} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin 3 → GL (Fin (n + 1)) K) (p : Kˣ × GL (Fin n) K) (hg : IsStabGeneric g) :
    stabP hn (fun i => g i * blockOne K n p) = stabP hn g := by
  classical
  unfold stabP
  rw [dite_eq_left (isStabGeneric_mul_blockOne g p hg), dite_eq_left hg]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  apply Subtype.ext
  change (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) =
    (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _)
  rw [rowPtolemyDet_cons_one_mul_blockOne g p _ _ (by simp [insertZero_self, unitIdx]),
      rowPtolemyDet_cons_one_mul_blockOne g p _ _ (by simp [insertZero_self, unitIdx]),
      rowPtolemyDet_cons_one_mul_blockOne g p _ _ (by simp [insertZero_self, unitIdx]),
      rowPtolemyDet_cons_one_mul_blockOne g p _ _ (by simp [insertZero_self, unitIdx])]
  have hd1 : (blockOne K n p).val.det ≠ 0 := (blockOne K n p).det_ne_zero
  have hd2 : p.2.val.det ≠ 0 := p.2.det_ne_zero
  simp only [insertZero_self, unitIdx, zero_add, add_zero, ↓reduceIte,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    one_ne_zero]
  field_simp [hd1, hd2]

/-- GTZ Lemma 5.6 coboundary identity on `D_3(n)` for `n ≥ 1`. -/
private lemma stab_coboundary {K : Type} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin 4 → GL (Fin (n + 1)) K) (hg : IsStabGeneric g) :
    gtzJ3 (by omega : 2 ≤ n + 1) g -
      (if hn2 : 2 ≤ n then gtzJ3 hn2 (piGL ∘ g) else 0) -
      (∑ q : Fin 4, (Cx.sign q.val : ℚ) • stabP hn (g ∘ q.succAbove)) ∈ fiveTermPre K := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let gI : Fin 5 → Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K := Fin.cons 1 (fun i => (g i).val)
  let subZ (α : LatticeIdx 3 m) (p : Fin 5) : Punc K :=
    let α₀ : Fin 5 → ℕ := insertZero 0 (fun r => (α.1 r).val)
    have hα₀ : ∑ r, α₀ r + 2 = m + 1 + 1 := by dsimp [α₀]; rw [sum_insertZero, α.2]
    let u := p.succAbove
    let c (i j : Fin 4) : K :=
      rowPtolemyDet gI (fun r => α₀ r + unitIdx (u i) r + unitIdx (u j) r)
        (sum_add_two_unitIdx α₀ hα₀ (u i) (u j))
    have hne : ∀ (i j : Fin 4), i < j → c i j ≠ 0 := fun i j hij =>
      rowPtolemyDet_cons_one_ne_zero g hg _ _ (by
        have h0 : α₀ 0 = 0 := insertZero_self 0 _
        have hj0 : (0 : Fin 5) ≠ u j :=
          ne_of_lt (lt_of_le_of_lt (Fin.zero_le (u i)) (Fin.succAbove_lt_succAbove_iff.mpr hij))
        dsimp [unitIdx]; simp [h0, hj0]; split_ifs <;> omega)
    ptolemyCrossRatio (c 0 1) (c 0 2) (c 0 3) (c 1 2) (c 1 3) (c 2 3)
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
      (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
      (rowPtolemyDet_plucker (by omega) gI α₀ hα₀ u (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h))
  -- 1. For each α, ∑ p : Fin 5, sign p • [subZ α p] ∈ fiveTermPre K (I3Bhat)
  have h5_alpha : ∀ α : LatticeIdx 3 m,
      (∑ p : Fin 5, (Cx.sign p.val : ℚ) • Finsupp.single (subZ α p) (1 : ℚ)) ∈ fiveTermPre K := by
    intro α
    rw [Fin.sum_univ_five]
    have h0 : Cx.sign (0 : Fin 5).val = 1 := by decide
    have h1 : Cx.sign (1 : Fin 5).val = -1 := by decide
    have h2 : Cx.sign (2 : Fin 5).val = 1 := by decide
    have h3 : Cx.sign (3 : Fin 5).val = -1 := by decide
    have h4 : Cx.sign (4 : Fin 5).val = 1 := by decide
    simp only [h0, h1, h2, h3, h4, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    have hrew : Finsupp.single (subZ α 0) (1 : ℚ) + -Finsupp.single (subZ α 1) 1 +
        Finsupp.single (subZ α 2) 1 + -Finsupp.single (subZ α 3) 1 + Finsupp.single (subZ α 4) 1 =
      Finsupp.single (subZ α 0) 1 - Finsupp.single (subZ α 1) 1 +
        Finsupp.single (subZ α 2) 1 - Finsupp.single (subZ α 3) 1 + Finsupp.single (subZ α 4) 1 := by abel
    rw [hrew]
    let α₀ : Fin 5 → ℕ := insertZero 0 (fun r => (α.1 r).val)
    have hα₀ : ∑ r, α₀ r + 2 = m + 1 + 1 := by dsimp [α₀]; rw [sum_insertZero, α.2]
    let c (i j : Fin 5) : K :=
      rowPtolemyDet gI (fun r => α₀ r + unitIdx i r + unitIdx j r)
        (sum_add_two_unitIdx α₀ hα₀ i j)
    have hc : ∀ (i j : Fin 5), i < j → c i j ≠ 0 := fun i j hij =>
      rowPtolemyDet_cons_one_ne_zero g hg _ _ (by
        have h0' : α₀ 0 = 0 := insertZero_self 0 _
        have hj0 : (0 : Fin 5) ≠ j := ne_of_lt (lt_of_le_of_lt (Fin.zero_le i) hij)
        dsimp [unitIdx]; simp [h0', hj0]; split_ifs <;> omega)
    have hpl0 := rowPtolemyDet_plucker (by omega) gI α₀ hα₀ (0 : Fin 5).succAbove (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h)
    have hpl1 := rowPtolemyDet_plucker (by omega) gI α₀ hα₀ (1 : Fin 5).succAbove (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h)
    refine fiveTerm_of_ratios _ _ _ _ _ ?_ ?_ ?_
    · change (c 0 4 * c 1 3) / (c 0 3 * c 1 4) =
        ((c 0 4 * c 2 3) / (c 0 3 * c 2 4)) / ((c 1 4 * c 2 3) / (c 1 3 * c 2 4))
      field_simp [hc 0 3 (by decide), hc 1 4 (by decide), hc 2 4 (by decide),
        hc 1 3 (by decide), hc 2 3 (by decide)]
    · change (c 0 4 * c 1 2) / (c 0 2 * c 1 4) =
        (1 - ((c 1 4 * c 2 3) / (c 1 3 * c 2 4))⁻¹) / (1 - ((c 0 4 * c 2 3) / (c 0 3 * c 2 4))⁻¹)
      have h0' : c 1 4 * c 2 3 - c 1 3 * c 2 4 = -(c 1 2 * c 3 4) := by
        change c 1 4 * c 2 3 + c 1 2 * c 3 4 = c 1 3 * c 2 4 at hpl0; linear_combination hpl0
      have h1' : c 0 4 * c 2 3 - c 0 3 * c 2 4 = -(c 0 2 * c 3 4) := by
        change c 0 4 * c 2 3 + c 0 2 * c 3 4 = c 0 3 * c 2 4 at hpl1; linear_combination hpl1
      rw [inv_div, inv_div]
      have hd0 : 1 - (c 0 3 * c 2 4) / (c 0 4 * c 2 3) = -(c 0 2 * c 3 4) / (c 0 4 * c 2 3) := by
        field_simp [hc 0 4 (by decide), hc 2 3 (by decide)]; linear_combination h1'
      have hd1 : 1 - (c 1 3 * c 2 4) / (c 1 4 * c 2 3) = -(c 1 2 * c 3 4) / (c 1 4 * c 2 3) := by
        field_simp [hc 1 4 (by decide), hc 2 3 (by decide)]; linear_combination h0'
      rw [hd0, hd1]
      field_simp [hc 0 2 (by decide), hc 1 4 (by decide), hc 0 4 (by decide),
        hc 2 3 (by decide), hc 3 4 (by decide)]
    · change (c 0 3 * c 1 2) / (c 0 2 * c 1 3) =
        (1 - (c 1 4 * c 2 3) / (c 1 3 * c 2 4)) / (1 - (c 0 4 * c 2 3) / (c 0 3 * c 2 4))
      have h0' : c 1 3 * c 2 4 - c 1 4 * c 2 3 = c 1 2 * c 3 4 := by
        change c 1 4 * c 2 3 + c 1 2 * c 3 4 = c 1 3 * c 2 4 at hpl0; linear_combination -hpl0
      have h1' : c 0 3 * c 2 4 - c 0 4 * c 2 3 = c 0 2 * c 3 4 := by
        change c 0 4 * c 2 3 + c 0 2 * c 3 4 = c 0 3 * c 2 4 at hpl1; linear_combination -hpl1
      have hd0 : 1 - (c 0 4 * c 2 3) / (c 0 3 * c 2 4) = (c 0 2 * c 3 4) / (c 0 3 * c 2 4) := by
        field_simp [hc 0 3 (by decide), hc 2 4 (by decide)]; linear_combination h1'
      have hd1 : 1 - (c 1 4 * c 2 3) / (c 1 3 * c 2 4) = (c 1 2 * c 3 4) / (c 1 3 * c 2 4) := by
        field_simp [hc 1 3 (by decide), hc 2 4 (by decide)]; linear_combination h0'
      rw [hd0, hd1]
      field_simp [hc 0 2 (by decide), hc 1 3 (by decide), hc 0 3 (by decide),
        hc 2 4 (by decide), hc 3 4 (by decide)]
  have hsum_in : (∑ α : LatticeIdx 3 m, ∑ p : Fin 5,
      (Cx.sign p.val : ℚ) • Finsupp.single (subZ α p) (1 : ℚ)) ∈ fiveTermPre K :=
    Submodule.sum_mem _ fun α _ => h5_alpha α
  -- 2. Split p = 0 vs p = q.succ
  have hsplit0 : (∑ α : LatticeIdx 3 m, ∑ p : Fin 5,
      (Cx.sign p.val : ℚ) • Finsupp.single (subZ α p) (1 : ℚ)) =
      gtzJ3 (by omega : 2 ≤ m + 1 + 1) g -
      ∑ α : LatticeIdx 3 m, ∑ q : Fin 4,
        (Cx.sign q.val : ℚ) • Finsupp.single (subZ α q.succ) (1 : ℚ) := by
    have h0_eq : ∀ α : LatticeIdx 3 m,
        subZ α 0 = gtzCrossRatio (by omega : 2 ≤ m + 1 + 1) g hg.1 α := by
      intro α
      apply Subtype.ext
      have hdet : ∀ (i j : Fin 4),
          rowPtolemyDet gI
            (fun r => insertZero 0 (fun s => (α.1 s).val) r +
              unitIdx ((0 : Fin 5).succAbove i) r + unitIdx ((0 : Fin 5).succAbove j) r)
            (sum_add_two_unitIdx _ (by rw [sum_insertZero, α.2]) _ _) =
          rowPtolemyDet (fun s => (g s).val)
            (fun s => (α.1 s).val + unitIdx i s + unitIdx j s)
            (sum_add_two_unitIdx _ (by rw [α.2]) i j) := by
        intro i j
        have hf := rowPtolemyDet_face gI 0 (fun s => (α.1 s).val + unitIdx i s + unitIdx j s)
          (sum_add_two_unitIdx _ (by rw [α.2]) i j)
        rw [show gI ∘ (0 : Fin 5).succAbove = fun s => (g s).val from by ext s a b; rfl] at hf
        rw [hf]; congr 1; ext r
        cases r using Fin.cases with
        | zero => simp [insertZero_self, unitIdx, (Fin.succ_ne_zero _).symm]
        | succ s =>
          rw [show s.succ = (0 : Fin 5).succAbove s from rfl, insertZero_succAbove, insertZero_succAbove]
          simp [unitIdx, Fin.succ_inj]
      change (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) =
        (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _)
      rw [hdet 0 3, hdet 1 2, hdet 0 2, hdet 1 3]
    conv_lhs => arg 2; ext α; rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [gtzJ3_of_generic _ g hg.1]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hs0 : (Cx.sign (0 : Fin 5).val : ℚ) = 1 := by decide
      rw [hs0, one_smul, h0_eq α]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fin.val_succ, cx_sign_succ, Int.cast_neg, neg_smul]
  -- 3. Identify the α q = 0 part with ∑ q, sign q • stabP (g ∘ q.succAbove)
  have hP_eq : (∑ q : Fin 4, (Cx.sign q.val : ℚ) • stabP hn (g ∘ q.succAbove)) =
      ∑ q : Fin 4, (Cx.sign q.val : ℚ) •
        ∑ α' : LatticeIdx 2 m, Finsupp.single (subZ (latticeInsertZero q α') q.succ) (1 : ℚ) := by
    classical
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    unfold stabP
    rw [dite_eq_left (isStabGeneric_face g q hg)]
    refine Finset.sum_congr rfl fun α' _ => ?_
    congr 1
    apply Subtype.ext
    have hdet : ∀ (i j : Fin 4),
        rowPtolemyDet (Fin.cons 1 (fun r => ((g ∘ q.succAbove) r).val))
          (fun r => insertZero 0 (fun s => (α'.1 s).val) r + unitIdx i r + unitIdx j r)
          (by rw [sum_add_two_unitIdx _ (by rw [sum_insertZero, α'.2]) i j]; omega) =
        rowPtolemyDet gI
          (fun r => insertZero 0 (fun s => ((latticeInsertZero q α').1 s).val) r +
            unitIdx (q.succ.succAbove i) r + unitIdx (q.succ.succAbove j) r)
          (by rw [sum_add_two_unitIdx _ (by rw [sum_insertZero, (latticeInsertZero q α').2])
            (q.succ.succAbove i) (q.succ.succAbove j)]; omega) := by
      intro i j
      have hcomp : gI ∘ q.succ.succAbove = Fin.cons 1 (fun r => ((g ∘ q.succAbove) r).val) :=
        Tuple.insert_succ 1 (fun r => (g r).val) q
      rw [← hcomp, rowPtolemyDet_face]
      congr 1; ext r
      by_cases hr : r = q.succ
      · subst hr
        rw [insertZero_self, show q.succ = (0 : Fin 5).succAbove q from rfl, insertZero_succAbove]
        change 0 = insertZero q (fun s => (α'.1 s).val) q +
          unitIdx (q.succ.succAbove i) q.succ + unitIdx (q.succ.succAbove j) q.succ
        rw [insertZero_self]
        simp [unitIdx, (Fin.succAbove_ne q.succ i).symm, (Fin.succAbove_ne q.succ j).symm]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hr
        rw [insertZero_succAbove]
        cases a using Fin.cases with
        | zero =>
          have hs0 : q.succ.succAbove 0 = 0 := by
            ext; simp [Fin.succAbove]
          rw [hs0, insertZero_self, insertZero_self]
          have h0i : (0 : Fin 5) = q.succ.succAbove i ↔ (0 : Fin 4) = i := by
            rw [← hs0]; exact Fin.succAbove_right_injective.eq_iff
          have h0j : (0 : Fin 5) = q.succ.succAbove j ↔ (0 : Fin 4) = j := by
            rw [← hs0]; exact Fin.succAbove_right_injective.eq_iff
          simp [unitIdx, h0i, h0j]
        | succ s =>
          have hsr : q.succ.succAbove s.succ = (q.succAbove s).succ := by
            ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
          rw [hsr, show s.succ = (0 : Fin 4).succAbove s from rfl, insertZero_succAbove,
              show (q.succAbove s).succ = (0 : Fin 5).succAbove (q.succAbove s) from rfl, insertZero_succAbove]
          rw [show (0 : Fin 4).succAbove s = s.succ from rfl,
              show (0 : Fin 5).succAbove (q.succAbove s) = q.succ.succAbove s.succ from hsr.symm]
          change (α'.1 s).val + unitIdx i s.succ + unitIdx j s.succ =
            insertZero q (fun t => (α'.1 t).val) (q.succAbove s) +
              unitIdx (q.succ.succAbove i) (q.succ.succAbove s.succ) +
              unitIdx (q.succ.succAbove j) (q.succ.succAbove s.succ)
          rw [insertZero_succAbove]
          simp only [unitIdx, Fin.succAbove_right_injective.eq_iff]
    change (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) =
      (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _)
    rw [hdet 0 3, hdet 1 2, hdet 0 2, hdet 1 3]
  -- 4. Split by m = 0 (n = 1) vs m = m' + 1 (n = m' + 2)
  cases m with
  | zero =>
    -- n = 1: ¬ 2 ≤ 1, and deltaJ_split_zero kills the difference!
    rw [dite_eq_right (by decide : ¬ 2 ≤ 1), sub_zero]
    rw [hsplit0] at hsum_in
    have h0 := deltaJ_split_zero (k := 2) (fun α q => Finsupp.single (subZ α q.succ) (1 : ℚ))
    have heq : (∑ α : LatticeIdx 3 0, ∑ q : Fin 4,
        (Cx.sign q.val : ℚ) • Finsupp.single (subZ α q.succ) (1 : ℚ)) =
      ∑ q : Fin 4, (Cx.sign q.val : ℚ) • stabP hn (g ∘ q.succAbove) := by
      rw [hP_eq]; exact sub_eq_zero.mp h0
    rwa [heq] at hsum_in
  | succ m' =>
    -- n = m' + 2 ≥ 2: use deltaJ_split_succ + GTZ Lemma 5.2 (beta4 on gI)!
    have hn2 : 2 ≤ m' + 2 := by omega
    rw [dite_eq_left hn2]
    rw [hsplit0] at hsum_in
    have hsucc := deltaJ_split_succ (k := 2) (m' := m')
      (fun α q => Finsupp.single (subZ α q.succ) (1 : ℚ))
    rw [← hP_eq] at hsucc
    -- For each β ∈ LatticeIdx 3 m', the β-sum of subZ (β + e_q) q.succ differs from [z_β(piGL ∘ g)]
    -- by a 5-term relation (GTZ Lemma 5.2 on gI with β₀ = (0, β))!
    have hbeta : ∀ β : LatticeIdx 3 m',
        Finsupp.single (gtzCrossRatio hn2 (piGL ∘ g) (piGL_isGeneric g hg) β) (1 : ℚ) -
          ∑ q : Fin 4, (Cx.sign q.val : ℚ) •
            Finsupp.single (subZ (latticeAddOne q β) q.succ) (1 : ℚ) ∈ fiveTermPre K := by
      intro β
      rw [Fin.sum_univ_four]
      have h0 : (Cx.sign (0 : Fin 4).val : ℚ) = 1 := by decide
      have h1 : (Cx.sign (1 : Fin 4).val : ℚ) = -1 := by decide
      have h2 : (Cx.sign (2 : Fin 4).val : ℚ) = 1 := by decide
      have h3 : (Cx.sign (3 : Fin 4).val : ℚ) = -1 := by decide
      rw [h0, h1, h2, h3, one_smul, one_smul, neg_one_smul ℚ, neg_one_smul ℚ]
      have hrew : Finsupp.single (gtzCrossRatio hn2 (piGL ∘ g) (piGL_isGeneric g hg) β) (1 : ℚ) -
          (Finsupp.single (subZ (latticeAddOne 0 β) (Fin.succ 0)) 1 +
            -Finsupp.single (subZ (latticeAddOne 1 β) (Fin.succ 1)) 1 +
            Finsupp.single (subZ (latticeAddOne 2 β) (Fin.succ 2)) 1 +
            -Finsupp.single (subZ (latticeAddOne 3 β) (Fin.succ 3)) 1) =
        Finsupp.single (gtzCrossRatio hn2 (piGL ∘ g) (piGL_isGeneric g hg) β) 1 -
          Finsupp.single (subZ (latticeAddOne 0 β) (Fin.succ 0)) 1 +
          Finsupp.single (subZ (latticeAddOne 1 β) (Fin.succ 1)) 1 -
          Finsupp.single (subZ (latticeAddOne 2 β) (Fin.succ 2)) 1 +
          Finsupp.single (subZ (latticeAddOne 3 β) (Fin.succ 3)) 1 := by abel
      rw [hrew]
      let β₀ : Fin 5 → ℕ := insertZero 0 (fun r => (β.1 r).val)
      have hβ₀ : ∑ r, β₀ r + 3 = m' + 3 := by dsimp [β₀]; rw [sum_insertZero, β.2]
      let d (a b c : Fin 5) : K :=
        rowPtolemyDet gI (fun r => β₀ r + unitIdx a r + unitIdx b r + unitIdx c r)
          (by simp only [Finset.sum_add_distrib, sum_unitIdx]; omega)
      have hd_ne : ∀ (a b c : Fin 5), a < b → b < c → d a b c ≠ 0 := fun a b c hab hbc =>
        rowPtolemyDet_cons_one_ne_zero g hg _ _ (by
          have h0' : β₀ 0 = 0 := insertZero_self 0 _
          have hb0 : (0 : Fin 5) ≠ b := ne_of_lt (lt_of_le_of_lt (Fin.zero_le a) hab)
          have hc0 : (0 : Fin 5) ≠ c := ne_of_lt (lt_of_le_of_lt (Fin.zero_le b) hbc)
          dsimp [unitIdx]; simp [h0', hb0, hc0]; split_ifs <;> omega)
      have hd_comm : ∀ a b c a' b' c' : Fin 5,
          (∀ r, unitIdx a r + unitIdx b r + unitIdx c r = unitIdx a' r + unitIdx b' r + unitIdx c' r) →
          d a b c = d a' b' c' := by
        intro a b c a' b' c' h; dsimp only [d]; congr 1; ext r; have := h r; omega
      have hz0_det : ∀ (i j : Fin 4),
          rowPtolemyDet (fun m => ((piGL ∘ g) m).val)
            (fun m => (fun r => (β.1 r).val) m + unitIdx i m + unitIdx j m)
            (sum_add_two_unitIdx _ (by rw [β.2]) i j) = d 0 i.succ j.succ := by
        intro i j
        have hpi : (fun m => ((piGL ∘ g) m).val) = fun r => dropLastRowCol0 (g r).val := by
          ext r a b
          exact congrFun (congrFun (piGL_val_of_det_ne_zero (g r) (isStabGeneric_det_drop g hg r)) a) b
        rw [hpi, ← rowPtolemyDet_cons_one]
        dsimp only [d, β₀]
        congr 1; ext r
        cases r using Fin.cases with
        | zero => simp [insertZero_self, unitIdx, (Fin.succ_ne_zero _).symm]
        | succ s =>
          rw [show s.succ = (0 : Fin 5).succAbove s from rfl, insertZero_succAbove]
          simp [unitIdx, Fin.succ_inj]
      have hsub_det : ∀ (q : Fin 4) (i j : Fin 4),
          rowPtolemyDet gI
            (fun r => insertZero 0 (fun s => ((latticeAddOne q β).1 s).val) r +
              unitIdx (q.succ.succAbove i) r + unitIdx (q.succ.succAbove j) r)
            (sum_add_two_unitIdx _ (by rw [sum_insertZero, (latticeAddOne q β).2]) _ _) =
          d q.succ (q.succ.succAbove i) (q.succ.succAbove j) := by
        intro q i j
        dsimp only [d, β₀]; congr 1; ext r
        cases r using Fin.cases with
        | zero => simp [insertZero_self, unitIdx, (Fin.succ_ne_zero _).symm]
        | succ s =>
          rw [show s.succ = (0 : Fin 5).succAbove s from rfl, insertZero_succAbove, insertZero_succAbove]
          simp [latticeAddOne, unitIdx, Fin.succ_inj]
      have hpl0 := rowPtolemyDet_plucker (by omega) gI
        (fun r => β₀ r + unitIdx 0 r) (by simp [Finset.sum_add_distrib, sum_unitIdx]; omega)
        (0 : Fin 5).succAbove (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h)
      have hpl1 := rowPtolemyDet_plucker (by omega) gI
        (fun r => β₀ r + unitIdx 1 r) (by simp [Finset.sum_add_distrib, sum_unitIdx]; omega)
        (1 : Fin 5).succAbove (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h)
      have e_014 : d 1 0 4 = d 0 1 4 := hd_comm 1 0 4 0 1 4 (by intro r; omega)
      have e_013 : d 1 0 3 = d 0 1 3 := hd_comm 1 0 3 0 1 3 (by intro r; omega)
      have e_012 : d 1 0 2 = d 0 1 2 := hd_comm 1 0 2 0 1 2 (by intro r; omega)
      have e_024 : d 2 0 4 = d 0 2 4 := hd_comm 2 0 4 0 2 4 (by intro r; omega)
      have e_123 : d 2 1 3 = d 1 2 3 := hd_comm 2 1 3 1 2 3 (by intro r; omega)
      have e_023 : d 2 0 3 = d 0 2 3 := hd_comm 2 0 3 0 2 3 (by intro r; omega)
      have e_124 : d 2 1 4 = d 1 2 4 := hd_comm 2 1 4 1 2 4 (by intro r; omega)
      have e_034 : d 3 0 4 = d 0 3 4 := hd_comm 3 0 4 0 3 4 (by intro r; omega)
      have e_123' : d 3 1 2 = d 1 2 3 := hd_comm 3 1 2 1 2 3 (by intro r; omega)
      have e_023' : d 3 0 2 = d 0 2 3 := hd_comm 3 0 2 0 2 3 (by intro r; omega)
      have e_134 : d 3 1 4 = d 1 3 4 := hd_comm 3 1 4 1 3 4 (by intro r; omega)
      have e_034' : d 4 0 3 = d 0 3 4 := hd_comm 4 0 3 0 3 4 (by intro r; omega)
      have e_124' : d 4 1 2 = d 1 2 4 := hd_comm 4 1 2 1 2 4 (by intro r; omega)
      have e_024' : d 4 0 2 = d 0 2 4 := hd_comm 4 0 2 0 2 4 (by intro r; omega)
      have e_134' : d 4 1 3 = d 1 3 4 := hd_comm 4 1 3 1 3 4 (by intro r; omega)
      have hpl0' : d 0 1 4 * d 0 2 3 + d 0 1 2 * d 0 3 4 = d 0 1 3 * d 0 2 4 := hpl0
      have hpl1' : d 0 1 4 * d 1 2 3 + d 0 1 2 * d 1 3 4 = d 0 1 3 * d 1 2 4 := by
        have h : d 1 0 4 * d 1 2 3 + d 1 0 2 * d 1 3 4 = d 1 0 3 * d 1 2 4 := hpl1
        rwa [e_014, e_012, e_013] at h
      refine fiveTerm_of_ratios _ _ _ _ _ ?_ ?_ ?_
      · change (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _) / (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _) =
          ((rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _) / (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _)) /
          ((rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _))
        rw [hsub_det 1 0 3, hsub_det 1 1 2, hsub_det 1 0 2, hsub_det 1 1 3,
            hsub_det 0 0 3, hsub_det 0 1 2, hsub_det 0 0 2, hsub_det 0 1 3,
            hz0_det 0 3, hz0_det 1 2, hz0_det 0 2, hz0_det 1 3]
        change (d 2 0 4 * d 2 1 3) / (d 2 0 3 * d 2 1 4) =
          ((d 1 0 4 * d 1 2 3) / (d 1 0 3 * d 1 2 4)) / ((d 0 1 4 * d 0 2 3) / (d 0 1 3 * d 0 2 4))
        rw [e_024, e_123, e_023, e_124, e_014, e_013]
        field_simp [hd_ne 0 2 3 (by decide) (by decide), hd_ne 1 2 4 (by decide) (by decide),
          hd_ne 0 1 3 (by decide) (by decide), hd_ne 0 1 4 (by decide) (by decide),
          hd_ne 0 2 4 (by decide) (by decide)]
      · change (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _) / (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _) =
          (1 - ((rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _))⁻¹) /
          (1 - ((rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _) / (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _))⁻¹)
        rw [hsub_det 2 0 3, hsub_det 2 1 2, hsub_det 2 0 2, hsub_det 2 1 3,
            hsub_det 0 0 3, hsub_det 0 1 2, hsub_det 0 0 2, hsub_det 0 1 3,
            hz0_det 0 3, hz0_det 1 2, hz0_det 0 2, hz0_det 1 3]
        change (d 3 0 4 * d 3 1 2) / (d 3 0 2 * d 3 1 4) =
          (1 - ((d 0 1 4 * d 0 2 3) / (d 0 1 3 * d 0 2 4))⁻¹) /
          (1 - ((d 1 0 4 * d 1 2 3) / (d 1 0 3 * d 1 2 4))⁻¹)
        rw [e_034, e_123', e_023', e_134, e_014, e_013, inv_div, inv_div]
        have hnum : 1 - (d 0 1 3 * d 0 2 4) / (d 0 1 4 * d 0 2 3) = -(d 0 1 2 * d 0 3 4) / (d 0 1 4 * d 0 2 3) := by
          field_simp [hd_ne 0 1 4 (by decide) (by decide), hd_ne 0 2 3 (by decide) (by decide)]
          linear_combination hpl0'
        have hden : 1 - (d 0 1 3 * d 1 2 4) / (d 0 1 4 * d 1 2 3) = -(d 0 1 2 * d 1 3 4) / (d 0 1 4 * d 1 2 3) := by
          field_simp [hd_ne 0 1 4 (by decide) (by decide), hd_ne 1 2 3 (by decide) (by decide)]
          linear_combination hpl1'
        rw [hnum, hden]
        field_simp [hd_ne 0 2 3 (by decide) (by decide), hd_ne 1 3 4 (by decide) (by decide),
          hd_ne 0 1 4 (by decide) (by decide), hd_ne 1 2 3 (by decide) (by decide),
          hd_ne 0 1 2 (by decide) (by decide)]
      · change (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _) / (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _) =
          (1 - (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _) / (rowPtolemyDet _ _ _ * rowPtolemyDet _ _ _)) /
          (1 - (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _) / (rowPtolemyDet gI _ _ * rowPtolemyDet gI _ _))
        rw [hsub_det 3 0 3, hsub_det 3 1 2, hsub_det 3 0 2, hsub_det 3 1 3,
            hsub_det 0 0 3, hsub_det 0 1 2, hsub_det 0 0 2, hsub_det 0 1 3,
            hz0_det 0 3, hz0_det 1 2, hz0_det 0 2, hz0_det 1 3]
        change (d 4 0 3 * d 4 1 2) / (d 4 0 2 * d 4 1 3) =
          (1 - (d 0 1 4 * d 0 2 3) / (d 0 1 3 * d 0 2 4)) /
          (1 - (d 1 0 4 * d 1 2 3) / (d 1 0 3 * d 1 2 4))
        rw [e_034', e_124', e_024', e_134', e_014, e_013]
        have hnum : 1 - (d 0 1 4 * d 0 2 3) / (d 0 1 3 * d 0 2 4) = (d 0 1 2 * d 0 3 4) / (d 0 1 3 * d 0 2 4) := by
          field_simp [hd_ne 0 1 3 (by decide) (by decide), hd_ne 0 2 4 (by decide) (by decide)]
          linear_combination -hpl0'
        have hden : 1 - (d 0 1 4 * d 1 2 3) / (d 0 1 3 * d 1 2 4) = (d 0 1 2 * d 1 3 4) / (d 0 1 3 * d 1 2 4) := by
          field_simp [hd_ne 0 1 3 (by decide) (by decide), hd_ne 1 2 4 (by decide) (by decide)]
          linear_combination -hpl1'
        rw [hnum, hden]
        field_simp [hd_ne 0 2 4 (by decide) (by decide), hd_ne 1 3 4 (by decide) (by decide),
          hd_ne 0 1 3 (by decide) (by decide), hd_ne 1 2 4 (by decide) (by decide),
          hd_ne 0 1 2 (by decide) (by decide)]
    have hbeta_sum : gtzJ3 hn2 (piGL ∘ g) -
        ∑ β : LatticeIdx 3 m', ∑ q : Fin 4,
          (Cx.sign q.val : ℚ) • Finsupp.single (subZ (latticeAddOne q β) q.succ) (1 : ℚ) ∈
        fiveTermPre K := by
      rw [gtzJ3_of_generic hn2 (piGL ∘ g) (piGL_isGeneric g hg)]
      change (∑ β : LatticeIdx 3 m', Finsupp.single (gtzCrossRatio hn2 (piGL ∘ g) (piGL_isGeneric g hg) β) (1 : ℚ)) -
        ∑ β : LatticeIdx 3 m', ∑ q : Fin 4,
          (Cx.sign q.val : ℚ) • Finsupp.single (subZ (latticeAddOne q β) q.succ) (1 : ℚ) ∈ fiveTermPre K
      rw [← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun β _ => hbeta β
    rw [← hsucc] at hbeta_sum
    have hcomb := Submodule.sub_mem (fiveTermPre K) hsum_in hbeta_sum
    convert hcomb using 1
    abel

/-- Helper: build a right-`(Kˣ × GL_n)`-equivariant fill inside `IsStabGeneric`. -/
private lemma exists_stab_fill_zero (K : Type) [Field K] [CharZero K] {n m : ℕ}
    (d : (Fin (m + 1) → Kˣ × GL (Fin n) K) → RawChain (GL (Fin (n + 1)) K) 0)
    (hsub : ∀ v, ∀ w ∈ (d v).support, IsStabGeneric w)
    (heq : ∀ v p, d (fun i => v i * p) = rawAct (blockOne K n p) (d v))
    (haug : ∀ v, rawAug (d v) = 0) :
    ∃ f : (Fin (m + 1) → Kˣ × GL (Fin n) K) → RawChain (GL (Fin (n + 1)) K) 1,
      (∀ v, ∀ w ∈ (f v).support, IsStabGeneric w) ∧
      (∀ v p, f (fun i => v i * p) = rawAct (blockOne K n p) (f v)) ∧
      (∀ v, rawD (f v) = d v) := by
  classical
  have hcone : ∀ w, ∃ g : GL (Fin (n + 1)) K,
      ∀ u ∈ (rawCone g (d w)).support, IsStabGeneric u := by
    intro w
    obtain ⟨g, hg⟩ := isStabGeneric_cone (d w).support (hsub w)
    refine ⟨g, fun u hu => ?_⟩
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨x, hx, rfl⟩
    exact hg x hx
  let base (w : Fin (m + 1) → Kˣ × GL (Fin n) K) : GL (Fin (n + 1)) K :=
    Classical.choose (hcone w)
  have hbase (w : Fin (m + 1) → Kˣ × GL (Fin n) K) := Classical.choose_spec (hcone w)
  let norm (v : Fin (m + 1) → Kˣ × GL (Fin n) K) := fun i => v i * (v 0)⁻¹
  refine ⟨fun v => rawAct (blockOne K n (v 0)) (rawCone (base (norm v)) (d (norm v))), ?_, ?_, ?_⟩
  · intro v u hu
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨x, hx, rfl⟩
    exact isStabGeneric_mul_blockOne x (v 0) (hbase (norm v) x hx)
  · intro v p
    have hnorm : norm (fun i => v i * p) = norm v := by
      ext i <;> simp [norm, mul_assoc]
    dsimp only
    rw [hnorm, map_mul, rawAct_mul]
  · intro v
    rw [rawD_act, rawD_rawCone_zero, haug, zero_smul, sub_zero, ← heq]
    congr 1; ext i <;> simp [norm]

private lemma exists_stab_fill_succ (K : Type) [Field K] [CharZero K] {n m k : ℕ}
    (d : (Fin (m + 1) → Kˣ × GL (Fin n) K) → RawChain (GL (Fin (n + 1)) K) (k + 1))
    (hsub : ∀ v, ∀ w ∈ (d v).support, IsStabGeneric w)
    (heq : ∀ v p, d (fun i => v i * p) = rawAct (blockOne K n p) (d v))
    (hcyc : ∀ v, rawD (d v) = 0) :
    ∃ f : (Fin (m + 1) → Kˣ × GL (Fin n) K) → RawChain (GL (Fin (n + 1)) K) (k + 2),
      (∀ v, ∀ w ∈ (f v).support, IsStabGeneric w) ∧
      (∀ v p, f (fun i => v i * p) = rawAct (blockOne K n p) (f v)) ∧
      (∀ v, rawD (f v) = d v) := by
  classical
  have hcone : ∀ w, ∃ g : GL (Fin (n + 1)) K,
      ∀ u ∈ (rawCone g (d w)).support, IsStabGeneric u := by
    intro w
    obtain ⟨g, hg⟩ := isStabGeneric_cone (d w).support (hsub w)
    refine ⟨g, fun u hu => ?_⟩
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨x, hx, rfl⟩
    exact hg x hx
  let base (w : Fin (m + 1) → Kˣ × GL (Fin n) K) : GL (Fin (n + 1)) K :=
    Classical.choose (hcone w)
  have hbase (w : Fin (m + 1) → Kˣ × GL (Fin n) K) := Classical.choose_spec (hcone w)
  let norm (v : Fin (m + 1) → Kˣ × GL (Fin n) K) := fun i => v i * (v 0)⁻¹
  refine ⟨fun v => rawAct (blockOne K n (v 0)) (rawCone (base (norm v)) (d (norm v))), ?_, ?_, ?_⟩
  · intro v u hu
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨x, hx, rfl⟩
    exact isStabGeneric_mul_blockOne x (v 0) (hbase (norm v) x hx)
  · intro v p
    have hnorm : norm (fun i => v i * p) = norm v := by
      ext i <;> simp [norm, mul_assoc]
    dsimp only
    rw [hnorm, map_mul, rawAct_mul]
  · intro v
    rw [rawD_act, rawD_rawCone_succ, hcyc, map_zero, sub_zero, ← heq]
    congr 1; ext i <;> simp [norm]

/-- Helper: compare any `H`-equivariant lift `F` into `PG` (over `φ : H →* G`) with
`evalBlochOn BG (GH.push φ (mkCycle3 z hz))`. -/
private lemma evalBlochOn_push_eq_of_homLift {H G : Type} [Group H] [Group G]
    {K : Type} [Field K] {PG : AcyclicSub G} (φ : H →* G) (BG : BlochCocycleOn K PG)
    (F0 : (Fin 1 → H) → RawChain G 0) (F1 : (Fin 2 → H) → RawChain G 1)
    (F2 : (Fin 3 → H) → RawChain G 2) (F3 : (Fin 4 → H) → RawChain G 3)
    (s0 : ∀ v, InSub PG (F0 v)) (s1 : ∀ v, InSub PG (F1 v))
    (s2 : ∀ v, InSub PG (F2 v)) (s3 : ∀ v, InSub PG (F3 v))
    (e0 : ∀ v h, F0 (fun i => v i * h) = rawAct (φ h) (F0 v))
    (e1 : ∀ v h, F1 (fun i => v i * h) = rawAct (φ h) (F1 v))
    (e2 : ∀ v h, F2 (fun i => v i * h) = rawAct (φ h) (F2 v))
    (e3 : ∀ v h, F3 (fun i => v i * h) = rawAct (φ h) (F3 v))
    (a0 : ∀ v, rawAug (F0 v) = 1)
    (d1 : ∀ v, rawD (F1 v) = ∑ p : Fin 2, (Cx.sign p.val : ℚ) • F0 (v ∘ p.succAbove))
    (d2 : ∀ v, rawD (F2 v) = ∑ p : Fin 3, (Cx.sign p.val : ℚ) • F1 (v ∘ p.succAbove))
    (d3 : ∀ v, rawD (F3 v) = ∑ p : Fin 4, (Cx.sign p.val : ℚ) • F2 (v ∘ p.succAbove))
    (z : (Chains H).E (-3)) (hz : (Chains H).d (i := -3) (j := -2) (by decide) z = 0) :
    blochGroupToPreBlochQ K (evalBlochOn BG (GH.push φ (mkCycle3 z hz))) =
      Submodule.Quotient.mk (evalChain3 (fun v => evalRaw3 BG (F3 v)) z) := by
  let LG := Classical.choice (exists_acyclicLift4 PG)
  rw [evalBlochOn_eq_withLift BG LG]
  have hpush_d : (Chains G).d (i := -3) (j := -2) (by decide) ((chainsMap φ).f (-3) z) = 0 := by
    rw [(chainsMap φ).comm (by decide), hz, map_zero]
  rw [mkCycle3_push φ z hz, evalBlochWithLift_mkCycle3 BG LG]
  have ⟨h0, sh0, eh0, dh0⟩ := exists_hom_fill_zero φ PG
    (fun v : Fin 1 → H => LG.f0 (φ ∘ v) - F0 v)
    (fun v => inSub_sub PG (LG.sub0 _) (s0 v))
    (fun v h => by
      have e : (φ ∘ fun i => v i * h) = fun i => (φ ∘ v) i * φ h := by ext i; exact map_mul φ _ _
      rw [e, LG.eq0, e0, map_sub])
    (fun v => by rw [map_sub, LG.aug0, a0, sub_self])
  have ⟨h1, sh1, eh1, dh1⟩ := exists_hom_fill_succ φ PG
    (fun v : Fin 2 → H => LG.f1 (φ ∘ v) - F1 v -
      ∑ p : Fin 2, (Cx.sign p.val : ℚ) • h0 (v ∘ p.succAbove))
    (fun v => inSub_sub PG (inSub_sub PG (LG.sub1 _) (s1 v))
      (inSub_sum PG _ _ fun p _ => inSub_smul PG _ (sh0 _)))
    (fun v h => by
      have e : (φ ∘ fun i => v i * h) = fun i => (φ ∘ v) i * φ h := by ext i; exact map_mul φ _ _
      simp only [map_sub, map_sum, map_smul, e, LG.eq1, e1]
      congr 1; refine Finset.sum_congr rfl fun p _ => ?_; rw [← eh0]; rfl)
    (fun v => by
      simp only [map_sub, map_sum, map_smul, LG.d1, d1, dh0, smul_sub, Finset.sum_sub_distrib,
        Function.comp_assoc]
      abel)
  have ⟨h2, sh2, eh2, dh2⟩ := exists_hom_fill_succ φ PG
    (fun v : Fin 3 → H => LG.f2 (φ ∘ v) - F2 v -
      ∑ p : Fin 3, (Cx.sign p.val : ℚ) • h1 (v ∘ p.succAbove))
    (fun v => inSub_sub PG (inSub_sub PG (LG.sub2 _) (s2 v))
      (inSub_sum PG _ _ fun p _ => inSub_smul PG _ (sh1 _)))
    (fun v h => by
      have e : (φ ∘ fun i => v i * h) = fun i => (φ ∘ v) i * φ h := by ext i; exact map_mul φ _ _
      simp only [map_sub, map_sum, map_smul, e, LG.eq2, e2]
      congr 1; refine Finset.sum_congr rfl fun p _ => ?_; rw [← eh1]; rfl)
    (fun v => by
      simp only [map_sub, map_sum, map_smul, LG.d2, d2, dh1, smul_sub, Finset.sum_sub_distrib,
        Function.comp_assoc]
      have hc := alt_face_cancel h0 v
      simp only [Function.comp_assoc] at hc
      rw [hc]; abel)
  have ⟨h3, sh3, _, dh3⟩ := exists_hom_fill_succ φ PG
    (fun v : Fin 4 → H => LG.f3 (φ ∘ v) - F3 v -
      ∑ p : Fin 4, (Cx.sign p.val : ℚ) • h2 (v ∘ p.succAbove))
    (fun v => inSub_sub PG (inSub_sub PG (LG.sub3 _) (s3 v))
      (inSub_sum PG _ _ fun p _ => inSub_smul PG _ (sh2 _)))
    (fun v h => by
      have e : (φ ∘ fun i => v i * h) = fun i => (φ ∘ v) i * φ h := by ext i; exact map_mul φ _ _
      simp only [map_sub, map_sum, map_smul, e, LG.eq3, e3]
      congr 1; refine Finset.sum_congr rfl fun p _ => ?_; rw [← eh2]; rfl)
    (fun v => by
      simp only [map_sub, map_sum, map_smul, LG.d3, d3, dh2, smul_sub, Finset.sum_sub_distrib,
        Function.comp_assoc]
      have hc := alt_face_cancel h1 v
      simp only [Function.comp_assoc] at hc
      rw [hc]; abel)
  let c1 : (Fin 4 → G) → PreBloch K := fun v => evalRaw3 BG (LG.f3 v)
  let c2 : (Fin 4 → H) → PreBloch K := fun v => evalRaw3 BG (F3 v)
  let cH2 : (Fin 3 → H) → PreBloch K := fun v => evalRaw3 BG (h2 v)
  have hc1_inv : ∀ v g, c1 (fun i => v i * g) = c1 v := fun v g => by
    change evalRaw3 BG (LG.f3 (fun i => v i * g)) = _; rw [LG.eq3, evalRaw3_act BG (LG.sub3 v) g]
  have hc2_inv : ∀ v h, c2 (fun i => v i * h) = c2 v := fun v h => by
    change evalRaw3 BG (F3 (fun i => v i * h)) = _; rw [e3, evalRaw3_act BG (s3 v) (φ h)]
  have hcH2_inv : ∀ v h, cH2 (fun i => v i * h) = cH2 v := fun v h => by
    change evalRaw3 BG (h2 (fun i => v i * h)) = _; rw [eh2, evalRaw3_act BG (sh2 v) (φ h)]
  have hdiff : ∀ w : (Chains H).E (-3),
      evalChain3 c1 ((chainsMap φ).f (-3) w) - evalChain3 c2 w -
        evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) w) ∈ fiveTermPre K := by
    intro w
    induction w using Tuple.induction with
    | zero => simp
    | add a b ha hb =>
      have e : (evalChain3 c1 ((chainsMap φ).f (-3) (a + b)) - evalChain3 c2 (a + b) -
          evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) (a + b))) =
        (evalChain3 c1 ((chainsMap φ).f (-3) a) - evalChain3 c2 a -
          evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) a)) +
        (evalChain3 c1 ((chainsMap φ).f (-3) b) - evalChain3 c2 b -
          evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) b)) := by
        simp only [map_add]; abel
      rw [e]; exact Submodule.add_mem _ ha hb
    | single m hm v q =>
      obtain rfl : m = 3 := by omega
      change evalChain3 c1 ((chainsMap φ).f (-3) (barTuple3 v q)) - evalChain3 c2 (barTuple3 v q) -
        evalChain2 cH2 ((Chains H).d (i := -3) (j := -2) (by decide) (barTuple3 v q)) ∈ _
      rw [barTuple3_map, evalChain3_barTuple3 c1 hc1_inv, evalChain3_barTuple3 c2 hc2_inv,
        d_barTuple3, map_sub, map_add, map_sub]
      simp only [evalChain2_barTuple2 cH2 hcH2_inv]
      have hv : c1 (φ ∘ v) - c2 v -
          (cH2 (v ∘ (0 : Fin 4).succAbove) - cH2 (v ∘ (1 : Fin 4).succAbove) +
           cH2 (v ∘ (2 : Fin 4).succAbove) - cH2 (v ∘ (3 : Fin 4).succAbove)) =
          evalRaw3 BG (rawD (h3 v)) := by
        have h := congrArg (evalRaw3 BG) (dh3 v)
        simp only [map_sub, Fin.sum_univ_four] at h
        have h0 : Cx.sign (0 : Fin 4).val = 1 := by decide
        have h1 : Cx.sign (1 : Fin 4).val = -1 := by decide
        have h2' : Cx.sign (2 : Fin 4).val = 1 := by decide
        have h3' : Cx.sign (3 : Fin 4).val = -1 := by decide
        simp only [h0, h1, h2', h3', Int.cast_one, Int.cast_neg, one_smul, neg_smul,
          map_add, map_neg] at h
        change c1 (φ ∘ v) - c2 v -
          (cH2 (v ∘ (0 : Fin 4).succAbove) - cH2 (v ∘ (1 : Fin 4).succAbove) +
           cH2 (v ∘ (2 : Fin 4).succAbove) - cH2 (v ∘ (3 : Fin 4).succAbove)) = _
        rw [h]; abel
      rw [← smul_sub, ← smul_sub, ← smul_add, ← smul_sub, ← smul_sub, hv]
      exact Submodule.smul_mem _ _ (evalRaw3_rawD_mem_fiveTerm BG (sh3 v))
  have hmem := hdiff z
  rw [hz, map_zero, sub_zero] at hmem
  exact (Submodule.Quotient.eq _).mpr hmem

/-- **Master Theorem (GTZ Lemma 5.6)**: for every `n ≥ 1`, `gtzMapN K (n + 1)` pulled back along
`blockOne K n : Kˣ × GL (Fin n) K →* GL (Fin (n + 1)) K` equals `gtzMapN K n` pulled back along
`Prod.snd : Kˣ × GL (Fin n) K →* GL (Fin n) K`. -/
theorem gtzMapN_blockOne (K : Type) [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n)
    (x : GH (Kˣ × GL (Fin n) K) (-3)) :
    gtzMapN K (n + 1) (GH.push (blockOne K n) x) =
      gtzMapN K n (GH.push (MonoidHom.snd Kˣ (GL (Fin n) K)) x) := by
  classical
  -- Build an H-equivariant lift (F0, F1, F2, F3) into IsStabGeneric
  let F0 : (Fin 1 → Kˣ × GL (Fin n) K) → RawChain (GL (Fin (n + 1)) K) 0 :=
    fun v => Finsupp.single (fun _ : Fin 1 => stabBaseMat K n * blockOne K n (v 0)) 1
  have s0 : ∀ v, ∀ w ∈ (F0 v).support, IsStabGeneric w := fun v w hw => by
    have hweq : w = fun _ => stabBaseMat K n * blockOne K n (v 0) :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    rw [hweq]
    exact isStabGeneric_mul_blockOne _ (v 0) (isStabGeneric_base K n)
  have e0 : ∀ v p, F0 (fun i => v i * p) = rawAct (blockOne K n p) (F0 v) := fun v p => by
    simp [F0, rawAct_single, map_mul, mul_assoc]
  have a0 : ∀ v, rawAug (F0 v) = 1 := fun v => rawAug_single _ _
  have hsub_sum : ∀ {k : ℕ} {ι : Type} (s : Finset ι)
      (f : ι → RawChain (GL (Fin (n + 1)) K) k),
      (∀ i ∈ s, ∀ w ∈ (f i).support, IsStabGeneric w) →
      ∀ w ∈ (∑ i ∈ s, f i).support, IsStabGeneric w := by
    intro k ι s f hf
    induction s using Finset.induction_on with
    | empty => intro w hw; simp at hw
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      intro w hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
      · exact hf a (Finset.mem_insert_self _ _) w h
      · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) w h
  have ⟨F1, s1, e1, d1⟩ := exists_stab_fill_zero K
    (fun v : Fin 2 → Kˣ × GL (Fin n) K => ∑ p : Fin 2, (Cx.sign p.val : ℚ) • F0 (v ∘ p.succAbove))
    (fun v => hsub_sum Finset.univ _ fun p _ w hw => s0 _ w (Finsupp.support_smul hw))
    (fun v p => by
      simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun q _ => ?_; rw [← e0]; rfl)
    (fun v => by
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, a0, a0]
      have h0 : Cx.sign (0 : Fin 2).val = 1 := by decide
      have h1 : Cx.sign (1 : Fin 2).val = -1 := by decide
      rw [h0, h1]; norm_num)
  have ⟨F2, s2, e2, d2⟩ := exists_stab_fill_succ K
    (fun v : Fin 3 → Kˣ × GL (Fin n) K => ∑ p : Fin 3, (Cx.sign p.val : ℚ) • F1 (v ∘ p.succAbove))
    (fun v => hsub_sum Finset.univ _ fun p _ w hw => s1 _ w (Finsupp.support_smul hw))
    (fun v p => by
      simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun q _ => ?_; rw [← e1]; rfl)
    (fun v => by simp only [map_sum, map_smul, d1]; exact alt_face_cancel F0 v)
  have ⟨F3, s3, e3, d3⟩ := exists_stab_fill_succ K
    (fun v : Fin 4 → Kˣ × GL (Fin n) K => ∑ p : Fin 4, (Cx.sign p.val : ℚ) • F2 (v ∘ p.succAbove))
    (fun v => hsub_sum Finset.univ _ fun p _ w hw => s2 _ w (Finsupp.support_smul hw))
    (fun v p => by
      simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun q _ => ?_; rw [← e2]; rfl)
    (fun v => by simp only [map_sum, map_smul, d2]; exact alt_face_cancel F1 v)
  obtain ⟨z, hz, rfl⟩ := Cx.cl_surj x
  have hz' : (Chains (Kˣ × GL (Fin n) K)).d (i := -3) (j := -2) (by decide) z = 0 :=
    (Cx.cycle_iff (X := Chains (Kˣ × GL (Fin n) K)) (i := -3) (j := -2) (by decide) z).mp hz
  apply blochGroupToPreBlochQ_injective K
  have hn1 : 2 ≤ n + 1 := by omega
  change blochGroupToPreBlochQ K (gtzMapN K (n + 1) (GH.push (blockOne K n) (mkCycle3 z hz'))) =
    blochGroupToPreBlochQ K (gtzMapN K n (GH.push (MonoidHom.snd Kˣ (GL (Fin n) K)) (mkCycle3 z hz')))
  have hlhs : blochGroupToPreBlochQ K (gtzMapN K (n + 1) (GH.push (blockOne K n) (mkCycle3 z hz'))) =
      Submodule.Quotient.mk (evalChain3 (fun v => evalRaw3 (gtzBlochCocycle K (n + 1) hn1) (F3 v)) z) := by
    unfold gtzMapN
    rw [dite_eq_left hn1]
    exact evalBlochOn_push_eq_of_homLift (blockOne K n) (gtzBlochCocycle K (n + 1) hn1)
      F0 F1 F2 F3 (fun v w hw => (s0 v w hw).1) (fun v w hw => (s1 v w hw).1)
      (fun v w hw => (s2 v w hw).1) (fun v w hw => (s3 v w hw).1)
      e0 e1 e2 e3 a0 d1 d2 d3 z hz'
  rw [hlhs]
  -- Evaluate RHS via rawPush piGL ∘ F (or 0 if n = 1)
  let c2 : (Fin 4 → Kˣ × GL (Fin n) K) → PreBloch K := fun v =>
    if hn2 : 2 ≤ n then evalRaw3 (gtzBlochCocycle K n hn2) (rawPush piGL (F3 v)) else 0
  have hrhs : blochGroupToPreBlochQ K (gtzMapN K n (GH.push (MonoidHom.snd Kˣ (GL (Fin n) K)) (mkCycle3 z hz'))) =
      Submodule.Quotient.mk (evalChain3 c2 z) := by
    by_cases hn2 : 2 ≤ n
    · unfold gtzMapN
      rw [dite_eq_left hn2]
      have hpush_sub : ∀ {k} (c : RawChain (GL (Fin (n + 1)) K) k),
          (∀ w ∈ c.support, IsStabGeneric w) → InSub (cgenSub K n) (rawPush piGL c) := by
        intro k c hc w hw
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hw) with ⟨u, hu, rfl⟩
        exact piGL_isGeneric u (hc u hu)
      have hpush_act : ∀ {k} (c : RawChain (GL (Fin (n + 1)) K) k),
          (∀ w ∈ c.support, IsStabGeneric w) → ∀ p : Kˣ × GL (Fin n) K,
          rawPush piGL (rawAct (blockOne K n p) c) = rawAct p.2 (rawPush piGL c) := by
        intro k c hc p
        rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [rawAct_single, rawPush_single, rawPush_single, rawAct_single]
        congr 1; funext i
        exact piGL_mul_blockOne (u i) (isStabGeneric_det_drop u (hc u hu) i) p
      have heq_c2 : c2 = fun v => evalRaw3 (gtzBlochCocycle K n hn2) (rawPush piGL (F3 v)) := by
        ext v; dsimp only [c2]; rw [dite_eq_left hn2]
      rw [heq_c2]
      exact evalBlochOn_push_eq_of_homLift (MonoidHom.snd Kˣ (GL (Fin n) K)) (gtzBlochCocycle K n hn2)
        (fun v => rawPush piGL (F0 v)) (fun v => rawPush piGL (F1 v))
        (fun v => rawPush piGL (F2 v)) (fun v => rawPush piGL (F3 v))
        (fun v => hpush_sub _ (s0 v)) (fun v => hpush_sub _ (s1 v))
        (fun v => hpush_sub _ (s2 v)) (fun v => hpush_sub _ (s3 v))
        (fun v p => by rw [e0, hpush_act _ (s0 v) p]; rfl)
        (fun v p => by rw [e1, hpush_act _ (s1 v) p]; rfl)
        (fun v p => by rw [e2, hpush_act _ (s2 v) p]; rfl)
        (fun v p => by rw [e3, hpush_act _ (s3 v) p]; rfl)
        (fun v => by rw [rawAug_rawPush, a0])
        (fun v => by rw [rawPush_rawD, d1, map_sum]; simp only [map_smul])
        (fun v => by rw [rawPush_rawD, d2, map_sum]; simp only [map_smul])
        (fun v => by rw [rawPush_rawD, d3, map_sum]; simp only [map_smul])
        z hz'
    · unfold gtzMapN
      rw [dite_eq_right hn2]
      have hc2_zero : ∀ z' : (Chains (Kˣ × GL (Fin n) K)).E (-3), evalChain3 c2 z' = 0 := by
        intro z'
        induction z' using Tuple.induction with
        | zero => simp
        | add a b ha hb => rw [map_add, ha, hb, add_zero]
        | single m hm v q =>
          obtain rfl : m = 3 := by omega
          change evalChain3 c2 (barTuple3 v q) = 0
          rw [evalChain3_barTuple3 c2 (fun _ _ => by dsimp [c2]; rw [dite_eq_right hn2, dite_eq_right hn2])]
          dsimp [c2]; rw [dite_eq_right hn2, smul_zero]
      rw [hc2_zero z]
      simp
  rw [hrhs]
  -- Now compare evalChain3 c1 z and evalChain3 c2 z via stab_coboundary!
  let c1 : (Fin 4 → Kˣ × GL (Fin n) K) → PreBloch K :=
    fun v => evalRaw3 (gtzBlochCocycle K (n + 1) hn1) (F3 v)
  let evalP : RawChain (GL (Fin (n + 1)) K) 2 →ₗ[ℚ] PreBloch K :=
    Finsupp.linearCombination ℚ (stabP hn)
  let cP : (Fin 3 → Kˣ × GL (Fin n) K) → PreBloch K := fun v => evalP (F2 v)
  have hc1_inv : ∀ v p, c1 (fun i => v i * p) = c1 v := fun v p => by
    change evalRaw3 (gtzBlochCocycle K (n + 1) hn1) (F3 (fun i => v i * p)) = _
    rw [e3, evalRaw3_act (gtzBlochCocycle K (n + 1) hn1) (fun w hw => (s3 v w hw).1) (blockOne K n p)]
  have hc2_inv : ∀ v p, c2 (fun i => v i * p) = c2 v := fun v p => by
    dsimp only [c2]
    by_cases hn2 : 2 ≤ n
    · rw [dite_eq_left hn2, dite_eq_left hn2, e3]
      have hact : rawPush piGL (rawAct (blockOne K n p) (F3 v)) = rawAct p.2 (rawPush piGL (F3 v)) := by
        rw [← Finsupp.sum_single (F3 v), Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [rawAct_single, rawPush_single, rawPush_single, rawAct_single]
        congr 1; funext i; exact piGL_mul_blockOne (u i) (isStabGeneric_det_drop u (s3 v u hu) i) p
      rw [hact]
      refine evalRaw3_act (gtzBlochCocycle K n hn2) ?_ p.2
      intro w hw
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hw) with ⟨u, hu, rfl⟩
      exact piGL_isGeneric u (s3 v u hu)
    · rw [dite_eq_right hn2, dite_eq_right hn2]
  have hcP_inv : ∀ v p, cP (fun i => v i * p) = cP v := fun v p => by
    change evalP (F2 (fun i => v i * p)) = evalP (F2 v)
    rw [e2]
    rw [← Finsupp.sum_single (F2 v), Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [rawAct_single]
    simp only [evalP, Finsupp.linearCombination_single, stabP_mul_blockOne hn u p (s2 v u hu)]
  have hraw : ∀ (c : RawChain (GL (Fin (n + 1)) K) 3),
      (∀ u ∈ c.support, IsStabGeneric u) →
      evalRaw3 (gtzBlochCocycle K (n + 1) hn1) c -
        (if hn2 : 2 ≤ n then evalRaw3 (gtzBlochCocycle K n hn2) (rawPush piGL c) else 0) -
        evalP (rawD c) ∈ fiveTermPre K := by
    intro c hc
    rw [← Finsupp.sum_single c, Finsupp.sum]
    have h2sum : (if hn2 : 2 ≤ n then
        evalRaw3 (gtzBlochCocycle K n hn2) (rawPush piGL (∑ u ∈ c.support, Finsupp.single u (c u))) else 0) =
      ∑ u ∈ c.support, (if hn2 : 2 ≤ n then
        evalRaw3 (gtzBlochCocycle K n hn2) (rawPush piGL (Finsupp.single u (c u))) else 0) := by
      by_cases hn2 : 2 ≤ n
      · simp only [dite_eq_left hn2, map_sum]
      · simp [dite_eq_right hn2]
    rw [h2sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun u hu => ?_
    rw [rawD_single, map_sum]
    have hterm :
        evalRaw3 (gtzBlochCocycle K (n + 1) hn1) (Finsupp.single u (c u)) -
          (if hn2 : 2 ≤ n then evalRaw3 (gtzBlochCocycle K n hn2) (rawPush piGL (Finsupp.single u (c u))) else 0) -
          ∑ q : Fin 4, evalP ((Cx.sign q.val : ℚ) • Finsupp.single (u ∘ q.succAbove) (c u)) =
        c u • (gtzJ3 hn1 u - (if hn2 : 2 ≤ n then gtzJ3 hn2 (piGL ∘ u) else 0) -
          ∑ q : Fin 4, (Cx.sign q.val : ℚ) • stabP hn (u ∘ q.succAbove)) := by
      have h2t : (if hn2 : 2 ≤ n then evalRaw3 (gtzBlochCocycle K n hn2) (rawPush piGL (Finsupp.single u (c u))) else 0) =
          c u • (if hn2 : 2 ≤ n then gtzJ3 hn2 (piGL ∘ u) else 0) := by
        by_cases hn2 : 2 ≤ n
        · simp [dite_eq_left hn2, rawPush_single, evalRaw3, gtzBlochCocycle]
        · simp [dite_eq_right hn2]
      rw [h2t]
      simp only [evalRaw3, evalP, gtzBlochCocycle, Finsupp.linearCombination_single, map_smul,
        smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => smul_comm _ _ _
    rw [hterm]
    exact Submodule.smul_mem _ _ (stab_coboundary hn u (hc u hu))
  have hchain : ∀ w : (Chains (Kˣ × GL (Fin n) K)).E (-3),
      evalChain3 c1 w - evalChain3 c2 w -
        evalChain2 cP ((Chains (Kˣ × GL (Fin n) K)).d (i := -3) (j := -2) (by decide) w) ∈
        fiveTermPre K := by
    intro w
    induction w using Tuple.induction with
    | zero => simp
    | add a b ha hb =>
      have e : (evalChain3 c1 (a + b) - evalChain3 c2 (a + b) -
          evalChain2 cP ((Chains (Kˣ × GL (Fin n) K)).d (i := -3) (j := -2) (by decide) (a + b))) =
        (evalChain3 c1 a - evalChain3 c2 a -
          evalChain2 cP ((Chains (Kˣ × GL (Fin n) K)).d (i := -3) (j := -2) (by decide) a)) +
        (evalChain3 c1 b - evalChain3 c2 b -
          evalChain2 cP ((Chains (Kˣ × GL (Fin n) K)).d (i := -3) (j := -2) (by decide) b)) := by
        simp only [map_add]; abel
      rw [e]; exact Submodule.add_mem _ ha hb
    | single m hm v q =>
      obtain rfl : m = 3 := by omega
      change evalChain3 c1 (barTuple3 v q) - evalChain3 c2 (barTuple3 v q) -
        evalChain2 cP ((Chains (Kˣ × GL (Fin n) K)).d (i := -3) (j := -2) (by decide) (barTuple3 v q)) ∈ _
      rw [evalChain3_barTuple3 c1 hc1_inv, evalChain3_barTuple3 c2 hc2_inv,
        d_barTuple3, map_sub, map_add, map_sub]
      simp only [evalChain2_barTuple2 cP hcP_inv]
      have hv : c1 v - c2 v -
          (cP (v ∘ (0 : Fin 4).succAbove) - cP (v ∘ (1 : Fin 4).succAbove) +
           cP (v ∘ (2 : Fin 4).succAbove) - cP (v ∘ (3 : Fin 4).succAbove)) =
          evalRaw3 (gtzBlochCocycle K (n + 1) hn1) (F3 v) -
            (if hn2 : 2 ≤ n then evalRaw3 (gtzBlochCocycle K n hn2) (rawPush piGL (F3 v)) else 0) -
            evalP (rawD (F3 v)) := by
        rw [d3, map_sum, Fin.sum_univ_four]
        have h0 : Cx.sign (0 : Fin 4).val = 1 := by decide
        have h1 : Cx.sign (1 : Fin 4).val = -1 := by decide
        have h2' : Cx.sign (2 : Fin 4).val = 1 := by decide
        have h3' : Cx.sign (3 : Fin 4).val = -1 := by decide
        simp only [h0, h1, h2', h3', Int.cast_one, Int.cast_neg, one_smul, neg_smul, map_neg]
        change c1 v - c2 v -
          (cP (v ∘ (0 : Fin 4).succAbove) - cP (v ∘ (1 : Fin 4).succAbove) +
           cP (v ∘ (2 : Fin 4).succAbove) - cP (v ∘ (3 : Fin 4).succAbove)) =
          c1 v - c2 v -
          (cP (v ∘ (0 : Fin 4).succAbove) + -cP (v ∘ (1 : Fin 4).succAbove) +
           cP (v ∘ (2 : Fin 4).succAbove) + -cP (v ∘ (3 : Fin 4).succAbove))
        abel
      rw [← smul_sub, ← smul_sub, ← smul_add, ← smul_sub, ← smul_sub, hv]
      exact Submodule.smul_mem _ _ (hraw (F3 v) (s3 v))
  have hmem := hchain z
  rw [hz', map_zero, sub_zero] at hmem
  exact (Submodule.Quotient.eq _).mpr hmem

end BlockOneMaster

/-! ## 5. Stabilization, Mixed-Block Vanishing, Doubling, and `gtzLimit` -/

section LimitDescent

/-- Cast homomorphism `GL (Fin n₁) K →* GL (Fin n₂) K` along `h : n₁ = n₂`. -/
def glCast (K : Type) [CommRing K] {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    GL (Fin n₁) K →* GL (Fin n₂) K := by
  subst h; exact MonoidHom.id _

lemma glCast_val (K : Type) [CommRing K] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (g : GL (Fin n₁) K) (i j : Fin n₂) :
    (glCast K h g).val i j = g.val (finCongr h.symm i) (finCongr h.symm j) := by
  subst h; rfl

lemma gtzMapN_cast (K : Type) [Field K] [CharZero K] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x : GH (GL (Fin n₁) K) (-3)) :
    gtzMapN K n₂ (GH.push (glCast K h) x) = gtzMapN K n₁ x := by
  subst h; simp [glCast, GH.push_id]

/-- One-step bottom-right stabilization `M ↦ blockOne(1, M)`. -/
def stabOne (K : Type) [Field K] (n : ℕ) : GL (Fin n) K →* GL (Fin (n + 1)) K :=
  (blockOne K n).comp (MonoidHom.inr Kˣ (GL (Fin n) K))

lemma gtzMapN_stabOne (K : Type) [Field K] [CharZero K] (n : ℕ) (hn : 1 ≤ n)
    (x : GH (GL (Fin n) K) (-3)) :
    gtzMapN K (n + 1) (GH.push (stabOne K n) x) = gtzMapN K n x := by
  rw [stabOne, ← GH.push_push, gtzMapN_blockOne K n hn, GH.push_push]
  have hid : (MonoidHom.snd Kˣ (GL (Fin n) K)).comp (MonoidHom.inr Kˣ (GL (Fin n) K)) =
      MonoidHom.id _ := by ext g; rfl
  rw [hid, GH.push_id]

/-- `k`-step bottom-right embedding `M ↦ diag(I_k, M)` in `GL (Fin (k + n)) K`. -/
def embedRight (K : Type) [Field K] : (k n : ℕ) → GL (Fin n) K →* GL (Fin (k + n)) K
  | 0, n => glCast K (Nat.zero_add n).symm
  | k + 1, n =>
      (glCast K (by omega : (k + n) + 1 = (k + 1) + n)).comp
        ((stabOne K (k + n)).comp (embedRight K k n))

lemma gtzMapN_embedRight (K : Type) [Field K] [CharZero K] (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : GH (GL (Fin n) K) (-3)) :
    gtzMapN K (k + n) (GH.push (embedRight K k n) x) = gtzMapN K n x := by
  induction k with
  | zero =>
    exact gtzMapN_cast K (Nat.zero_add n).symm x
  | succ k ih =>
    simp only [embedRight, ← GH.push_push]
    rw [gtzMapN_cast K (by omega : (k + n) + 1 = (k + 1) + n),
      gtzMapN_stabOne K (k + n) (by omega), ih]

lemma embedRight_val (K : Type) [Field K] (k n : ℕ) (M : GL (Fin n) K) (i j : Fin (k + n)) :
    (embedRight K k n M).val i j =
      if hi : i.val < k then (if i = j then 1 else 0)
      else if hj : j.val < k then 0
      else M.val ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ := by
  induction k with
  | zero =>
    rw [embedRight, glCast_val]
    have hni : ¬ i.val < 0 := Nat.not_lt_zero _
    have hnj : ¬ j.val < 0 := Nat.not_lt_zero _
    rw [dite_eq_right hni, dite_eq_right hnj]
    rfl
  | succ k ih =>
    simp only [embedRight, MonoidHom.comp_apply]
    rw [glCast_val]
    set i' : Fin ((k + n) + 1) := finCongr (by omega : (k + 1) + n = (k + n) + 1) i
    set j' : Fin ((k + n) + 1) := finCongr (by omega : (k + 1) + n = (k + n) + 1) j
    have hi'_val : i'.val = i.val := rfl
    have hj'_val : j'.val = j.val := rfl
    change blockOneMat (k + n) (1 : K) (embedRight K k n M).val i' j' = _
    cases hi' : i' using Fin.cases with
    | zero =>
      have hi0 : i.val = 0 := by rw [← hi'_val, hi']; rfl
      rw [dite_eq_left (by omega : i.val < k + 1)]
      cases hj' : j' using Fin.cases with
      | zero =>
        have hj0 : j.val = 0 := by rw [← hj'_val, hj']; rfl
        have hij : i = j := Fin.ext (by omega)
        simp [blockOneMat, hij]
      | succ j0 =>
        have hj_val : j.val = j0.val + 1 := by rw [← hj'_val, hj']; rfl
        have hij : i ≠ j := fun h => by
          have := congrArg Fin.val h; omega
        simp [blockOneMat, hij]
    | succ i0 =>
      have hi_val : i.val = i0.val + 1 := by rw [← hi'_val, hi']; rfl
      cases hj' : j' using Fin.cases with
      | zero =>
        have hj0 : j.val = 0 := by rw [← hj'_val, hj']; rfl
        have hij : i ≠ j := fun h => by
          have := congrArg Fin.val h; omega
        simp only [blockOneMat, Fin.cases_succ, Fin.cases_zero]
        by_cases hik : i.val < k + 1
        · rw [dite_eq_left hik, ite_eq_right hij]
        · rw [dite_eq_right hik, dite_eq_left (by omega : j.val < k + 1)]
      | succ j0 =>
        have hj_val : j.val = j0.val + 1 := by rw [← hj'_val, hj']; rfl
        simp only [blockOneMat, Fin.cases_succ]
        rw [ih i0 j0]
        by_cases hi0k : i0.val < k
        · rw [dite_eq_left hi0k, dite_eq_left (by omega : i.val < k + 1)]
          have heq : (i0 = j0) ↔ (i = j) := by
            constructor <;> intro h <;> apply Fin.ext
            · have := congrArg Fin.val h; omega
            · have := congrArg Fin.val h; omega
          simp [heq]
        · rw [dite_eq_right hi0k, dite_eq_right (by omega : ¬ i.val < k + 1)]
          by_cases hj0k : j0.val < k
          · rw [dite_eq_left hj0k, dite_eq_left (by omega : j.val < k + 1)]
          · rw [dite_eq_right hj0k, dite_eq_right (by omega : ¬ j.val < k + 1)]
            exact congrArg₂ M.val (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

lemma blockGL_inr_eq_embedRight (K : Type) [Field K] (r : ℕ) :
    (blockGL K r).comp (MonoidHom.inr (GL (Rows r) K) (GL (Rows r) K)) =
      embedRight K (size r) (size r) := by
  apply MonoidHom.ext; intro M
  apply Units.ext; ext i j
  change blockMat K r (1, M.val) i j = (embedRight K (size r) (size r) M).val i j
  rw [embedRight_val K (size r) (size r) M i j]
  cases i using halves_cases with
  | inl a =>
    have ha : (left a).val < size r := a.isLt
    rw [dite_eq_left ha]
    cases j using halves_cases with
    | inl b =>
      simp only [blockMat_ll, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp only [ite_true]; exact (ite_eq_left rfl).symm
      · simp only [h, ite_false]
        exact (ite_eq_right (fun e => h (left_inj.mp e))).symm
    | inr b =>
      simp only [blockMat_lr]
      exact (ite_eq_right (left_ne_right a b)).symm
  | inr a =>
    have ha : ¬ (right a).val < size r := by
      change ¬ (size r + a.val < size r); omega
    rw [dite_eq_right ha]
    cases j using halves_cases with
    | inl b =>
      have hb : (left b).val < size r := b.isLt
      rw [dite_eq_left hb]
      simp only [blockMat_rl]
    | inr b =>
      have hb : ¬ (right b).val < size r := by
        change ¬ (size r + b.val < size r); omega
      rw [dite_eq_right hb]
      simp only [blockMat_rr]
      exact congrArg₂ M.val
        (Fin.ext (by change a.val = size r + a.val - size r; omega))
        (Fin.ext (by change b.val = size r + b.val - size r; omega))

/-- Stabilization invariance of `gtzMap` at every dyadic stage `r : ℕ`. -/
theorem gtzMap_stab (K : Type) [Field K] [CharZero K] (r : ℕ)
    (x : GH (GL (Rows r) K) (-3)) :
    gtzMap K (r + 1) (GH.push ((generalLinear K).stab r) x) = gtzMap K r x := by
  have hconj : ∀ M : GL (Rows r) K,
      permGL K (swapHalves r) ((generalLinear K).stab r M) =
        embedRight K (size r) (size r) M := fun M => by
    have h1 := (generalLinear K).swap_block M 1
    change permGL K (swapHalves r) ((generalLinear K).stab r M) =
      blockGL K r (1, M) at h1
    rw [h1]
    exact DFunLike.congr_fun (blockGL_inr_eq_embedRight K r) M
  have hpush : GH.push ((generalLinear K).stab r) x =
      GH.push (embedRight K (size r) (size r)) x := by
    rw [← gh_push_permGL K (swapHalves r) (GH.push ((generalLinear K).stab r) x)]
    exact GH.push_comp_eq x hconj
  rw [hpush]
  exact gtzMapN_embedRight K (size r) (by have := lt_size r; omega) x

/-- Top-left unit inclusion `a ↦ diag(a, 1, ..., 1)` in `GL (Rows r) K`. -/
def diag0 (K : Type) [Field K] (r : ℕ) : Kˣ →* GL (Rows r) K :=
  (Tor.diagonal K (Rows r)).comp
    { toFun := fun a i => if i = 0 then a else 1
      map_one' := by ext i; split_ifs <;> rfl
      map_mul' := fun a b => by ext i; by_cases h : i = 0 <;> simp [h] }

lemma diag0_val (K : Type) [Field K] (r : ℕ) (a : Kˣ) (i j : Rows r) :
    (diag0 K r a).val i j = if i = j then (if i = 0 then (a : K) else 1) else 0 := by
  change Matrix.diagonal (fun k => ((if k = 0 then a else 1 : Kˣ) : K)) i j = _
  rw [Matrix.diagonal_apply]
  split_ifs <;> simp_all

/-- Every class in `H_1(GL (Rows r) K; ℚ)` comes from the top-left `Kˣ` entry `diag0 K r`. -/
lemma gh_neg1_diag0_surj (K : Type) [Field K] (r : ℕ) :
    Function.Surjective (GH.push (i := -1) (diag0 K r)) := by
  intro x
  obtain ⟨y, rfl⟩ := Fields.diagonal_surj (k := K) (n := Rows r) x
  change ∃ a : GH Kˣ (-1), GH.push (diag0 K r) a = GH.push (Tor.diagonal K (Rows r)) y
  induction y using SC.edgeClass_induction_single (SingleObj.star (Tor (Rows r) K)) with
  | zero => exact ⟨0, by simp⟩
  | add y1 y2 ih1 ih2 =>
    obtain ⟨a1, ha1⟩ := ih1
    obtain ⟨a2, ha2⟩ := ih2
    exact ⟨a1 + a2, by rw [map_add, map_add, ha1, ha2]⟩
  | edgeClass u₀ q =>
    let u : Tor (Rows r) K := u₀
    change ∃ a : GH Kˣ (-1),
      GH.push (diag0 K r) a = GH.push (Tor.diagonal K (Rows r)) (q • Fields.cl u)
    have hcl_u : GH.push (Tor.diagonal K (Rows r)) (Fields.cl u) =
        GH.push (diag0 K r) (∑ i : Rows r, Fields.cl (u i)) := by
      let e : Rows r → Tor (Rows r) K := fun i j => if j = i then u i else 1
      have hu_prod : u = ∏ i : Rows r, e i := by
        ext j
        rw [Finset.prod_apply]
        rw [Finset.prod_eq_single j]
        · simp [e]
        · intro b _ hbj; simp [e, Ne.symm hbj]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hcl_prod : ∀ (s : Finset (Rows r)),
          Fields.cl (∏ i ∈ s, e i) = ∑ i ∈ s, Fields.cl (e i) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          have h1 := Fields.cl_mul (1 : Tor (Rows r) K) 1
          rw [mul_one] at h1
          exact add_left_cancel (a := Fields.cl (1 : Tor (Rows r) K)) (by rw [← h1, add_zero])
        | insert a s has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has, Fields.cl_mul, ih]
      conv_lhs => rw [hu_prod]
      rw [hcl_prod, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiag_eq : Tor.diagonal K (Rows r) (e i) =
          permGL K (Equiv.swap 0 i) (diag0 K r (u i)) := by
        apply Units.ext; ext a b
        change Matrix.diagonal (fun j => ((e i j : Kˣ) : K)) a b =
          (permGL K (Equiv.swap 0 i) (diag0 K r (u i))).val a b
        rw [Matrix.diagonal_apply, permGL_apply, diag0_val]
        have hsw : (Equiv.swap (0 : Rows r) i)⁻¹ a = (Equiv.swap 0 i)⁻¹ b ↔ a = b :=
          (Equiv.swap (0 : Rows r) i)⁻¹.injective.eq_iff
        have hsw0 : (Equiv.swap (0 : Rows r) i)⁻¹ a = 0 ↔ a = i := by
          change (Equiv.swap (0 : Rows r) i).symm a = 0 ↔ a = i
          rw [Equiv.symm_swap, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
        simp only [hsw, hsw0]
        by_cases hab : a = b
        · subst hab
          by_cases hai : a = i <;> simp [e, hai]
        · simp [hab]
      change (chainsMap (Tor.diagonal K (Rows r))).H (-1) (Fields.cl (e i)) =
        (chainsMap (diag0 K r)).H (-1) (Fields.cl (u i))
      rw [Fields.cl_natural, Fields.cl_natural, hdiag_eq,
        ← Fields.cl_natural (permGL K (Equiv.swap 0 i)) (diag0 K r (u i))]
      exact gh_push_permGL K (Equiv.swap 0 i) (Fields.cl (diag0 K r (u i)))
    refine ⟨q • ∑ i : Rows r, Fields.cl (u i), ?_⟩
    rw [map_rat_smul, map_rat_smul, hcl_u]

/-- Mixed-block vanishing for `gtzMap` (GTZ Lemma 7.2 via `gtzMapN_blockOne` and `BarGen` Künneth). -/
theorem gtzMap_blockGL_mixed_zero (K : Type) [Field K] [CharZero K] (r : ℕ)
    (z : GH (GL (Rows r) K × GL (Rows r) K) (-3)) :
    gtzMap K (r + 1) (GH.push (blockGL K r) (GH.mixed z)) = 0 := by
  have hsz_pos : 1 ≤ size r := by have := lt_size r; omega
  have hsz : (size (r + 1) - 1) + 1 = size (r + 1) := by rw [size_succ]; omega
  have hsz' : (size r - 1) + size r = size (r + 1) - 1 := by rw [size_succ]; omega
  let emb : GL (Rows r) K →* GL (Fin (size (r + 1) - 1)) K :=
    (glCast K hsz').comp (embedRight K (size r - 1) (size r))
  have hfactor : ∀ (u : Kˣ) (M : GL (Rows r) K),
      blockGL K r (diag0 K r u, M) =
        glCast K hsz (blockOne K (size (r + 1) - 1) (u, emb M)) := fun u M => by
    apply Units.ext; ext i j
    rw [glCast_val]
    set i' : Fin ((size (r + 1) - 1) + 1) := finCongr hsz.symm i
    set j' : Fin ((size (r + 1) - 1) + 1) := finCongr hsz.symm j
    have hi'_val : i'.val = i.val := rfl
    have hj'_val : j'.val = j.val := rfl
    change blockMat K r ((diag0 K r u).val, M.val) i j =
      blockOneMat (size (r + 1) - 1) (u : K) (emb M).val i' j'
    cases hi' : i' using Fin.cases with
    | zero =>
      have hi0 : i = left 0 := Fin.ext (by rw [← hi'_val, hi']; rfl)
      subst hi0
      cases hj' : j' using Fin.cases with
      | zero =>
        have hj0 : j = left 0 := Fin.ext (by rw [← hj'_val, hj']; rfl)
        subst hj0
        simp [blockMat_ll, diag0_val, blockOneMat]
      | succ j0 =>
        have hj_val : j.val = j0.val + 1 := by rw [← hj'_val, hj']; rfl
        have hj_ne : j ≠ left 0 := fun h => by
          have : j.val = 0 := congrArg Fin.val h; omega
        simp only [blockOneMat, Fin.cases_zero, Fin.cases_succ]
        cases j using halves_cases with
        | inl b =>
          have hb0 : b ≠ 0 := fun h => hj_ne (by subst h; rfl)
          simp [blockMat_ll, diag0_val, hb0.symm]
        | inr b =>
          simp [blockMat_lr]
    | succ i0 =>
      have hi_val : i.val = i0.val + 1 := by rw [← hi'_val, hi']; rfl
      cases hj' : j' using Fin.cases with
      | zero =>
        have hj0 : j = left 0 := Fin.ext (by rw [← hj'_val, hj']; rfl)
        subst hj0
        simp only [blockOneMat, Fin.cases_succ, Fin.cases_zero]
        cases i using halves_cases with
        | inl a =>
          have ha0 : a ≠ 0 := fun h => by
            have : (left a).val = 0 := by rw [h]; rfl
            omega
          simp [blockMat_ll, diag0_val, ha0]
        | inr a =>
          simp [blockMat_rl]
      | succ j0 =>
        have hj_val : j.val = j0.val + 1 := by rw [← hj'_val, hj']; rfl
        simp only [blockOneMat, Fin.cases_succ]
        change blockMat K r ((diag0 K r u).val, M.val) i j =
          (glCast K hsz' (embedRight K (size r - 1) (size r) M)).val i0 j0
        rw [glCast_val, embedRight_val]
        cases i using halves_cases with
        | inl a =>
          have ha_val : a.val = i0.val + 1 := hi_val
          have ha_lt : (finCongr hsz'.symm i0).val < size r - 1 := by
            change i0.val < size r - 1; omega
          rw [dite_eq_left ha_lt]
          cases j using halves_cases with
          | inl b =>
            have hb_val : b.val = j0.val + 1 := hj_val
            have ha0 : a ≠ 0 := fun h => by
              have : a.val = 0 := by rw [h]; rfl
              omega
            have hab : (a = b) ↔ (finCongr hsz'.symm i0 = finCongr hsz'.symm j0) := by
              constructor <;> intro h <;> apply Fin.ext
              · change i0.val = j0.val; have := congrArg Fin.val h; omega
              · have : i0.val = j0.val := congrArg (fun x : Fin ((size r - 1) + size r) => x.val) h
                omega
            simp [blockMat_ll, diag0_val, ha0, hab]
          | inr b =>
            have hne : i0 ≠ j0 := fun h => by
              have : i0.val = j0.val := congrArg Fin.val h
              have : (right b).val = size r + b.val := rfl
              omega
            simp [blockMat_lr, hne]
        | inr a =>
          have ha_val : size r + a.val = i0.val + 1 := hi_val
          have ha_nlt : ¬ (finCongr hsz'.symm i0).val < size r - 1 := by
            change ¬ (i0.val < size r - 1); omega
          rw [dite_eq_right ha_nlt]
          cases j using halves_cases with
          | inl b =>
            have hb_val : b.val = j0.val + 1 := hj_val
            have hb_lt : (finCongr hsz'.symm j0).val < size r - 1 := by
              change j0.val < size r - 1; omega
            rw [dite_eq_left hb_lt]
            simp [blockMat_rl]
          | inr b =>
            have hb_val : size r + b.val = j0.val + 1 := hj_val
            have hb_nlt : ¬ (finCongr hsz'.symm j0).val < size r - 1 := by
              change ¬ (j0.val < size r - 1); omega
            rw [dite_eq_right hb_nlt]
            simp only [blockMat_rr]
            exact congrArg₂ M.val
              (Fin.ext (by change a.val = i0.val - (size r - 1); omega))
              (Fin.ext (by change b.val = j0.val - (size r - 1); omega))
  refine GH.mixed_span upstream_barGen (by decide : (-3 : ℤ) < 0)
    (fun w => gtzMap K (r + 1) (GH.push (blockGL K r) w) = 0)
    (by simp)
    (fun w1 w2 h1 h2 => by rw [map_add, map_add, h1, h2, add_zero])
    ?_ z
  intro i j hij hi hj x y
  have hcases : (i = -1 ∧ j = -2) ∨ (i = -2 ∧ j = -1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := gh_neg1_diag0_surj K r x
    have hcr : GH.cross hij (GH.push (diag0 K r) a) y =
        GH.push ((diag0 K r).prodMap (.id _)) (GH.cross hij a y) := by
      rw [GH.push_cross, GH.push_id]
    rw [hcr, GH.push_push]
    have hcomp : (blockGL K r).comp ((diag0 K r).prodMap (.id _)) =
        (glCast K hsz).comp ((blockOne K (size (r + 1) - 1)).comp ((MonoidHom.id Kˣ).prodMap emb)) := by
      apply MonoidHom.ext; rintro ⟨u, M⟩; exact hfactor u M
    rw [hcomp, ← GH.push_push, ← GH.push_push]
    change gtzMapN K (size (r + 1)) _ = 0
    rw [gtzMapN_cast K hsz, gtzMapN_blockOne K (size (r + 1) - 1) (by rw [size_succ]; omega),
      GH.push_push]
    have hsnd : (MonoidHom.snd Kˣ (GL (Fin (size (r + 1) - 1)) K)).comp
          ((MonoidHom.id Kˣ).prodMap emb) =
        (emb.comp (MonoidHom.snd Kˣ (GL (Rows r) K))).comp
          ((1 : Kˣ →* Kˣ).prodMap (MonoidHom.id (GL (Rows r) K))) := by
      ext ⟨u, M⟩; rfl
    rw [hsnd, ← GH.push_push, GH.push_cross,
      GH.push_trivial (by decide : (-1 : ℤ) < 0) a, map_zero, AddMonoidHom.zero_apply,
      map_zero, map_zero]
  · obtain ⟨b, rfl⟩ := gh_neg1_diag0_surj K r y
    have hcr : GH.cross hij x (GH.push (diag0 K r) b) =
        GH.push ((MonoidHom.id _).prodMap (diag0 K r)) (GH.cross hij x b) := by
      rw [GH.push_cross, GH.push_id]
    rw [hcr, GH.push_push]
    rw [← gh_push_permGL K (swapHalves r)
      (GH.push ((blockGL K r).comp ((MonoidHom.id _).prodMap (diag0 K r))) (GH.cross hij x b))]
    let φ : GL (Rows r) K × Kˣ →* Kˣ × GL (Fin (size (r + 1) - 1)) K :=
      (MonoidHom.snd (GL (Rows r) K) Kˣ).prod (emb.comp (MonoidHom.fst (GL (Rows r) K) Kˣ))
    have hconj : ∀ p : GL (Rows r) K × Kˣ,
        (generalLinear K).perm (swapHalves r)
          (((blockGL K r).comp ((MonoidHom.id _).prodMap (diag0 K r))) p) =
        ((glCast K hsz).comp ((blockOne K (size (r + 1) - 1)).comp φ)) p := fun ⟨M, u⟩ => by
      change permGL K (swapHalves r) (blockGL K r (M, diag0 K r u)) =
        glCast K hsz (blockOne K (size (r + 1) - 1) (u, emb M))
      have hsw := (generalLinear K).swap_block M (diag0 K r u)
      change permGL K (swapHalves r) (blockGL K r (M, diag0 K r u)) =
        blockGL K r (diag0 K r u, M) at hsw
      rw [hsw]
      exact hfactor u M
    rw [GH.push_comp_eq (GH.cross hij x b) hconj, ← GH.push_push, ← GH.push_push]
    change gtzMapN K (size (r + 1)) _ = 0
    rw [gtzMapN_cast K hsz, gtzMapN_blockOne K (size (r + 1) - 1) (by rw [size_succ]; omega),
      GH.push_push]
    have hsnd : (MonoidHom.snd Kˣ (GL (Fin (size (r + 1) - 1)) K)).comp φ =
        (emb.comp (MonoidHom.fst (GL (Rows r) K) Kˣ)).comp
          ((MonoidHom.id (GL (Rows r) K)).prodMap (1 : Kˣ →* Kˣ)) := by
      ext ⟨M, u⟩; rfl
    rw [hsnd, ← GH.push_push, GH.push_cross,
      GH.push_trivial (by decide : (-1 : ℤ) < 0) b, map_zero, map_zero, map_zero]

/-- Doubling formula `gtzMap K (r + 1) ∘ dbl_* = 2 • gtzMap K r` at every dyadic stage `r : ℕ`. -/
theorem gtzMap_dbl (K : Type) [Field K] [CharZero K] (r : ℕ)
    (x : GH (GL (Rows r) K) (-3)) :
    gtzMap K (r + 1) (GH.push ((generalLinear K).dbl r) x) =
      gtzMap K r x + gtzMap K r x := by
  have hex := (generalLinear K).diagonal_excess x
  rw [Blocks.double_apply, Blocks.stabilize_apply, Blocks.assemble_apply,
    gh_av_generalLinear, gh_av_generalLinear, gh_av_generalLinear] at hex
  have h0 : gtzMap K (r + 1)
      (GH.push ((generalLinear K).dbl r) x - (2 : ℚ) • GH.push ((generalLinear K).stab r) x) = 0 := by
    rw [hex]
    exact gtzMap_blockGL_mixed_zero K r _
  rw [map_sub, map_smul, gtzMap_stab K r x, two_smul] at h0
  exact sub_eq_zero.mp h0

/-- The GTZ all-rank flag cross-ratio homomorphism on the stable homology limit `Limit3 K`. -/
def gtzLimit (K : Type) [Field K] [CharZero K] : Limit3 K →ₗ[ℚ] BlochGroup K :=
  telGLDesc3 (gtzMap K) (gtzMap_stab K) (gtzMap_dbl K)

@[simp] theorem gtzLimit_stageGL3 (K : Type) [Field K] [CharZero K] (r : ℕ)
    (x : GH (GL (Rows r) K) (-3)) :
    gtzLimit K (stageGL3 K r x) = gtzMap K r x :=
  telGLDesc3_stageGL3 (gtzMap K) (gtzMap_stab K) (gtzMap_dbl K) r x

/-- Compatibility of `gtzLimit` with stage `r = 1` (`GL_2(K)`). -/
@[simp] theorem gtzLimit_stage1 (K : Type) [Field K] [CharZero K]
    (x : GH (GL (Rows 1) K) (-3)) :
    gtzLimit K (stageGL3 K 1 x) = gtzMap K 1 x :=
  gtzLimit_stageGL3 K 1 x

/-- Naturality of `gtzLimit` with respect to embeddings of characteristic-`0` fields. -/
theorem gtzLimit_natural {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]
    (f : F →+* E) (x : Limit3 F) :
    sendBloch f (gtzLimit F x) = gtzLimit E (limit3Map f x) :=
  telGLDesc3_natural f (sendBloch f)
    (gtzMap F) (gtzMap_stab F) (gtzMap_dbl F)
    (gtzMap E) (gtzMap_stab E) (gtzMap_dbl E)
    (fun r y => gtzMap_natural f r y) x

end LimitDescent

end Ramakrishnan.BorelSurge
