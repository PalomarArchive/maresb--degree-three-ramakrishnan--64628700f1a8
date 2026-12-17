module

public import DegreeThree.Q23Imports
public import DegreeThree.Q23Transport
public import DegreeThree.Q23Paths
public import DegreeThree.Q23Rows
public import DegreeThree.Q23Rogers

/-!
# Arbitrary-`m` Block Period Matrix, Rational Isotropic Subspace Transport,
# and `HGeometric` of the Degree-3 Extension `TMatrix.step 1 (τ² * qVal)`

This module generalizes `Q23Blocks`, `Q23Pullback`, and `Q23Obstruction` from
the 3-point half-surgery configuration to an arbitrary `m`-point rational
isotropic configuration `(z, n, A, B, P_K, R_W, L, rSh, bSh)`, and constructs
the `HGeometric` realization of the `2 × 2` period extension
`TMatrix.step 1 (tatePeriod ^ 2 * qVal)` as a subquotient of `blocks m z hz`.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate
open Matrix
open scoped ComplexConjugate BigOperators

namespace Ramakrishnan

attribute [local instance] FreeLine.assembled HComparisonTheorem.assembled

local notation "τ" => tatePeriod

/-! ## 1. Arbitrary-`m` Block Period Matrix -/

/-- Index type for the `(1 + m)`-block period matrix: one `ℚ(0)` anchor plus `m` copies of `Q23.Ix`. -/
def Idx : ℕ → Type
  | 0 => Unit
  | m + 1 => Idx m ⊕ Q23.Ix

instance instDecidableEqIdx : ∀ m, DecidableEq (Idx m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 =>
    letI := instDecidableEqIdx m
    inferInstanceAs (DecidableEq (Idx m ⊕ Q23.Ix))

instance instFintypeIdx : ∀ m, Fintype (Idx m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 =>
    letI := instFintypeIdx m
    inferInstanceAs (Fintype (Idx m ⊕ Q23.Ix))

/-- The `ℚ(0)` anchor coordinate in `Idx m`. -/
def anchor : ∀ {m : ℕ}, Idx m
  | 0 => ()
  | _ + 1 => Sum.inl anchor

/-- Embedding of block `i : Fin m` and word `w : Q23.Ix` into `Idx m`. -/
def pos : ∀ {m : ℕ}, Fin m → Q23.Ix → Idx m
  | 0 => Fin.elim0
  | _ + 1 => Fin.lastCases Sum.inr (fun i w => Sum.inl (pos i w))

/-- Direct sum of `TMatrix.tate 0` with `Q23.P (z i) (hz i)` for `i : Fin m`. -/
def blocks : ∀ (m : ℕ) (z : Fin m → ℂ), (∀ i, Q23.Good (z i)) → TMatrix (Idx m)
  | 0, _, _ => TMatrix.tate 0
  | m + 1, z, hz =>
    (blocks m (z ∘ Fin.castSucc) (fun i => hz i.castSucc)).sum
      (Q23.P (z (Fin.last m)) (hz (Fin.last m)))

lemma blocks_conjugate {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (σ : GalC) (ha : ∀ i, z i ∈ qbar) (ht : ∀ i, Q23.Good (σ (z i))) :
    HConjugate σ (blocks m z hz).toSys (blocks m (σ ∘ z) ht).toSys := by
  induction m with
  | zero =>
    change HConjugate σ (TMatrix.tate 0).toSys (TMatrix.tate 0).toSys
    rw [TMatrix.tate_zero_toSys]
    exact HConjugate.unit
  | succ m ih =>
    change HConjugate σ
      ((blocks m (z ∘ Fin.castSucc) (fun i => hz i.castSucc)).sum
        (Q23.P (z (Fin.last m)) (hz (Fin.last m)))).toSys
      ((blocks m ((σ ∘ z) ∘ Fin.castSucc) (fun i => ht i.castSucc)).sum
        (Q23.P (σ (z (Fin.last m))) (ht (Fin.last m)))).toSys
    rw [TMatrix.sum_toSys, TMatrix.sum_toSys]
    exact (ih (z := z ∘ Fin.castSucc) (fun i => hz i.castSucc)
        (fun i => ha i.castSucc) (fun i => ht i.castSucc)).sum
      (Q23.path_conjugate σ _ (ha (Fin.last m)) (hz (Fin.last m)) (ht (Fin.last m)))

/-- Extract word `w` across all `m` blocks. -/
def row {m : ℕ} (w : Q23.Ix) (v : Idx m → ℂ) : Fin m → ℂ :=
  fun i => v (pos i w)

abbrev topRow {m : ℕ} (v : Idx m → ℂ) : Fin m → ℂ := row Q23.nilW v
abbrev u {m : ℕ} (v : Idx m → ℂ) : Fin m → ℂ := row (Q23.oneW false) v
abbrev h {m : ℕ} (v : Idx m → ℂ) : Fin m → ℂ := row (Q23.oneW true) v

/-- Combined length-1 coordinates `(u v, h v) : Fin m ⊕ Fin m → ℂ`. -/
def uh {m : ℕ} (v : Idx m → ℂ) : Fin m ⊕ Fin m → ℂ :=
  Sum.elim (u v) (h v)

/-- Weighted alternating length-2 row. -/
def lastRow {m : ℕ} (n : Fin m → ℚ) (v : Idx m → ℂ) : ℂ :=
  ∑ i : Fin m, (n i : ℂ) *
    ((row (Q23.twoW true false) v i - row (Q23.twoW false true) v i) / 2)

lemma deg_anchor {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i)) :
    (blocks m z hz).deg anchor = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (blocks m (z ∘ Fin.castSucc) (fun i => hz i.castSucc)).deg anchor = 0
    exact ih (z := z ∘ Fin.castSucc) (fun i => hz i.castSucc)

lemma pos_last {m : ℕ} (w : Q23.Ix) : pos (Fin.last m) w = Sum.inr w := by
  change Fin.lastCases Sum.inr (fun i w => Sum.inl (pos i w)) (Fin.last m) w = Sum.inr w
  rw [Fin.lastCases_last]

lemma pos_castSucc {m : ℕ} (j : Fin m) (w : Q23.Ix) :
    pos j.castSucc w = Sum.inl (pos j w) := by
  change Fin.lastCases Sum.inr (fun i w => Sum.inl (pos i w)) j.castSucc w = Sum.inl (pos j w)
  rw [Fin.lastCases_castSucc]

lemma deg_pos {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i)) (w : Q23.Ix) (i : Fin m) :
    (blocks m z hz).deg (pos i w) = w.val.length := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ i
    · rw [pos_last]
      rfl
    · intro j
      rw [pos_castSucc]
      exact ih (z := z ∘ Fin.castSucc) (fun k => hz k.castSucc) j

lemma grade_anchor {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (c : ℂˣ) (v : Idx m → ℂ) :
    ((gradeUnit (blocks m z hz).deg c).val *ᵥ v) anchor = v anchor := by
  simp [gradeUnit_val, mulVec_diagonal, deg_anchor]

lemma grade_row {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (w : Q23.Ix) (c : ℂˣ) (v : Idx m → ℂ) :
    row w ((gradeUnit (blocks m z hz).deg c).val *ᵥ v) =
      ((c : ℂ) ^ w.val.length) • row w v := by
  funext i
  simp [row, gradeUnit_val, mulVec_diagonal, deg_pos]

lemma blocks_apply_anchor {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (v : Idx m → ℂ) :
    ((blocks m z hz).P.val *ᵥ v) anchor = v anchor := by
  induction m with
  | zero =>
    change ∑ i : Unit, (TMatrix.tate 0).P () i * v i = v ()
    simp [TMatrix.tate_P_apply]
  | succ m ih =>
    let vL : Idx m → ℂ := fun x => v (Sum.inl x)
    let vR : Q23.Ix → ℂ := fun x => v (Sum.inr x)
    have hv : v = Sum.elim vL vR := by
      funext k; cases k <;> rfl
    have hcomp :
        ((blocks (m + 1) z hz).P.val *ᵥ v) anchor =
          ((blocks m (z ∘ Fin.castSucc) (fun i => hz i.castSucc)).P.val *ᵥ vL) anchor := by
      conv_lhs => rw [hv]
      change (fromBlocks (blocks m (z ∘ Fin.castSucc) (fun i => hz i.castSucc)).P.val 0 0
        (Q23.P (z (Fin.last m)) (hz (Fin.last m))).P.val *ᵥ Sum.elim vL vR) (Sum.inl anchor) = _
      simp [fromBlocks_mulVec]
    rw [hcomp, ih (z := z ∘ Fin.castSucc) (fun i => hz i.castSucc) vL]
    rfl

lemma blocks_apply_pos {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (i : Fin m) (v : Idx m → ℂ) (w : Q23.Ix) :
    row w ((blocks m z hz).P.val *ᵥ v) i =
      ((Q23.P (z i) (hz i)).P.val *ᵥ (v ∘ pos i)) w := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    let vL : Idx m → ℂ := fun x => v (Sum.inl x)
    let vR : Q23.Ix → ℂ := fun x => v (Sum.inr x)
    have hv : v = Sum.elim vL vR := by
      funext k; cases k <;> rfl
    refine Fin.lastCases ?_ ?_ i
    · have hvR : v ∘ pos (Fin.last m) = vR := by
        funext u; simp [vR, pos_last]
      rw [hvR]
      conv_lhs => rw [hv]
      rw [row, pos_last]
      change (fromBlocks (blocks m (z ∘ Fin.castSucc) (fun k => hz k.castSucc)).P.val 0 0
        (Q23.P (z (Fin.last m)) (hz (Fin.last m))).P.val *ᵥ Sum.elim vL vR) (Sum.inr w) = _
      simp [fromBlocks_mulVec]
    · intro j
      have hvL : v ∘ pos j.castSucc = vL ∘ pos j := by
        funext u; simp [vL, pos_castSucc]
      rw [hvL]
      have h1 :
          row w ((blocks (m + 1) z hz).P.val *ᵥ v) j.castSucc =
            row w ((blocks m (z ∘ Fin.castSucc) (fun k => hz k.castSucc)).P.val *ᵥ vL) j := by
        conv_lhs => rw [hv]
        rw [row, pos_castSucc]
        change (fromBlocks (blocks m (z ∘ Fin.castSucc) (fun k => hz k.castSucc)).P.val 0 0
          (Q23.P (z (Fin.last m)) (hz (Fin.last m))).P.val *ᵥ Sum.elim vL vR)
          (Sum.inl (pos j w)) = _
        simp [fromBlocks_mulVec, row]
      rw [h1, ih (z := z ∘ Fin.castSucc) (fun k => hz k.castSucc) j vL]
      rfl

/-! ## Basic linearity and twist lemmas -/

lemma row_add {m : ℕ} (w : Q23.Ix) (v v' : Idx m → ℂ) :
    row w (v + v') = row w v + row w v' := rfl

lemma row_smul {m : ℕ} (w : Q23.Ix) (c : ℂ) (v : Idx m → ℂ) :
    row w (c • v) = c • row w v := rfl

lemma row_twist {m : ℕ} (w : Q23.Ix) (σ : GalC) (v : Idx m → ℂ) :
    row w (twist σ v) = twist σ (row w v) := rfl

lemma uh_zero {m : ℕ} : uh (0 : Idx m → ℂ) = 0 := by
  funext k; cases k <;> rfl

lemma uh_add {m : ℕ} (v v' : Idx m → ℂ) : uh (v + v') = uh v + uh v' := by
  funext k; cases k <;> rfl

lemma uh_smul {m : ℕ} (c : ℂ) (v : Idx m → ℂ) : uh (c • v) = c • uh v := by
  funext k; cases k <;> rfl

lemma uh_twist {m : ℕ} (σ : GalC) (v : Idx m → ℂ) :
    uh (twist σ v) = twist σ (uh v) := by
  funext k; cases k <;> rfl

lemma lastRow_zero {m : ℕ} (n : Fin m → ℚ) : lastRow n 0 = 0 := by
  simp [lastRow, row]

lemma lastRow_add {m : ℕ} (n : Fin m → ℚ) (v v' : Idx m → ℂ) :
    lastRow n (v + v') = lastRow n v + lastRow n v' := by
  simp only [lastRow, row_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma lastRow_smul {m : ℕ} (n : Fin m → ℚ) (c : ℂ) (v : Idx m → ℂ) :
    lastRow n (c • v) = c * lastRow n v := by
  simp only [lastRow, row_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma lastRow_twist {m : ℕ} (n : Fin m → ℚ) (σ : GalC) (v : Idx m → ℂ) :
    lastRow n (twist σ v) = σ (lastRow n v) := by
  simp only [lastRow, row_twist, map_sum, map_mul, map_div₀, map_sub, map_ratCast, map_ofNat]
  rfl

lemma mulVec_rat_twist {α β : Type} [Fintype β]
    (M : Matrix α β ℚ) (σ : GalC) (v : β → ℂ) :
    M.map (algebraMap ℚ ℂ) *ᵥ twist σ v = twist σ (M.map (algebraMap ℚ ℂ) *ᵥ v) := by
  funext i
  change ∑ j, ((M i j : ℚ) : ℂ) * σ (v j) = σ (∑ j, ((M i j : ℚ) : ℂ) * v j)
  simp [map_sum, map_mul, map_ratCast]

/-! ## Pullback formulas and symplectic pairing -/

def X {m : ℕ} (z : Fin m → ℂ) : Fin m → ℂ := fun i => Complex.log (z i)
def Y {m : ℕ} (z : Fin m → ℂ) : Fin m → ℂ := fun i => Complex.log (1 - z i)
def xy {m : ℕ} (z : Fin m → ℂ) : Fin m ⊕ Fin m → ℂ := Sum.elim (X z) (Y z)
def shVec {m : ℕ} (rSh bSh : Fin m → ℚ) : Fin m ⊕ Fin m → ℂ :=
  Sum.elim (fun i => (rSh i : ℂ)) (fun i => (bSh i : ℂ))

def F {m : ℕ} (n : Fin m → ℚ) (z : Fin m → ℂ) : ℂ :=
  ∑ i : Fin m, (n i : ℂ) * Q23.rogers (z i)

/-- Weighted symplectic form `∑ i, n i * (p (inr i) * q (inl i) - p (inl i) * q (inr i))`. -/
def symp {m : ℕ} (n : Fin m → ℚ) (p q : Fin m ⊕ Fin m → ℂ) : ℂ :=
  ∑ i : Fin m, (n i : ℂ) * (p (Sum.inr i) * q (Sum.inl i) - p (Sum.inl i) * q (Sum.inr i))

/-- Real weighted symplectic form. -/
def sympR {m : ℕ} (n : Fin m → ℚ) (p q : Fin m ⊕ Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (n i : ℝ) * (p (Sum.inr i) * q (Sum.inl i) - p (Sum.inl i) * q (Sum.inr i))

lemma symp_self {m : ℕ} (n : Fin m → ℚ) (p : Fin m ⊕ Fin m → ℂ) : symp n p p = 0 := by
  simp only [symp]
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

lemma symp_skew {m : ℕ} (n : Fin m → ℚ) (p q : Fin m ⊕ Fin m → ℂ) :
    symp n p q = -symp n q p := by
  simp only [symp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma symp_add_left {m : ℕ} (n : Fin m → ℚ) (p₁ p₂ q : Fin m ⊕ Fin m → ℂ) :
    symp n (p₁ + p₂) q = symp n p₁ q + symp n p₂ q := by
  simp only [symp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma symp_add_right {m : ℕ} (n : Fin m → ℚ) (p q₁ q₂ : Fin m ⊕ Fin m → ℂ) :
    symp n p (q₁ + q₂) = symp n p q₁ + symp n p q₂ := by
  simp only [symp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma symp_smul_left {m : ℕ} (n : Fin m → ℚ) (c : ℂ) (p q : Fin m ⊕ Fin m → ℂ) :
    symp n (c • p) q = c * symp n p q := by
  simp only [symp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma symp_smul_right {m : ℕ} (n : Fin m → ℚ) (c : ℂ) (p q : Fin m ⊕ Fin m → ℂ) :
    symp n p (c • q) = c * symp n p q := by
  simp only [symp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma symp_sub_right {m : ℕ} (n : Fin m → ℚ) (p q₁ q₂ : Fin m ⊕ Fin m → ℂ) :
    symp n p (q₁ - q₂) = symp n p q₁ - symp n p q₂ := by
  rw [sub_eq_add_neg, symp_add_right, ← neg_one_smul ℂ q₂, symp_smul_right]
  ring

lemma symp_twist_right {m : ℕ} (n rSh bSh : Fin m → ℚ) (σ : GalC)
    (q : Fin m ⊕ Fin m → ℂ) :
    symp n (shVec rSh bSh) (twist σ q) = σ (symp n (shVec rSh bSh) q) := by
  simp only [symp, shVec, Sum.elim_inl, Sum.elim_inr, map_sum, map_mul, map_sub, map_ratCast]
  rfl

lemma symp_isotropic {m r : ℕ} (n : Fin m → ℚ) (A B : Matrix (Fin m) (Fin r) ℚ)
    (hsym : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A)
    (v w : Fin r → ℂ) :
    symp n ((Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ v)
           ((Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ w) = 0 := by
  set AC := A.map (algebraMap ℚ ℂ)
  set BC := B.map (algebraMap ℚ ℂ)
  set DC := Matrix.diagonal (fun i => (n i : ℂ))
  have hsymC : ACᵀ * DC * BC = BCᵀ * DC * AC := by
    have h1 := congrArg (Matrix.map · (algebraMap ℚ ℂ)) hsym
    simpa [AC, BC, DC, Matrix.map_mul, Matrix.transpose_map, Matrix.diagonal_map] using h1
  have hquad (M N : Matrix (Fin m) (Fin r) ℂ) :
      ∑ i : Fin m, (n i : ℂ) * ((M *ᵥ v) i * (N *ᵥ w) i) =
      v ⬝ᵥ ((Mᵀ * DC * N) *ᵥ w) := by
    symm
    calc
      v ⬝ᵥ ((Mᵀ * DC * N) *ᵥ w)
          = (v ᵥ* Mᵀ) ⬝ᵥ (DC *ᵥ (N *ᵥ w)) := by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      _ = (M *ᵥ v) ⬝ᵥ (DC *ᵥ (N *ᵥ w)) := by rw [vecMul_transpose]
      _ = ∑ i : Fin m, (n i : ℂ) * ((M *ᵥ v) i * (N *ᵥ w) i) := by
            simp only [dotProduct, DC, mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  have hsub :
      symp n ((Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ v)
             ((Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ w) =
      (∑ i : Fin m, (n i : ℂ) * ((BC *ᵥ v) i * (AC *ᵥ w) i)) -
      (∑ i : Fin m, (n i : ℂ) * ((AC *ᵥ v) i * (BC *ᵥ w) i)) := by
    simp only [symp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [AC, BC, mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr]
    ring
  rw [hsub, hquad BC AC, hquad AC BC, hsymC, sub_self]

lemma sympR_isotropic {m r : ℕ} (n : Fin m → ℚ) (A B : Matrix (Fin m) (Fin r) ℚ)
    (hsym : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A)
    (v w : Fin r → ℝ) :
    sympR n ((Matrix.fromRows A B).map (algebraMap ℚ ℝ) *ᵥ v)
            ((Matrix.fromRows A B).map (algebraMap ℚ ℝ) *ᵥ w) = 0 := by
  have hC := symp_isotropic n A B hsym (fun j => (v j : ℂ)) (fun j => (w j : ℂ))
  have hre := congrArg Complex.re hC
  rw [Complex.zero_re] at hre
  convert hre using 1
  simp only [sympR, symp, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinl (x : Fin r → ℝ) :
      ((Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ (fun j => (x j : ℂ))) (Sum.inl i) =
      (((Matrix.fromRows A B).map (algebraMap ℚ ℝ) *ᵥ x) (Sum.inl i) : ℂ) := by
    simp [mulVec, dotProduct]
  have hinr (x : Fin r → ℝ) :
      ((Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ (fun j => (x j : ℂ))) (Sum.inr i) =
      (((Matrix.fromRows A B).map (algebraMap ℚ ℝ) *ᵥ x) (Sum.inr i) : ℂ) := by
    simp [mulVec, dotProduct]
  rw [hinl, hinr, hinl, hinr]
  norm_cast

lemma top_image {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i)) (v : Idx m → ℂ) :
    topRow ((blocks m z hz).P.val *ᵥ v) = topRow v := by
  funext i
  rw [topRow, blocks_apply_pos, Q23.P, Q23.row_zero]
  rfl

lemma mid_image {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (v : Idx m → ℂ) (a : ℂ) (ha : ∀ i, topRow v i = a) :
    uh ((blocks m z hz).P.val *ᵥ v) = a • xy z + τ • uh v := by
  funext k
  cases k with
  | inl i =>
    change u ((blocks m z hz).P.val *ᵥ v) i = a * X z i + τ * u v i
    rw [u, blocks_apply_pos, Q23.P, Q23.row_one, Q23.path_zero (hz i)]
    change topRow v i * X z i + τ * u v i = a * X z i + τ * u v i
    rw [ha]
  | inr i =>
    change h ((blocks m z hz).P.val *ᵥ v) i = a * Y z i + τ * h v i
    rw [h, blocks_apply_pos, Q23.P, Q23.row_one, Q23.path_one (hz i)]
    change topRow v i * Y z i + τ * h v i = a * Y z i + τ * h v i
    rw [ha]

lemma alt_image {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (v : Idx m → ℂ) (a : ℂ) (ha : ∀ i, topRow v i = a) (i : Fin m) :
    (row (Q23.twoW true false) ((blocks m z hz).P.val *ᵥ v) i -
     row (Q23.twoW false true) ((blocks m z hz).P.val *ᵥ v) i) / 2 =
    a * Q23.rogers (z i) + τ / 2 * (Y z i * u v i - X z i * h v i) +
      τ ^ 2 * ((row (Q23.twoW true false) v i - row (Q23.twoW false true) v i) / 2) := by
  rw [blocks_apply_pos, blocks_apply_pos, Q23.P, Q23.row_two, Q23.row_two,
    Q23.path_one (hz i), Q23.path_zero (hz i), ← Q23.rogers_eq (hz i)]
  have he : (v ∘ pos i) Q23.nilW = a := ha i
  rw [he]
  simp only [X, Y, u, h, row, Function.comp_apply]
  ring

lemma last_image {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (v : Idx m → ℂ) (a : ℂ) (ha : ∀ i, topRow v i = a) :
    lastRow n ((blocks m z hz).P.val *ᵥ v) =
      a * F n z + τ / 2 * symp n (xy z) (uh v) + τ ^ 2 * lastRow n v := by
  simp only [lastRow, F, symp, xy, uh, Sum.elim_inl, Sum.elim_inr,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [alt_image hz v a ha i]
  ring

/-! ## 2. General Rational Isotropic Subspace Transport -/

/-- Normalized period value `qVal` associated to `(z, n, rSh, bSh)`. -/
def qVal {m : ℕ} (z : Fin m → ℂ) (n rSh bSh : Fin m → ℚ) : ℂ :=
  (∑ i : Fin m, (n i : ℂ) * (Q23.rogers (z i) +
    (τ / 2) * ((bSh i : ℂ) * Complex.log (z i) - (rSh i : ℂ) * Complex.log (1 - z i)))) / τ ^ 2

lemma tatePeriod_sq_mul_qVal {m : ℕ} (z : Fin m → ℂ) (n rSh bSh : Fin m → ℚ) :
    τ ^ 2 * qVal z n rSh bSh = F n z + (τ / 2) * symp n (shVec rSh bSh) (xy z) := by
  rw [qVal, mul_div_cancel₀ _ (pow_ne_zero 2 tatePeriod_ne_zero)]
  simp only [F, symp, shVec, xy, X, Y, Sum.elim_inl, Sum.elim_inr,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- De Rham subspace `U_dR` (codimension `m` on top rows, projected by `P_K` on length-1 rows). -/
def U_dR {m : ℕ} (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) :
    Submodule ℂ (Idx m → ℂ) where
  carrier := {v | (∀ i, topRow v i = v anchor) ∧ P_K.map (algebraMap ℚ ℂ) *ᵥ uh v = 0}
  zero_mem' := ⟨fun _ => rfl, by rw [uh_zero, mulVec_zero]⟩
  add_mem' := by
    rintro v w ⟨ha, hb⟩ ⟨ha', hb'⟩
    refine ⟨fun i => congrArg₂ (· + ·) (ha i) (ha' i), ?_⟩
    rw [uh_add, mulVec_add, hb, hb', add_zero]
  smul_mem' := by
    rintro c v ⟨ha, hb⟩
    refine ⟨fun i => congrArg (c * ·) (ha i), ?_⟩
    rw [uh_smul, mulVec_smul, hb, smul_zero]

lemma U_dR_rat {m : ℕ} (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) :
    DefinedOver ℚ (SetLike.coe (U_dR P_K)) := by
  rintro σ _ v ⟨ha, hb⟩
  refine ⟨fun i => congrArg σ (ha i), ?_⟩
  rw [uh_twist, mulVec_rat_twist, hb]
  funext k; exact map_zero σ

lemma U_dR_grade {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) (c : ℂˣ) :
    MatStable (gradeUnit (blocks m z hz).deg c).val (U_dR P_K) := by
  rintro v ⟨ha, hb⟩
  refine ⟨fun i => ?_, ?_⟩
  · unfold topRow
    rw [grade_row, grade_anchor, Pi.smul_apply]
    simp [Q23.nilW, ha i]
  · have huh : uh ((gradeUnit (blocks m z hz).deg c).val *ᵥ v) = (c : ℂ) • uh v := by
      funext k
      cases k with
      | inl i =>
        change u ((gradeUnit (blocks m z hz).deg c).val *ᵥ v) i = (c : ℂ) * u v i
        unfold u; rw [grade_row]; simp [Q23.oneW]
      | inr i =>
        change h ((gradeUnit (blocks m z hz).deg c).val *ᵥ v) i = (c : ℂ) * h v i
        unfold h; rw [grade_row]; simp [Q23.oneW]
    rw [huh, mulVec_smul, hb, smul_zero]

/-- Betti pullback `U_bet = pre (blocks m z hz) (U_dR P_K)`. -/
def U_bet {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) : Submodule ℂ (Idx m → ℂ) :=
  Q23.pre (blocks m z hz) (U_dR P_K)

/-- De Rham test subspace `D_gen = U_dR ∩ {lastRow n = 0}`. -/
def D_gen {m : ℕ} (n : Fin m → ℚ) (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) :
    Submodule ℂ (Idx m → ℂ) where
  carrier := {v | (∀ i, topRow v i = v anchor) ∧
    P_K.map (algebraMap ℚ ℂ) *ᵥ uh v = 0 ∧ lastRow n v = 0}
  zero_mem' := ⟨fun _ => rfl, by rw [uh_zero, mulVec_zero], lastRow_zero n⟩
  add_mem' := by
    rintro v w ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩
    refine ⟨fun i => congrArg₂ (· + ·) (ha i) (ha' i), ?_, ?_⟩
    · rw [uh_add, mulVec_add, hb, hb', add_zero]
    · rw [lastRow_add, hc, hc', add_zero]
  smul_mem' := by
    rintro c v ⟨ha, hb, hc⟩
    refine ⟨fun i => congrArg (c * ·) (ha i), ?_, ?_⟩
    · rw [uh_smul, mulVec_smul, hb, smul_zero]
    · rw [lastRow_smul, hc, mul_zero]

lemma D_gen_rat {m : ℕ} (n : Fin m → ℚ) (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) :
    DefinedOver ℚ (SetLike.coe (D_gen n P_K)) := by
  rintro σ _ v ⟨ha, hb, hc⟩
  refine ⟨fun i => congrArg σ (ha i), ?_, ?_⟩
  · rw [uh_twist, mulVec_rat_twist, hb]
    funext k; exact map_zero σ
  · rw [lastRow_twist, hc, map_zero]

lemma D_gen_grade {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) (c : ℂˣ) :
    MatStable (gradeUnit (blocks m z hz).deg c).val (D_gen n P_K) := by
  rintro v ⟨ha, hb, hc⟩
  have ⟨ha', hb'⟩ := U_dR_grade hz P_K c ⟨ha, hb⟩
  refine ⟨ha', hb', ?_⟩
  have hlast : lastRow n ((gradeUnit (blocks m z hz).deg c).val *ᵥ v) = (c : ℂ) ^ 2 * lastRow n v := by
    simp only [lastRow, grade_row, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Q23.twoW]
    ring
  rw [hlast, hc, mul_zero]

lemma xy_eq_AB_add_sh {m r : ℕ} {z : Fin m → ℂ}
    (A B : Matrix (Fin m) (Fin r) ℚ) (L : Fin r → ℂ) (rSh bSh : Fin m → ℚ)
    (hX : ∀ i, Complex.log (z i) = (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (rSh i : ℂ))
    (hY : ∀ i, Complex.log (1 - z i) = (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (bSh i : ℂ)) :
    xy z = (Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ L + τ • shVec rSh bSh := by
  funext k
  cases k with
  | inl i =>
    simpa [xy, X, shVec, mulVec, dotProduct] using hX i
  | inr i =>
    simpa [xy, Y, shVec, mulVec, dotProduct] using hY i

lemma mem_U_bet_iff {m r : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (A B : Matrix (Fin m) (Fin r) ℚ)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (hker : P_K * Matrix.fromRows A B = 0)
    (L : Fin r → ℂ) (rSh bSh : Fin m → ℚ)
    (hX : ∀ i, Complex.log (z i) = (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (rSh i : ℂ))
    (hY : ∀ i, Complex.log (1 - z i) = (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (bSh i : ℂ))
    (v : Idx m → ℂ) :
    v ∈ U_bet hz P_K ↔
      (∀ i, topRow v i = v anchor) ∧
      P_K.map (algebraMap ℚ ℂ) *ᵥ (uh v + v anchor • shVec rSh bSh) = 0 := by
  rw [U_bet, Q23.mem_pre]
  change ((∀ i, topRow ((blocks m z hz).P.val *ᵥ v) i = ((blocks m z hz).P.val *ᵥ v) anchor) ∧
    P_K.map (algebraMap ℚ ℂ) *ᵥ uh ((blocks m z hz).P.val *ᵥ v) = 0) ↔ _
  rw [top_image, blocks_apply_anchor]
  refine and_congr_right fun ha => ?_
  rw [mid_image hz v (v anchor) ha, xy_eq_AB_add_sh A B L rSh bSh hX hY]
  have hkerC : P_K.map (algebraMap ℚ ℂ) * (Matrix.fromRows A B).map (algebraMap ℚ ℂ) = 0 := by
    rw [← Matrix.map_mul, hker, Matrix.map_zero (algebraMap ℚ ℂ) (map_zero _)]
  have h1 :
      P_K.map (algebraMap ℚ ℂ) *ᵥ
        (v anchor • ((Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ L + τ • shVec rSh bSh) +
          τ • uh v) =
      τ • (P_K.map (algebraMap ℚ ℂ) *ᵥ (uh v + v anchor • shVec rSh bSh)) := by
    rw [smul_add, mulVec_add, mulVec_add, mulVec_smul, mulVec_mulVec, hkerC, zero_mulVec,
      smul_zero, zero_add, smul_comm (v anchor) τ, mulVec_smul, mulVec_smul, mulVec_smul,
      ← smul_add, add_comm, mulVec_add, mulVec_smul]
  rw [h1, smul_eq_zero]
  exact or_iff_right tatePeriod_ne_zero

lemma U_bet_rat {m r : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (A B : Matrix (Fin m) (Fin r) ℚ)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (hker : P_K * Matrix.fromRows A B = 0)
    (L : Fin r → ℂ) (rSh bSh : Fin m → ℚ)
    (hX : ∀ i, Complex.log (z i) = (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (rSh i : ℂ))
    (hY : ∀ i, Complex.log (1 - z i) = (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (bSh i : ℂ)) :
    DefinedOver ℚ (SetLike.coe (U_bet hz P_K)) := by
  intro σ _ v hv
  obtain ⟨ha, hb⟩ := (mem_U_bet_iff hz A B P_K hker L rSh bSh hX hY v).mp hv
  apply (mem_U_bet_iff hz A B P_K hker L rSh bSh hX hY (twist σ v)).mpr
  refine ⟨fun i => congrArg σ (ha i), ?_⟩
  have hsh : twist σ (shVec rSh bSh) = shVec rSh bSh := by
    funext k; cases k <;> simp [shVec, twist]
  have htw :
      uh (twist σ v) + (twist σ v) anchor • shVec rSh bSh =
        twist σ (uh v + v anchor • shVec rSh bSh) := by
    funext k
    have hk : σ (shVec rSh bSh k) = shVec rSh bSh k := congrFun hsh k
    change uh (twist σ v) k + σ (v anchor) * shVec rSh bSh k =
      σ (uh v k + v anchor * shVec rSh bSh k)
    rw [uh_twist, map_add, map_mul, hk]
    rfl
  rw [htw, mulVec_rat_twist, hb]
  funext k; exact map_zero σ

lemma map_one_sub_compl {m r : ℕ}
    (A B : Matrix (Fin m) (Fin r) ℚ)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ)
    (hcompl : 1 - P_K = Matrix.fromRows A B * R_W) :
    (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) - P_K.map (algebraMap ℚ ℂ) =
      (Matrix.fromRows A B).map (algebraMap ℚ ℂ) * R_W.map (algebraMap ℚ ℂ) := by
  rw [← Matrix.map_mul, ← hcompl, Matrix.map_sub _ (map_sub (algebraMap ℚ ℂ)),
    Matrix.map_one (algebraMap ℚ ℂ) (map_zero _) (map_one _)]

/-- Key algebraic identity on `U_bet`: the period matrix turns `lastRow n` into
`τ² * (lastRow n v + (1/2) * ω(sh, uh v)) + (τ² * qVal) * v anchor`. -/
lemma last_image_on_U_bet {m r : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (A B : Matrix (Fin m) (Fin r) ℚ)
    (hsym : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ)
    (hker : P_K * Matrix.fromRows A B = 0)
    (hcompl : 1 - P_K = Matrix.fromRows A B * R_W)
    (L : Fin r → ℂ) (rSh bSh : Fin m → ℚ)
    (hX : ∀ i, Complex.log (z i) = (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (rSh i : ℂ))
    (hY : ∀ i, Complex.log (1 - z i) = (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (bSh i : ℂ))
    {v : Idx m → ℂ} (hv : v ∈ U_bet hz P_K) :
    lastRow n ((blocks m z hz).P.val *ᵥ v) =
      τ ^ 2 * (lastRow n v + (1 / 2 : ℂ) * symp n (shVec rSh bSh) (uh v)) +
        (τ ^ 2 * qVal z n rSh bSh) * v anchor := by
  obtain ⟨ha, hb⟩ := (mem_U_bet_iff hz A B P_K hker L rSh bSh hX hY v).mp hv
  rw [last_image hz n v (v anchor) ha]
  set a := v anchor
  set sh := shVec rSh bSh
  set AB := (Matrix.fromRows A B).map (algebraMap ℚ ℂ)
  set wv := R_W.map (algebraMap ℚ ℂ) *ᵥ (uh v + a • sh)
  have hcomplC := map_one_sub_compl A B P_K R_W hcompl
  have huh_eq : uh v + a • sh = AB *ᵥ wv := by
    calc
      uh v + a • sh
          = (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) *ᵥ (uh v + a • sh) -
              P_K.map (algebraMap ℚ ℂ) *ᵥ (uh v + a • sh) := by
            rw [one_mulVec, hb, sub_zero]
      _ = ((1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) - P_K.map (algebraMap ℚ ℂ)) *ᵥ
            (uh v + a • sh) := by
            rw [sub_mulVec]
      _ = AB *ᵥ wv := by
            rw [hcomplC, mulVec_mulVec]
  have huh_sub : uh v = AB *ᵥ wv - a • sh := eq_sub_of_add_eq huh_eq
  have hxy : xy z = AB *ᵥ L + τ • sh := xy_eq_AB_add_sh A B L rSh bSh hX hY
  have hAB_L : symp n (AB *ᵥ L) sh = -symp n sh (xy z) := by
    rw [hxy, symp_add_right, symp_smul_right, symp_self, mul_zero, add_zero, symp_skew]
  have hAB_wv : symp n sh (AB *ᵥ wv) = symp n sh (uh v) := by
    rw [← huh_eq, symp_add_right, symp_smul_right, symp_self, mul_zero, add_zero]
  have hcross : symp n (xy z) (uh v) = a * symp n sh (xy z) + τ * symp n sh (uh v) := by
    conv_lhs => rw [hxy, huh_sub]
    rw [symp_add_left, symp_sub_right, symp_sub_right,
      symp_isotropic n A B hsym L wv,
      symp_smul_right, symp_smul_left, symp_smul_left, symp_smul_right,
      symp_self, hAB_L, hAB_wv]
    ring
  rw [hcross, tatePeriod_sq_mul_qVal]
  ring

lemma criterion_gen {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ) (v : Idx m → ℂ) :
    v ∈ Q23.pre (blocks m z hz) (D_gen n P_K) ↔
      (∀ i, topRow v i = v anchor) ∧
      P_K.map (algebraMap ℚ ℂ) *ᵥ (v anchor • xy z + τ • uh v) = 0 ∧
      v anchor * F n z + τ / 2 * symp n (xy z) (uh v) + τ ^ 2 * lastRow n v = 0 := by
  rw [Q23.mem_pre]
  change ((∀ i, topRow ((blocks m z hz).P.val *ᵥ v) i = ((blocks m z hz).P.val *ᵥ v) anchor) ∧
    P_K.map (algebraMap ℚ ℂ) *ᵥ uh ((blocks m z hz).P.val *ᵥ v) = 0 ∧
    lastRow n ((blocks m z hz).P.val *ᵥ v) = 0) ↔ _
  rw [top_image, blocks_apply_anchor]
  exact and_congr_right fun ha => by
    rw [mid_image hz v (v anchor) ha, last_image hz n v (v anchor) ha]

lemma source_criterion_gen {m r : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (A B : Matrix (Fin m) (Fin r) ℚ)
    (hsym : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ)
    (hker : P_K * Matrix.fromRows A B = 0)
    (hcompl : 1 - P_K = Matrix.fromRows A B * R_W)
    (L : Fin r → ℂ) (rSh bSh : Fin m → ℚ)
    (hX : ∀ i, Complex.log (z i) = (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (rSh i : ℂ))
    (hY : ∀ i, Complex.log (1 - z i) = (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (bSh i : ℂ))
    (q₀ : ℚ) (hq : qVal z n rSh bSh = (q₀ : ℂ)) (v : Idx m → ℂ) :
    v ∈ Q23.pre (blocks m z hz) (D_gen n P_K) ↔
      (∀ i, topRow v i = v anchor) ∧
      P_K.map (algebraMap ℚ ℂ) *ᵥ (uh v + v anchor • shVec rSh bSh) = 0 ∧
      lastRow n v + (1 / 2 : ℂ) * symp n (shVec rSh bSh) (uh v) + (q₀ : ℂ) * v anchor = 0 := by
  have hiff_u :
      v ∈ Q23.pre (blocks m z hz) (D_gen n P_K) ↔
        v ∈ U_bet hz P_K ∧ lastRow n ((blocks m z hz).P.val *ᵥ v) = 0 := by
    simp only [Q23.mem_pre, U_bet]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    tauto
  rw [hiff_u]
  constructor
  · rintro ⟨hvU, hlast⟩
    obtain ⟨ha, hb⟩ := (mem_U_bet_iff hz A B P_K hker L rSh bSh hX hY v).mp hvU
    refine ⟨ha, hb, ?_⟩
    rw [last_image_on_U_bet hz n A B hsym P_K R_W hker hcompl L rSh bSh hX hY hvU, hq] at hlast
    have hfac :
        τ ^ 2 * (lastRow n v + (1 / 2 : ℂ) * symp n (shVec rSh bSh) (uh v) +
          (q₀ : ℂ) * v anchor) = 0 := by
      linear_combination hlast
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 tatePeriod_ne_zero)
  · rintro ⟨ha, hb, hc⟩
    have hvU : v ∈ U_bet hz P_K :=
      (mem_U_bet_iff hz A B P_K hker L rSh bSh hX hY v).mpr ⟨ha, hb⟩
    refine ⟨hvU, ?_⟩
    rw [last_image_on_U_bet hz n A B hsym P_K R_W hker hcompl L rSh bSh hX hY hvU, hq]
    linear_combination τ ^ 2 * hc

theorem source_rational_gen {m r : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (A B : Matrix (Fin m) (Fin r) ℚ)
    (hsym : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ)
    (hker : P_K * Matrix.fromRows A B = 0)
    (hcompl : 1 - P_K = Matrix.fromRows A B * R_W)
    (L : Fin r → ℂ) (rSh bSh : Fin m → ℚ)
    (hX : ∀ i, Complex.log (z i) = (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (rSh i : ℂ))
    (hY : ∀ i, Complex.log (1 - z i) = (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (bSh i : ℂ))
    (q₀ : ℚ) (hq : qVal z n rSh bSh = (q₀ : ℂ)) :
    DefinedOver ℚ (SetLike.coe (Q23.pre (blocks m z hz) (D_gen n P_K))) := by
  intro σ hσ v hv
  obtain ⟨ha, hb, hc⟩ :=
    (source_criterion_gen hz n A B hsym P_K R_W hker hcompl L rSh bSh hX hY q₀ hq v).mp hv
  apply (source_criterion_gen hz n A B hsym P_K R_W hker hcompl L rSh bSh hX hY q₀ hq
    (twist σ v)).mpr
  have hvU : v ∈ U_bet hz P_K :=
    (mem_U_bet_iff hz A B P_K hker L rSh bSh hX hY v).mpr ⟨ha, hb⟩
  have htwU : twist σ v ∈ U_bet hz P_K :=
    U_bet_rat hz A B P_K hker L rSh bSh hX hY σ hσ hvU
  obtain ⟨ha', hb'⟩ := (mem_U_bet_iff hz A B P_K hker L rSh bSh hX hY (twist σ v)).mp htwU
  refine ⟨ha', hb', ?_⟩
  rw [lastRow_twist, uh_twist, symp_twist_right]
  have h1 := congrArg σ hc
  simpa [map_add, map_mul, map_div₀, map_one, map_ofNat, map_ratCast] using h1

theorem target_rational_gen {m r : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (ha : ∀ i, z i ∈ qbar) (σ : GalC) (ht : ∀ i, Q23.Good (σ (z i)))
    (n : Fin m → ℚ) (A B : Matrix (Fin m) (Fin r) ℚ)
    (hsym : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ)
    (hker : P_K * Matrix.fromRows A B = 0)
    (hcompl : 1 - P_K = Matrix.fromRows A B * R_W)
    (L : Fin r → ℂ) (rSh bSh : Fin m → ℚ)
    (hX : ∀ i, Complex.log (z i) = (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (rSh i : ℂ))
    (hY : ∀ i, Complex.log (1 - z i) = (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (bSh i : ℂ))
    (q₀ : ℚ) (hq : qVal z n rSh bSh = (q₀ : ℂ)) :
    DefinedOver ℚ (SetLike.coe (Q23.pre (blocks m (σ ∘ z) ht) (D_gen n P_K))) :=
  Q23.transport_pre (blocks_conjugate hz σ ha ht) (D_gen n P_K) (D_gen_rat n P_K)
    (D_gen_grade hz n P_K)
    (source_rational_gen hz n A B hsym P_K R_W hker hcompl L rSh bSh hX hY q₀ hq)

/-! ## Section construction and target-place obstruction -/

/-- Entry helper for constructing vectors with prescribed anchor, length-1, and `(true,false)` entries. -/
def entryOf (a uVal hVal dVal : ℂ) (w : Q23.Ix) : ℂ :=
  match w.val with
  | [] => a
  | [false] => uVal
  | [true] => hVal
  | [true, false] => dVal
  | _ => 0

/-- Construct a vector in `Idx m → ℂ` with prescribed anchor, `u`, `h`, and `(true,false)` rows. -/
def mkVec : ∀ {m : ℕ}, ℂ → (Fin m → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) → Idx m → ℂ
  | 0, a, _, _, _ => fun _ => a
  | _ + 1, a, uVec, hVec, dVec =>
    Sum.elim
      (mkVec a (uVec ∘ Fin.castSucc) (hVec ∘ Fin.castSucc) (dVec ∘ Fin.castSucc))
      (entryOf a (uVec (Fin.last _)) (hVec (Fin.last _)) (dVec (Fin.last _)))

lemma mkVec_anchor {m : ℕ} (a : ℂ) (uVec hVec dVec : Fin m → ℂ) :
    mkVec a uVec hVec dVec anchor = a := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih (uVec ∘ Fin.castSucc) (hVec ∘ Fin.castSucc) (dVec ∘ Fin.castSucc)

lemma mkVec_pos {m : ℕ} (a : ℂ) (uVec hVec dVec : Fin m → ℂ) (i : Fin m) (w : Q23.Ix) :
    mkVec a uVec hVec dVec (pos i w) = entryOf a (uVec i) (hVec i) (dVec i) w := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ i
    · rw [pos_last]; rfl
    · intro j
      rw [pos_castSucc]
      exact ih (uVec ∘ Fin.castSucc) (hVec ∘ Fin.castSucc) (dVec ∘ Fin.castSucc) j

lemma mkVec_topRow {m : ℕ} (a : ℂ) (uVec hVec dVec : Fin m → ℂ) (i : Fin m) :
    topRow (mkVec a uVec hVec dVec) i = a := by
  rw [topRow, row, mkVec_pos]; rfl

lemma mkVec_uh {m : ℕ} (a : ℂ) (uVec hVec dVec : Fin m → ℂ) :
    uh (mkVec a uVec hVec dVec) = Sum.elim uVec hVec := by
  funext k
  cases k with
  | inl i => change mkVec a uVec hVec dVec (pos i (Q23.oneW false)) = uVec i; rw [mkVec_pos]; rfl
  | inr i => change mkVec a uVec hVec dVec (pos i (Q23.oneW true)) = hVec i; rw [mkVec_pos]; rfl

lemma mkVec_lastRow_single {m : ℕ} (n : Fin m → ℚ) (a : ℂ) (uVec hVec : Fin m → ℂ)
    (i₀ : Fin m) (hn₀ : n i₀ ≠ 0) (c : ℂ) :
    lastRow n (mkVec a uVec hVec (Pi.single i₀ (2 * c / (n i₀ : ℂ)))) = c := by
  simp only [lastRow, row, mkVec_pos]
  rw [Finset.sum_eq_single i₀]
  · simp only [entryOf, Pi.single_eq_same, sub_zero]
    have hne : (n i₀ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hn₀
    field_simp
  · intro i _ hi
    simp [entryOf, Pi.single_eq_of_ne hi]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma exists_section_gen {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (hn : ∃ i₀ : Fin m, n i₀ ≠ 0)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (hidem : P_K * P_K = P_K) :
    ∃ v ∈ Q23.pre (blocks m z hz) (D_gen n P_K),
      v anchor = 1 ∧ (∀ i, topRow v i = 1) ∧ P_K.map (algebraMap ℚ ℂ) *ᵥ uh v = uh v := by
  obtain ⟨i₀, hn₀⟩ := hn
  set P_C := P_K.map (algebraMap ℚ ℂ)
  have hidemC : P_C * P_C = P_C := by
    rw [← Matrix.map_mul, hidem]
  set b : Fin m ⊕ Fin m → ℂ := -(τ⁻¹ • (P_C *ᵥ xy z))
  set c : ℂ := -(F n z + τ / 2 * symp n (xy z) b) / τ ^ 2
  set v : Idx m → ℂ :=
    mkVec 1 (b ∘ Sum.inl) (b ∘ Sum.inr) (Pi.single i₀ (2 * c / (n i₀ : ℂ)))
  have hv_anc : v anchor = 1 := mkVec_anchor _ _ _ _
  have hv_top : ∀ i, topRow v i = 1 := mkVec_topRow _ _ _ _
  have hv_uh : uh v = b := by
    rw [mkVec_uh]
    funext k; cases k <;> rfl
  have hv_last : lastRow n v = c := mkVec_lastRow_single n _ _ _ i₀ hn₀ c
  have hPb : P_C *ᵥ b = b := by
    simp only [b, mulVec_neg, mulVec_smul, mulVec_mulVec, hidemC]
  refine ⟨v, (criterion_gen hz n P_K v).mpr ?_, hv_anc, hv_top, by rw [hv_uh, hPb]⟩
  rw [hv_anc, hv_uh, hv_last, one_smul, one_mul]
  refine ⟨hv_top, ?_, ?_⟩
  · rw [mulVec_add, mulVec_smul, hPb]
    simp only [b, smul_neg, smul_inv_smul₀ tatePeriod_ne_zero]
    exact add_neg_cancel _
  · simp only [c]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 tatePeriod_ne_zero), add_neg_cancel]

lemma real_section_gen {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (hn : ∃ i₀ : Fin m, n i₀ ≠ 0)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (hidem : P_K * P_K = P_K)
    (hr : DefinedOver ℚ (SetLike.coe (Q23.pre (blocks m z hz) (D_gen n P_K)))) :
    ∃ (b : Fin m ⊕ Fin m → ℂ) (c : ℂ),
      (∀ k, (b k).im = 0) ∧ c.im = 0 ∧
      P_K.map (algebraMap ℚ ℂ) *ᵥ (xy z + τ • b) = 0 ∧
      F n z + τ / 2 * symp n (xy z) b + τ ^ 2 * c = 0 := by
  obtain ⟨v, hv, hv_anc, _, hv_P⟩ := exists_section_gen hz n hn P_K hidem
  let κ : GalC := Complex.conjAe.toRingEquiv
  have hw := hr κ (Fixes.rat _) hv
  obtain ⟨_, hm, hl⟩ := (criterion_gen hz n P_K v).mp hv
  obtain ⟨_, hm', hl'⟩ := (criterion_gen hz n P_K (twist κ v)).mp hw
  have hw_anc : (twist κ v) anchor = 1 := by
    change κ (v anchor) = 1
    rw [hv_anc, map_one]
  rw [hv_anc, one_smul] at hm
  rw [hv_anc, one_mul] at hl
  rw [hw_anc, one_smul] at hm'
  rw [hw_anc, one_mul] at hl'
  have hw_P : P_K.map (algebraMap ℚ ℂ) *ᵥ uh (twist κ v) = uh (twist κ v) := by
    rw [uh_twist, mulVec_rat_twist, hv_P]
  have hPb : P_K.map (algebraMap ℚ ℂ) *ᵥ uh v = uh v := hv_P
  have h1 : P_K.map (algebraMap ℚ ℂ) *ᵥ xy z + τ • uh v = 0 := by
    rw [mulVec_add, mulVec_smul, hPb] at hm; exact hm
  have h2 : P_K.map (algebraMap ℚ ℂ) *ᵥ xy z + τ • uh (twist κ v) = 0 := by
    rw [mulVec_add, mulVec_smul, hw_P] at hm'; exact hm'
  have he : uh (twist κ v) = uh v :=
    smul_right_injective _ tatePeriod_ne_zero (add_left_cancel (h2.trans h1.symm))
  rw [he, lastRow_twist] at hl'
  refine ⟨uh v, lastRow n v, fun k => Complex.conj_eq_iff_im.mp ?_,
    Complex.conj_eq_iff_im.mp ?_, hm, hl⟩
  · have hk := congrFun he k
    rw [uh_twist] at hk
    exact hk
  · exact mul_left_cancel₀ (pow_ne_zero 2 tatePeriod_ne_zero)
      (add_left_cancel (hl'.trans hl.symm))

lemma F_im_gen {m : ℕ} (n : Fin m → ℚ) (z : Fin m → ℂ) :
    (F n z).im = (∑ i : Fin m, (n i : ℝ) * Q23.bw (z i)) +
      (1 / 2 : ℝ) * sympR n (fun k => (xy z k).re) (fun k => (xy z k).im) := by
  simp only [F, sympR, xy, X, Y, Sum.elim_inl, Sum.elim_inr,
    Complex.im_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Q23.rogers, Q23.bw, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    zero_mul, add_zero, Complex.add_im, Complex.div_ofNat_im,
    Complex.log_re, Complex.log_im]
  ring

lemma zero_volume_gen {m r : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (hn : ∃ i₀ : Fin m, n i₀ ≠ 0)
    (A B : Matrix (Fin m) (Fin r) ℚ)
    (hsym : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ)
    (hidem : P_K * P_K = P_K)
    (hcompl : 1 - P_K = Matrix.fromRows A B * R_W)
    (hr : DefinedOver ℚ (SetLike.coe (Q23.pre (blocks m z hz) (D_gen n P_K)))) :
    ∑ i : Fin m, (n i : ℝ) * Q23.bw (z i) = 0 := by
  obtain ⟨b, c, hb, hc, hm, hl⟩ := real_section_gen hz n hn P_K hidem hr
  set w : Fin r → ℂ := R_W.map (algebraMap ℚ ℂ) *ᵥ (xy z + τ • b)
  have hcomplC := map_one_sub_compl A B P_K R_W hcompl
  have hcol : xy z + τ • b = (Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ w := by
    calc
      xy z + τ • b
          = (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) *ᵥ (xy z + τ • b) -
              P_K.map (algebraMap ℚ ℂ) *ᵥ (xy z + τ • b) := by
            rw [one_mulVec, hm, sub_zero]
      _ = ((1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) - P_K.map (algebraMap ℚ ℂ)) *ᵥ
            (xy z + τ • b) := by
            rw [sub_mulVec]
      _ = (Matrix.fromRows A B).map (algebraMap ℚ ℂ) *ᵥ w := by
            rw [hcomplC, mulVec_mulVec]
  have hτ_re : tatePeriod.re = 0 := by simp [tatePeriod]
  have hτ_im : tatePeriod.im = 2 * Real.pi := by simp [tatePeriod]
  have hre_col :
      (fun k => (xy z k).re) =
        (Matrix.fromRows A B).map (algebraMap ℚ ℝ) *ᵥ (fun j => (w j).re) := by
    funext k
    have hk := congrArg Complex.re (congrFun hcol k)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
      hτ_re, hb k, mul_zero, zero_mul, sub_zero, add_zero, mulVec, dotProduct, Complex.re_sum,
      Matrix.map_apply] at hk
    rw [hk]
    simp only [mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [eq_ratCast]
  have him_col :
      (fun k => (xy z k).im + 2 * Real.pi * (b k).re) =
        (Matrix.fromRows A B).map (algebraMap ℚ ℝ) *ᵥ (fun j => (w j).im) := by
    funext k
    have hk := congrArg Complex.im (congrFun hcol k)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
      hτ_re, hτ_im, hb k, mul_zero, zero_add, mulVec, dotProduct, Complex.im_sum,
      Matrix.map_apply] at hk
    rw [hk]
    simp only [mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [eq_ratCast]
  have hiso :
      sympR n (fun k => (xy z k).re) (fun k => (xy z k).im + 2 * Real.pi * (b k).re) = 0 := by
    rw [hre_col, him_col]
    exact sympR_isotropic n A B hsym (fun j => (w j).re) (fun j => (w j).im)
  have hcross_im :
      (τ / 2 * symp n (xy z) b).im =
        (1 / 2 : ℝ) * sympR n (fun k => (xy z k).re) (fun k => 2 * Real.pi * (b k).re) := by
    have hτ2 : τ / 2 = (Real.pi : ℂ) * Complex.I := by
      simp only [tatePeriod]; ring
    rw [hτ2]
    simp only [symp, sympR, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ratCast_re, Complex.ratCast_im, hb]
    ring
  have hτ2c_im : (τ ^ 2 * c).im = 0 := by
    have hτ2 : τ ^ 2 = (-(4 * Real.pi ^ 2) : ℝ) := by
      simp only [tatePeriod, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_pow]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hτ2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hc]
    ring
  have he := congrArg Complex.im hl
  rw [Complex.zero_im, Complex.add_im, Complex.add_im, F_im_gen, hcross_im, hτ2c_im, add_zero] at he
  have hsplit :
      sympR n (fun k => (xy z k).re) (fun k => (xy z k).im) +
      sympR n (fun k => (xy z k).re) (fun k => 2 * Real.pi * (b k).re) =
      sympR n (fun k => (xy z k).re) (fun k => (xy z k).im + 2 * Real.pi * (b k).re) := by
    simp only [sympR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

theorem not_rational_general
    {m r : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i)) (ha : ∀ i, z i ∈ qbar)
    (σ : GalC) (ht : ∀ i, Q23.Good (σ (z i)))
    (n : Fin m → ℚ) (A B : Matrix (Fin m) (Fin r) ℚ)
    (hsym : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ)
    (hidem : P_K * P_K = P_K)
    (hker : P_K * Matrix.fromRows A B = 0)
    (hcompl : 1 - P_K = Matrix.fromRows A B * R_W)
    (L : Fin r → ℂ) (rSh bSh : Fin m → ℚ)
    (hX : ∀ i, Complex.log (z i) = (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (rSh i : ℂ))
    (hY : ∀ i, Complex.log (1 - z i) = (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (bSh i : ℂ))
    (hne : ∑ i : Fin m, (n i : ℝ) * Q23.bw (σ (z i)) ≠ 0) :
    ∀ q₀ : ℚ, qVal z n rSh bSh ≠ (q₀ : ℂ) := by
  intro q₀ hq
  have hn : ∃ i₀ : Fin m, n i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hall i, Rat.cast_zero, zero_mul]
  have hr :=
    target_rational_gen hz ha σ ht n A B hsym P_K R_W hker hcompl L rSh bSh hX hY q₀ hq
  exact hne (zero_volume_gen ht n hn A B hsym P_K R_W hidem hcompl hr)

/-! ## 3. `HGeometric` of the `2 × 2` Subquotient `TMatrix.step 1 (τ² * qVal)` -/

/-- Betti-side linear projection `(Idx m → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)`. -/
def fBetLin {m : ℕ} (n rSh bSh : Fin m → ℚ) : (Idx m → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![lastRow n v + (1 / 2 : ℂ) * symp n (shVec rSh bSh) (uh v), v anchor]
  map_add' v w := by
    funext j; fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, lastRow_add, uh_add,
        symp_add_right]
      ring
    · rfl
  map_smul' c v := by
    funext j; fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        lastRow_smul, uh_smul, symp_smul_right]
      ring
    · rfl

/-- De Rham-side linear projection `(Idx m → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)`. -/
def fdRLin {m : ℕ} (n : Fin m → ℚ) : (Idx m → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun w := ![lastRow n w, w anchor]
  map_add' v w := by
    funext j; fin_cases j
    · simp [lastRow_add]
    · rfl
  map_smul' c v := by
    funext j; fin_cases j
    · simp [lastRow_smul]
    · rfl

lemma fBetLin_twist {m : ℕ} (n rSh bSh : Fin m → ℚ) (σ : GalC) (v : Idx m → ℂ) :
    fBetLin n rSh bSh (twist σ v) = twist σ (fBetLin n rSh bSh v) := by
  funext j; fin_cases j
  · change lastRow n (twist σ v) + (1 / 2 : ℂ) * symp n (shVec rSh bSh) (uh (twist σ v)) =
      σ (lastRow n v + (1 / 2 : ℂ) * symp n (shVec rSh bSh) (uh v))
    rw [lastRow_twist, uh_twist, symp_twist_right, map_add, map_mul, map_div₀, map_one, map_ofNat]
  · rfl

lemma fdRLin_twist {m : ℕ} (n : Fin m → ℚ) (σ : GalC) (v : Idx m → ℂ) :
    fdRLin n (twist σ v) = twist σ (fdRLin n v) := by
  funext j; fin_cases j
  · exact lastRow_twist n σ v
  · rfl

lemma isRationalPoint_toMatrix'_of_twist {α β : Type} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (f : (β → ℂ) →ₗ[ℂ] (α → ℂ))
    (htw : ∀ (σ : GalC) (v : β → ℂ), f (twist σ v) = twist σ (f v)) :
    IsRationalPoint ℚ (LinearMap.toMatrix' f) := by
  intro σ _
  ext r c
  change σ (f (Pi.single (M := fun _ => ℂ) c (1 : ℂ)) r) =
    f (Pi.single (M := fun _ => ℂ) c (1 : ℂ)) r
  have hsing :
      twist σ (Pi.single (M := fun _ => ℂ) c (1 : ℂ)) =
        Pi.single (M := fun _ => ℂ) c (1 : ℂ) := by
    funext k
    by_cases hk : k = c
    · subst hk; simp [twist]
    · simp [twist, Pi.single_eq_of_ne hk]
  have h1 := congrFun (htw σ (Pi.single (M := fun _ => ℂ) c (1 : ℂ))) r
  rw [hsing] at h1
  exact h1.symm

lemma isRationalPoint_mul_het {K : Type} [Field K] [Algebra K ℂ]
    {α β γ : Type} [Fintype β]
    {A : Matrix α β ℂ} {B : Matrix β γ ℂ}
    (hA : IsRationalPoint K A) (hB : IsRationalPoint K B) :
    IsRationalPoint K (A * B) := by
  intro σ hσ
  ext r c
  change σ (∑ j, A r j * B j c) = ∑ j, A r j * B j c
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  have hAj : σ (A r j) = A r j := congrFun (congrFun (hA σ hσ) r) j
  have hBj : σ (B j c) = B j c := congrFun (congrFun (hB σ hσ) j) c
  rw [hAj, hBj]

lemma fdRLin_grade {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i))
    (n : Fin m → ℚ) (q : ℂ) (c : ℂˣ) (w : Idx m → ℂ) :
    fdRLin n ((gradeUnit (blocks m z hz).deg c).val *ᵥ w) =
      (gradeUnit (TMatrix.step 1 q).deg c).val *ᵥ fdRLin n w := by
  funext j; fin_cases j
  · change lastRow n ((gradeUnit (blocks m z hz).deg c).val *ᵥ w) =
      ((gradeUnit (TMatrix.step 1 q).deg c).val *ᵥ fdRLin n w) 0
    have hlast :
        lastRow n ((gradeUnit (blocks m z hz).deg c).val *ᵥ w) = (c : ℂ) ^ 2 * lastRow n w := by
      simp only [lastRow, grade_row, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Q23.twoW]
      ring
    rw [hlast]
    simp [gradeUnit_val, mulVec_diagonal, TMatrix.step_deg, fdRLin]
  · change ((gradeUnit (blocks m z hz).deg c).val *ᵥ w) anchor =
      ((gradeUnit (TMatrix.step 1 q).deg c).val *ᵥ fdRLin n w) 1
    rw [grade_anchor]
    simp [gradeUnit_val, mulVec_diagonal, TMatrix.step_deg, fdRLin]

theorem step1_hGeometric_of_blocks
    {m r : ℕ} {z : Fin m → ℂ} (hz : ∀ i, Q23.Good (z i)) (ha : ∀ i, z i ∈ qbar)
    (n : Fin m → ℚ) (A B : Matrix (Fin m) (Fin r) ℚ)
    (hsym : Aᵀ * Matrix.diagonal n * B = Bᵀ * Matrix.diagonal n * A)
    (P_K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (R_W : Matrix (Fin r) (Fin m ⊕ Fin m) ℚ)
    (hker : P_K * Matrix.fromRows A B = 0)
    (hcompl : 1 - P_K = Matrix.fromRows A B * R_W)
    (L : Fin r → ℂ) (rSh bSh : Fin m → ℚ)
    (hX : ∀ i, Complex.log (z i) = (A.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (rSh i : ℂ))
    (hY : ∀ i, Complex.log (1 - z i) = (B.map (algebraMap ℚ ℂ) *ᵥ L) i + τ * (bSh i : ℂ))
    (hn : ∃ i₀ : Fin m, n i₀ ≠ 0) :
    MumfordTate.HGeometric (TMatrix.step 1 (τ ^ 2 * qVal z n rSh bSh)).toSys := by
  let Bmat := blocks m z hz
  let Bsys := Bmat.toSys
  let Smat := TMatrix.step 1 (τ ^ 2 * qVal z n rSh bSh)
  let Ssys := Smat.toSys
  have hgeom : HGeometric Bsys :=
    (blocks_conjugate hz (1 : GalC) ha (by simpa using hz)).fst
  have hsub : Bsys.IsSub (U_bet hz P_K) :=
    Q23.isSub_pre Bmat (U_dR P_K) (U_dR_rat P_K) (U_dR_grade hz P_K)
      (U_bet_rat hz A B P_K hker L rSh bSh hX hY)
  obtain ⟨uIdx, Z, iMat, hi_hom, hi_inj, hi_range⟩ := hsub.exists_mono
  set MB : Matrix (Fin 2) (Idx m) ℂ := LinearMap.toMatrix' (fBetLin n rSh bSh)
  set MdR : Matrix (Fin 2) (Idx m) ℂ := LinearMap.toMatrix' (fdRLin n)
  set pMat : Matrix (Fin 2) uIdx ℂ := MB * iMat
  have hMB_mulVec : ∀ v, MB *ᵥ v = fBetLin n rSh bSh v :=
    LinearMap.toMatrix'_mulVec (fBetLin n rSh bSh)
  have hMdR_mulVec : ∀ w, MdR *ᵥ w = fdRLin n w :=
    LinearMap.toMatrix'_mulVec (fdRLin n)
  have hMB_rat : IsRationalPoint ℚ MB :=
    isRationalPoint_toMatrix'_of_twist (fBetLin n rSh bSh) (fBetLin_twist n rSh bSh)
  have hMdR_rat : IsRationalPoint ℚ MdR :=
    isRationalPoint_toMatrix'_of_twist (fdRLin n) (fdRLin_twist n)
  have hintertwine_U : ∀ v ∈ U_bet hz P_K, Smat.P.val *ᵥ (MB *ᵥ v) = MdR *ᵥ (Bmat.P.val *ᵥ v) := by
    intro v hv
    rw [hMB_mulVec, hMdR_mulVec]
    funext j; fin_cases j
    · change (Smat.P.val *ᵥ fBetLin n rSh bSh v) 0 = lastRow n (Bmat.P.val *ᵥ v)
      rw [last_image_on_U_bet hz n A B hsym P_K R_W hker hcompl L rSh bSh hX hY hv]
      simp [Smat, TMatrix.step_P, fBetLin, mulVec, dotProduct]
    · change (Smat.P.val *ᵥ fBetLin n rSh bSh v) 1 = (Bmat.P.val *ᵥ v) anchor
      rw [blocks_apply_anchor]
      simp [Smat, TMatrix.step_P, fBetLin, mulVec, dotProduct]
  have hSP_p : Smat.P.val * pMat = MdR * Bmat.P.val * iMat := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    have hv : iMat *ᵥ Pi.single j 1 ∈ U_bet hz P_K := by
      rw [← hi_range]; exact ⟨Pi.single j 1, rfl⟩
    simpa [pMat, mulVec_mulVec] using hintertwine_U _ hv
  have hdR_eq : Z.dR Ssys pMat = MdR * Z.dR Bsys iMat := by
    simp only [RSys.dR, Ssys, Bsys, TMatrix.toSys_P]
    rw [hSP_p]
    simp only [Matrix.mul_assoc]
  have hp_hom : Z.IsHom Ssys pMat := by
    refine ⟨isRationalPoint_mul_het hMB_rat hi_hom.rat, ?_, ?_⟩
    · rw [hdR_eq]
      exact isRationalPoint_mul_het (hMdR_rat.of_rat qbar) hi_hom.rat_dR
    · intro t
      have hleft : Smat.P.val * (pMat * (Z.T t).val) = Smat.P.val * ((Ssys.T t).val * pMat) := by
        apply Matrix.ext_of_mulVec_single
        intro j
        set x : uIdx → ℂ := Pi.single j 1
        set v : Idx m → ℂ := iMat *ᵥ x
        have hv : v ∈ U_bet hz P_K := by
          rw [← hi_range]; exact ⟨x, rfl⟩
        have hv' : (Bsys.T t).val *ᵥ v ∈ U_bet hz P_K := hsub.stable t hv
        have h1 :
            (Smat.P.val * (pMat * (Z.T t).val)) *ᵥ x =
              MdR *ᵥ ((gradeUnit Bmat.deg ((t.1 * t.2)⁻¹)).val *ᵥ (Bmat.P.val *ᵥ v)) := by
          have hcomm : iMat *ᵥ ((Z.T t).val *ᵥ x) = (Bsys.T t).val *ᵥ v := by
            rw [mulVec_mulVec, hi_hom.comm t, ← mulVec_mulVec]
          calc
            (Smat.P.val * (pMat * (Z.T t).val)) *ᵥ x
                = Smat.P.val *ᵥ (MB *ᵥ (iMat *ᵥ ((Z.T t).val *ᵥ x))) := by
                  simp [pMat, ← mulVec_mulVec]
            _ = Smat.P.val *ᵥ (MB *ᵥ ((Bsys.T t).val *ᵥ v)) := by rw [hcomm]
            _ = MdR *ᵥ (Bmat.P.val *ᵥ ((Bsys.T t).val *ᵥ v)) := hintertwine_U _ hv'
            _ = MdR *ᵥ ((gradeUnit Bmat.deg ((t.1 * t.2)⁻¹)).val *ᵥ (Bmat.P.val *ᵥ v)) := by
                  congr 1
                  rw [mulVec_mulVec]
                  change (Bmat.P.val * (Bmat.toSys.T t).val) *ᵥ v = _
                  rw [TMatrix.toSys_T, Units.val_mul, Units.val_mul,
                    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
                    ← mulVec_mulVec]
        have h2 :
            (Smat.P.val * ((Ssys.T t).val * pMat)) *ᵥ x =
              (gradeUnit Smat.deg ((t.1 * t.2)⁻¹)).val *ᵥ (MdR *ᵥ (Bmat.P.val *ᵥ v)) := by
          have hST :
              Smat.P.val * (Ssys.T t).val =
                (gradeUnit Smat.deg ((t.1 * t.2)⁻¹)).val * Smat.P.val := by
            change Smat.P.val * (Smat.toSys.T t).val = _
            rw [TMatrix.toSys_T, Units.val_mul, Units.val_mul,
              ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
          calc
            (Smat.P.val * ((Ssys.T t).val * pMat)) *ᵥ x
                = (gradeUnit Smat.deg ((t.1 * t.2)⁻¹)).val *ᵥ (Smat.P.val *ᵥ (MB *ᵥ v)) := by
                  rw [← Matrix.mul_assoc, hST]
                  simp [pMat, v, ← mulVec_mulVec]
            _ = (gradeUnit Smat.deg ((t.1 * t.2)⁻¹)).val *ᵥ (MdR *ᵥ (Bmat.P.val *ᵥ v)) := by
                  rw [hintertwine_U v hv]
        rw [h1, h2, hMdR_mulVec, hMdR_mulVec]
        exact fdRLin_grade hz n _ ((t.1 * t.2)⁻¹) (Bmat.P.val *ᵥ v)
      have hmul := congrArg ((Smat.P⁻¹).val * ·) hleft
      simpa [← Matrix.mul_assoc] using hmul
  have hp_surj : Function.Surjective pMat.mulVec := by
    intro y
    obtain ⟨i₀, hn₀⟩ := hn
    set a := y 1
    set c := y 0
    set v : Idx m → ℂ :=
      mkVec a (fun i => -a * (rSh i : ℂ)) (fun i => -a * (bSh i : ℂ))
        (Pi.single i₀ (2 * c / (n i₀ : ℂ)))
    have hv_anc : v anchor = a := mkVec_anchor _ _ _ _
    have hv_top : ∀ i, topRow v i = a := mkVec_topRow _ _ _ _
    have hv_uh : uh v = (-a) • shVec rSh bSh := by
      rw [mkVec_uh]
      funext k; cases k <;> simp [shVec]
    have hv_last : lastRow n v = c := mkVec_lastRow_single n _ _ _ i₀ hn₀ c
    have hvU : v ∈ U_bet hz P_K := by
      rw [mem_U_bet_iff hz A B P_K hker L rSh bSh hX hY]
      refine ⟨fun i => by rw [hv_top i, hv_anc], ?_⟩
      rw [hv_uh, hv_anc, neg_smul, neg_add_cancel, mulVec_zero]
    rw [← hi_range] at hvU
    obtain ⟨x, hx⟩ := hvU
    refine ⟨x, ?_⟩
    change (MB * iMat) *ᵥ x = y
    change iMat *ᵥ x = v at hx
    rw [← mulVec_mulVec, hx, hMB_mulVec]
    funext j; fin_cases j
    · change lastRow n v + (1 / 2 : ℂ) * symp n (shVec rSh bSh) (uh v) = c
      rw [hv_last, hv_uh, symp_smul_right, symp_self, mul_zero, mul_zero, add_zero]
    · exact hv_anc
  exact (MumfordTate.archRule qbar).closed.subquotient hgeom
    ⟨uIdx, Z, iMat, pMat, hi_hom, hi_inj, hp_hom, hp_surj⟩

end Ramakrishnan
