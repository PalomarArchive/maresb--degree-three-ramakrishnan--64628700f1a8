module

public import DegreeThree.Q23Imports

/-!
The adapted matrix and column construction specialize the pattern in
openai/math, Curves/Integrals/LiStep.lean (Apache-2.0, see OAI/LICENSE).
Here the pole parameter is 1 and the endpoint can be any point of the radial slit.
-/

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


open Series
abbrev pole : Bool ↪ ℂ := liPole 1
abbrev start : Endpoint ℂ := (0, 1)
abbrev finish (z : ℂ) : Endpoint ℂ := (z, 1)
abbrev Ix := Word Bool 2
abbrev Form := Words ℂ Bool

/-- Only use the principal radial slit at the endpoint, with tangent 1 at zero. -/
def Good (z : ℂ) : Prop := z ≠ 0 ∧ 1-z ∈ Complex.slitPlane

lemma slit {z : ℂ} (hz : Good z) : z ∈ Tangent.slit pole 0 := by
  intro i hi
  cases i
  · exact (hi rfl).elim
  · simpa [pole, div_neg, sub_eq_add_neg, add_comm] using hz.2

def path (z : ℂ) : Form := Tangent.frame pole 0 z (Complex.log z)

lemma traverse {z : ℂ} (hz : Good z) : IsTraverse pole start (finish z) (path z) := by
  exact IsTraverse.anchor (Tangent.Anchor.ofLog pole start z (Complex.log z)
    (slit hz) (by simp [Complex.exp_log hz.1])) rfl

/-- Both inertial generators equal the corresponding monomial modulo length three. -/
lemma letters_mem (b : Bool) :
    tatePeriod • trunc (Bound.le_top _) (X b) ∈ PathRat pole start start 2 := by
  have e := (trunc_eq_zero (n := 2) (Bound.le_top _)).mpr (LiFrame.gen_order b)
  rw [map_sub, sub_eq_zero] at e
  rw [← e]
  exact LiFrame.gen_mem (ξ := 1) .one 2 b

lemma word_mem (l : List Bool) :
    tatePeriod ^ l.length • trunc (Bound.le_top _) (W l) ∈ PathRat pole start start 2 := by
  induction l with
  | nil => simpa using PathRat.one_mem pole start 2
  | cons b l ih =>
    rw [W_cons, map_mul, List.length_cons, pow_succ', ← smul_smul, ← mul_smul_comm,
      ← smul_mul_assoc]
    exact PathRat.mul_mem (letters_mem b) ih

/-- Matrix with column j the coefficients of V times the j-th monomial
on the right, scaled by the Tate period to the length of j. -/
def adapted (V : Form) (hv : aug V = 1) : TMatrix Ix :=
  .ofMatrix (fun i => i.val.length)
    (Matrix.of fun i j => tatePeriod ^ j.val.length * (V * W j.val : Form).get i.val)
    (by
      have h : (V - 1).OrderGE 1 := by rw [orderGE_one, map_sub, hv, map_one, sub_self]
      intro i j hij
      dsimp only at hij
      have he := (h.mul (orderGE_W j.val)) i.val (by omega)
      rw [sub_mul, one_mul, Series.sub_apply, W_apply, sub_eq_zero] at he
      rw [Matrix.of_apply, he]
      simp only [← BWord.ext_iff, iff_true_intro (show Bound.top.Allows i.val.length from trivial),
        and_true, eq_comm (a:=j) (b:=i)]
      split
      · subst j; simp
      · simp)

lemma adapted_col (V : Form) (hv : aug V = 1) (j : Ix) :
    (adapted V hv).P.val.col j =
      (tatePeriod ^ j.val.length • trunc (Bound.le_top _) (V * W j.val) : TWords ℂ Bool 2).coeff := by
  funext i
  rw [coeff_eq, Series.smul_apply, trunc_apply _ _ i.isLe]
  rfl

abbrev P (z : ℂ) (hz : Good z) := adapted (path z) (traverse hz).aug
abbrev canonical (z : ℂ) := pathMatrix pole start (finish z) 2

lemma into_canonical (z : ℂ) (hz : Good z) : (P z hz).DHom (canonical z) 1 := by
  apply TMatrix.DHom.one
  · rfl
  apply le_of_eq
  apply TMatrix.bet_eq_of_col
  intro j
  rw [P, adapted_col, canonical, pathMatrix_mem_bet, map_mul, ← mul_smul_comm]
  exact PathRat.mul_mem ((traverse hz).mem _) (word_mem j.val)

theorem path_conjugate (σ : GalC) (z : ℂ) (ha : z ∈ qbar)
    (hz : Good z) (hz' : Good (σ z)) :
    HConjugate σ (P z hz).toSys (P (σ z) hz').toSys := by
  have hc := TMatrix.correspondence_matches HConjugateBase.closed σ
  have h := OrdinaryPairs.tangent (pathPairs σ)
    (TMatrix.correspondence_matches HConjugateBase.closed σ)
    (p := pole) (x := start) (y := finish z)
    (by intro i; cases i <;> simp [pole]) (by simp [Endpoint.Over])
    (by exact ⟨ha, by simp⟩) 2
  have hp : poleMap pole σ.toRingHom = pole := by ext i; cases i <;> simp [poleMap, pole]
  have hs : Endpoint.map σ.toRingHom start = start := by ext <;> simp [Endpoint.map]
  have ht : Endpoint.map σ.toRingHom (finish z) = finish (σ z) := by
    ext <;> simp [Endpoint.map]
  unfold PathPair at h
  rw [hp, hs, ht] at h
  exact hc.mono h (into_canonical z hz) (into_canonical _ hz') (by
    intro x y he; simpa using he)

end Q23
