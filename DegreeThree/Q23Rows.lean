module

public import DegreeThree.Q23Paths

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
abbrev nilW : Ix := ⟨[], by simp⟩
abbrev oneW (a : Bool) : Ix := ⟨[a], by simp⟩
abbrev twoW (a b : Bool) : Ix := ⟨[a, b], by simp⟩

lemma word_pick (i : Ix) (v : Ix → ℂ) :
    (∑ j : Ix, tatePeriod ^ j.val.length * (W j.val : Form).get i.val * v j) =
      tatePeriod ^ i.val.length * v i := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    have e : j.val ≠ i.val := mt BWord.ext hj
    simp [e]

lemma two_letters (f g : Form) (a b : Bool) :
    (f * g).get [a, b] =
      f [] * g [a,b] + (f [a] * g [b] + f [a,b] * g []) := by
  rw [Series.mul_apply _ _ (by trivial), sum_splits_cons, sum_splits_cons]
  simp

lemma row_zero (V : Form) (hv : aug V = 1) (v : Ix → ℂ) :
    ((adapted V hv).P.val *ᵥ v) nilW = v nilW := by
  change (∑ j : Ix, tatePeriod ^ j.val.length * (V * W j.val : Form).get [] * v j) = _
  have e : V [] = 1 := hv
  simp only [Series.mul_apply_nil, e, one_mul]
  simpa [nilW] using word_pick nilW v

lemma row_one (V : Form) (hv : aug V = 1) (v : Ix → ℂ) (i : Bool) :
    ((adapted V hv).P.val *ᵥ v) (oneW i) = v nilW * V [i] + tatePeriod * v (oneW i) := by
  change (∑ j : Ix, tatePeriod ^ j.val.length * (V * W j.val : Form).get [i] * v j) = _
  calc
    _ = (∑ j : Ix, tatePeriod ^ j.val.length * (W j.val : Form).get [i] * v j) +
        V [i] * (∑ j : Ix, tatePeriod ^ j.val.length * (W j.val : Form).get [] * v j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Series.mul_singleton, hv, aug_apply]
      ring
    _ = _ := by
      have h := word_pick (oneW i) v
      have g := word_pick nilW v
      simp only [nilW, oneW, List.length_cons, List.length_nil, pow_zero, one_mul] at h g ⊢
      rw [h, g]; ring

lemma row_two (V : Form) (hv : aug V = 1) (v : Ix → ℂ) (i j : Bool) :
    ((adapted V hv).P.val *ᵥ v) (twoW i j) =
      v nilW * V [i,j] + tatePeriod * V [i] * v (oneW j) +
      tatePeriod ^ 2 * v (twoW i j) := by
  change (∑ k : Ix, tatePeriod ^ k.val.length * (V * W k.val : Form).get [i,j] * v k) = _
  calc
    _ = (∑ k : Ix, tatePeriod ^ k.val.length * (W k.val : Form).get [i,j] * v k) +
        V [i] * (∑ k : Ix, tatePeriod ^ k.val.length * (W k.val : Form).get [j] * v k) +
        V [i,j] * (∑ k : Ix, tatePeriod ^ k.val.length * (W k.val : Form).get [] * v k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [two_letters, show V [] = 1 from hv]
      ring
    _ = _ := by
      have h := word_pick (twoW i j) v
      have g := word_pick (oneW j) v
      have d := word_pick nilW v
      simp only [nilW, oneW, twoW, List.length_cons, List.length_nil, pow_zero, one_mul] at h g d ⊢
      rw [h, g, d]; ring

lemma path_zero {z : ℂ} (hz : Good z) : path z [false] = Complex.log z := by
  rw [path, Tangent.frame_letter pole 0 (slit hz)]
  simp [pole]

lemma path_one {z : ℂ} (hz : Good z) : path z [true] = Complex.log (1-z) := by
  rw [path, Tangent.frame_letter pole 0 (slit hz)]
  simp [pole, div_neg, sub_eq_add_neg, add_comm]

lemma shuffle_pair {z : ℂ} (hz : Good z) :
    path z [false,true] + path z [true,false] = Complex.log z * Complex.log (1-z) := by
  simpa only [shuffleSum_cons_cons, shuffleSum_nil_left, shuffleSum_nil_right,
    path_zero hz, path_one hz] using (traverse hz).shuffle.shuffle [false] [true]

end Q23
