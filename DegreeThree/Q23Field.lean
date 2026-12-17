module

public import DegreeThree.Q23Real
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

open Polynomial
open OAI.NumberTheory.Transcendence

open Q23 (sextic)
noncomputable section

namespace Q23Field

def poly (K : Type) [CommRing K] : K[X] := sextic X

lemma mon (K : Type) [CommRing K] [Nontrivial K] : (poly K).Monic := by
  unfold poly sextic
  monicity!

lemma deg (K : Type) [CommRing K] [Nontrivial K] : (poly K).natDegree = 6 := by
  unfold poly sextic
  compute_degree!

lemma poly_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) :
    (poly K).map φ = poly L := by simp [poly, sextic, Polynomial.map_ofNat]

lemma ev (z : ℂ) : aeval z (poly ℚ) = sextic z := by
  simp [poly, sextic, map_ofNat]

/-- Frobenius tests in degrees two and three exclude every possible small divisor. -/
lemma mod_two : Irreducible (poly (ZMod 2)) := by
  have hn : poly (ZMod 2) ≠ 1 := by
    intro he
    have d := deg (ZMod 2)
    rw [he, natDegree_one] at d
    contradiction
  apply ((mon _).irreducible_iff_lt_natDegree_lt hn).mpr
  intro q hq hd hdiv
  rw [Finset.mem_Ioc, deg] at hd
  obtain ⟨p,hp,hpq⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu => hd.1.ne' (natDegree_eq_zero_of_isUnit hu)) hq.ne_zero
  have hs := natDegree_le_of_dvd hpq hq.ne_zero
  have hl := hp.natDegree_pos
  have hf := dvd_trans hpq hdiv
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    have he := congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (ZMod.natCast_self 2)
    rw [map_natCast, map_zero] at he
    exact he
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  rcases (show p.natDegree ∣ 2 ∨ p.natDegree ∣ 3 by
    have hb : p.natDegree ≤ 3 := by omega
    interval_cases p.natDegree <;> decide) with h | h
  · have h4 := hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h
    rw [Nat.card_zmod] at h4
    have id4 : poly (ZMod 2) - (X^2+X)*(X^4-X) = 1 := by
      unfold poly sextic
      linear_combination (-X^5-2*X^4+2*X^3+2*X^2-X) * h2
    rw [← id4]
    exact dvd_sub hf (dvd_mul_of_dvd_right h4 _)
  · have h8 := hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h
    rw [Nat.card_zmod] at h8
    have id8 : (X^2+X+1)*poly (ZMod 2) - (X^8-X) = 1 := by
      unfold poly sextic
      linear_combination (-2*X^6-X^5+X^4+2*X^3+X^2) * h2
    rw [← id8]
    exact dvd_sub (dvd_mul_of_dvd_right hf _) h8

theorem irreducible : Irreducible (poly ℚ) := by
  rw [← poly_map (algebraMap ℤ ℚ), ← (mon ℤ).irreducible_iff_irreducible_map_fraction_map]
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (mon ℤ)
  rw [poly_map]
  exact mod_two

lemma integral {x : ℂ} (hx : sextic x = 0) : IsIntegral ℚ x :=
  ⟨poly ℚ, mon ℚ, (ev x).trans hx⟩

theorem conjugate {x y : ℂ} (hx : sextic x = 0) (hy : sextic y = 0) :
    ∃ σ : Groups.GalC, σ x = y := by
  have hp := minpoly.eq_of_irreducible_of_monic irreducible ((ev x).trans hx) (mon ℚ)
  have hy' : y ∈ (minpoly ℚ x).aroots ℂ := by
    rw [← hp, mem_aroots]
    exact ⟨(mon ℚ).ne_zero, (ev y).trans hy⟩
  let f := (IntermediateField.algHomAdjoinIntegralEquiv ℚ (integral hx)).symm ⟨y,hy'⟩
  obtain ⟨σ, hσ⟩ := Fields.exists_extend_adjoin (Set.finite_singleton x) f
  exact ⟨σ.toRingEquiv, (hσ (IntermediateField.AdjoinSimple.gen ℚ x)).trans
    (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ (integral hx) ⟨y,hy'⟩)⟩

end Q23Field
