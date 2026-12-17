module

public import DegreeThree.BorelInterface
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Pre-Bloch Group Symmetries over Characteristic-Zero Fields

For any field `K` of characteristic `0`, we define the rational pre-Bloch group
`PreBlochQ K = PreBloch K ⧸ fiveTermPre K` and prove:
1. `[z] + [z⁻¹] = 0` for all `z : Punc K`.
2. `[z] + [1 - z] = 0` for all `z : Punc K`.
3. The full `S₃` orbit relations on `[z]` and `S₄`-antisymmetry of cross-ratios.
-/

@[expose] public section

noncomputable section

namespace Ramakrishnan.BorelSurge

open Ramakrishnan

section PreBlochQDefs

variable {K : Type*} [Field K]

/-- Submodule of `PreBloch K` spanned by all five-term relations. -/
def fiveTermPre (K : Type*) [Field K] : Submodule ℚ (PreBloch K) :=
  Submodule.span ℚ
    {β : PreBloch K | ∃ (x y : Punc K) (hxy : x.1 ≠ y.1), β = fiveTermElem x y hxy}

/-- The rational pre-Bloch group `PreBloch K ⧸ fiveTermPre K`. -/
abbrev PreBlochQ (K : Type*) [Field K] : Type _ :=
  PreBloch K ⧸ fiveTermPre K

/-- Canonical generator `[z]` in `PreBlochQ K`. -/
def preBlochMk (z : Punc K) : PreBlochQ K :=
  Submodule.Quotient.mk (Finsupp.single z (1 : ℚ))

lemma fiveTermElem_mem_fiveTermPre (x y : Punc K) (hxy : x.1 ≠ y.1) :
    fiveTermElem x y hxy ∈ fiveTermPre K :=
  Submodule.subset_span ⟨x, y, hxy, rfl⟩

lemma preBlochMk_fiveTerm (x y : Punc K) (hxy : x.1 ≠ y.1) :
    preBlochMk x - preBlochMk y + preBlochMk (puncDiv hxy) -
      preBlochMk (puncInvSubDiv hxy) + preBlochMk (puncOneSubDiv hxy) = 0 := by
  have h : (Submodule.Quotient.mk (fiveTermElem x y hxy) : PreBlochQ K) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (fiveTermElem_mem_fiveTermPre x y hxy)
  simpa only [fiveTermElem, preBlochMk, Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub] using h

lemma preBlochMk_congr {x y : Punc K} (h : x.1 = y.1) :
    preBlochMk x = preBlochMk y := by
  have : x = y := Subtype.ext h
  rw [this]

/-- Canonical `ℚ`-linear inclusion `BlochGroup K ↪ PreBlochQ K`. -/
def blochGroupToPreBlochQ (K : Type*) [Field K] : BlochGroup K →ₗ[ℚ] PreBlochQ K :=
  Submodule.mapQ (fiveTermSub K) (fiveTermPre K) (BlochCycle K).subtype (fun _ hc => hc)

lemma blochGroupToPreBlochQ_injective (K : Type*) [Field K] :
    Function.Injective (blochGroupToPreBlochQ K) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro β hβ
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ β
  rw [LinearMap.mem_ker] at hβ
  change (Submodule.Quotient.mk c.1 : PreBlochQ K) = 0 at hβ
  rw [Submodule.Quotient.mk_eq_zero] at hβ ⊢
  exact hβ

/-- Push a `PreBlochQ` class along a field homomorphism `i : F →+* E`. -/
def sendPreQ {F E : Type} [Field F] [Field E] (i : F →+* E) :
    PreBlochQ F →ₗ[ℚ] PreBlochQ E :=
  Submodule.mapQ (fiveTermPre F) (fiveTermPre E) (sendPre i) <| by
    intro c hc
    have hle : fiveTermPre F ≤ (fiveTermPre E).comap (sendPre i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, hxy, rfl⟩
      exact Submodule.subset_span ⟨_, _, _, sendPre_fiveTerm i x y hxy⟩
    exact hle hc

@[simp] lemma sendPreQ_mk {F E : Type} [Field F] [Field E] (i : F →+* E) (z : Punc F) :
    sendPreQ i (preBlochMk z) = preBlochMk (sendPoint i z) := by
  change Submodule.Quotient.mk (sendPre i (Finsupp.single z 1)) = _
  rw [sendPre_single]
  rfl

/-- `z⁻¹` in `Punc K`. -/
def puncInv (z : Punc K) : Punc K :=
  ⟨z.1⁻¹, inv_ne_zero z.2.1, fun h => z.2.2 (inv_eq_one.mp h)⟩

/-- `1 - z` in `Punc K`. -/
def puncOneSub (z : Punc K) : Punc K :=
  ⟨1 - z.1, sub_ne_zero.mpr z.2.2.symm, fun h => z.2.1 (sub_eq_self.mp h)⟩

/-- `(1 - z)⁻¹` in `Punc K`. -/
def puncInvOneSub (z : Punc K) : Punc K :=
  puncInv (puncOneSub z)

/-- `1 - z⁻¹` in `Punc K`. -/
def puncOneSubInv (z : Punc K) : Punc K :=
  puncOneSub (puncInv z)

/-- `z / (z - 1)` in `Punc K`. -/
def puncDivSubOne (z : Punc K) : Punc K :=
  puncInv (puncOneSubInv z)

end PreBlochQDefs

section Identities

variable {K : Type*} [Field K]

private def invSum (z : Punc K) : PreBlochQ K :=
  preBlochMk z + preBlochMk (puncInv z)

private lemma invSum_inv (z : Punc K) : invSum (puncInv z) = invSum z := by
  unfold invSum
  rw [add_comm]
  congr 1
  exact preBlochMk_congr (inv_inv z.1)

private lemma invSum_sub_add (x y : Punc K) (hxy : x.1 ≠ y.1) :
    invSum x - invSum y + invSum (puncDiv hxy) = 0 := by
  have hxy' : (puncInv x).1 ≠ (puncInv y).1 := fun h => hxy (inv_injective h)
  have h1 := preBlochMk_fiveTerm x y hxy
  have h2 := preBlochMk_fiveTerm (puncInv x) (puncInv y) hxy'
  have eDiv : (puncDiv hxy').1 = (puncInv (puncDiv hxy)).1 := by
    change y.1⁻¹ / x.1⁻¹ = (y.1 / x.1)⁻¹
    rw [inv_div, div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  have eInvSub : (puncInvSubDiv hxy').1 = (puncOneSubDiv hxy).1 := by
    change (1 - (x.1⁻¹)⁻¹) / (1 - (y.1⁻¹)⁻¹) = (1 - x.1) / (1 - y.1)
    rw [inv_inv, inv_inv]
  have eOneSub : (puncOneSubDiv hxy').1 = (puncInvSubDiv hxy).1 := by
    rfl
  rw [preBlochMk_congr eDiv, preBlochMk_congr eInvSub, preBlochMk_congr eOneSub] at h2
  have hsum : (preBlochMk x - preBlochMk y + preBlochMk (puncDiv hxy) -
      preBlochMk (puncInvSubDiv hxy) + preBlochMk (puncOneSubDiv hxy)) +
    (preBlochMk (puncInv x) - preBlochMk (puncInv y) + preBlochMk (puncInv (puncDiv hxy)) -
      preBlochMk (puncOneSubDiv hxy) + preBlochMk (puncInvSubDiv hxy)) = 0 := by
    rw [h1, h2, add_zero]
  unfold invSum
  calc preBlochMk x + preBlochMk (puncInv x) - (preBlochMk y + preBlochMk (puncInv y)) +
        (preBlochMk (puncDiv hxy) + preBlochMk (puncInv (puncDiv hxy)))
      = (preBlochMk x - preBlochMk y + preBlochMk (puncDiv hxy) -
          preBlochMk (puncInvSubDiv hxy) + preBlochMk (puncOneSubDiv hxy)) +
        (preBlochMk (puncInv x) - preBlochMk (puncInv y) + preBlochMk (puncInv (puncDiv hxy)) -
          preBlochMk (puncOneSubDiv hxy) + preBlochMk (puncInvSubDiv hxy)) := by abel
    _ = 0 := hsum

private lemma oneSubSum_eq (x y : Punc K) :
    preBlochMk x + preBlochMk (puncOneSub x) = preBlochMk y + preBlochMk (puncOneSub y) := by
  by_cases hxy : x.1 = y.1
  · rw [preBlochMk_congr hxy]
    congr 1
    exact preBlochMk_congr (by change 1 - x.1 = 1 - y.1; rw [hxy])
  · have hxy' : (puncOneSub y).1 ≠ (puncOneSub x).1 := by
      intro h
      exact hxy (sub_right_injective h).symm
    have h1 := preBlochMk_fiveTerm x y hxy
    have h2 := preBlochMk_fiveTerm (puncOneSub y) (puncOneSub x) hxy'
    have eDiv : (puncDiv hxy').1 = (puncOneSubDiv hxy).1 := rfl
    have eOneSub : (puncOneSubDiv hxy').1 = (puncDiv hxy).1 := by
      change (1 - (1 - y.1)) / (1 - (1 - x.1)) = y.1 / x.1
      rw [sub_sub_cancel, sub_sub_cancel]
    have eInvSub : (puncInvSubDiv hxy').1 = (puncInvSubDiv hxy).1 := by
      change (1 - (1 - y.1)⁻¹) / (1 - (1 - x.1)⁻¹) = (1 - x.1⁻¹) / (1 - y.1⁻¹)
      have hx0 : x.1 ≠ 0 := x.2.1
      have hy0 : y.1 ≠ 0 := y.2.1
      have hx1 : 1 - x.1 ≠ 0 := sub_ne_zero.mpr x.2.2.symm
      have hy1 : 1 - y.1 ≠ 0 := sub_ne_zero.mpr y.2.2.symm
      have h1 : 1 - (1 - x.1)⁻¹ ≠ 0 :=
        sub_ne_zero.mpr (fun h => x.2.1 (sub_eq_self.mp (inv_eq_one.mp h.symm)))
      have h2 : 1 - y.1⁻¹ ≠ 0 :=
        sub_ne_zero.mpr (fun h => y.2.2 (inv_eq_one.mp h.symm))
      rw [div_eq_div_iff h1 h2]
      field_simp [hx0, hy0, hx1, hy1]
      ring
    rw [preBlochMk_congr eDiv, preBlochMk_congr eOneSub, preBlochMk_congr eInvSub] at h2
    have hdiff : (preBlochMk x - preBlochMk y + preBlochMk (puncDiv hxy) -
        preBlochMk (puncInvSubDiv hxy) + preBlochMk (puncOneSubDiv hxy)) -
      (preBlochMk (puncOneSub y) - preBlochMk (puncOneSub x) + preBlochMk (puncOneSubDiv hxy) -
        preBlochMk (puncInvSubDiv hxy) + preBlochMk (puncDiv hxy)) = 0 := by
      rw [h1, h2, sub_zero]
    have hsub : (preBlochMk x + preBlochMk (puncOneSub x)) -
        (preBlochMk y + preBlochMk (puncOneSub y)) = 0 := by
      calc (preBlochMk x + preBlochMk (puncOneSub x)) -
            (preBlochMk y + preBlochMk (puncOneSub y))
          = (preBlochMk x - preBlochMk y + preBlochMk (puncDiv hxy) -
              preBlochMk (puncInvSubDiv hxy) + preBlochMk (puncOneSubDiv hxy)) -
            (preBlochMk (puncOneSub y) - preBlochMk (puncOneSub x) + preBlochMk (puncOneSubDiv hxy) -
              preBlochMk (puncInvSubDiv hxy) + preBlochMk (puncDiv hxy)) := by abel
        _ = 0 := hdiff
    exact sub_eq_zero.mp hsub

private lemma invSum_eq_zero_of_ne_neg_one (x : Punc K) (hx : x.1 ≠ -1) :
    invSum x = 0 := by
  have hx2_ne_one : x.1 ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with h1 | h2
    · exact x.2.2 h1
    · exact hx h2
  have hx_ne_inv : x.1 ≠ (puncInv x).1 := by
    intro h
    have : x.1 * x.1 = 1 := by
      conv_rhs => rw [← mul_inv_cancel₀ x.2.1]
      exact congrArg (x.1 * ·) h
    exact hx2_ne_one (by rw [sq]; exact this)
  have hsq : invSum (puncDiv hx_ne_inv) = 0 := by
    have h := invSum_sub_add x (puncInv x) hx_ne_inv
    rw [invSum_inv x, sub_self, zero_add] at h
    exact h
  let xsq : Punc K := ⟨x.1 ^ 2, pow_ne_zero 2 x.2.1, hx2_ne_one⟩
  have hsq_eq : (puncInv (puncDiv hx_ne_inv)).1 = xsq.1 := by
    change (x.1⁻¹ / x.1)⁻¹ = x.1 ^ 2
    field_simp
  have hxsq_zero : invSum xsq = 0 := by
    have h0 : invSum (puncInv (puncDiv hx_ne_inv)) = 0 := by
      rw [invSum_inv, hsq]
    have h1 : puncInv (puncDiv hx_ne_inv) = xsq := Subtype.ext hsq_eq
    rwa [h1] at h0
  have hx_ne_xsq : x.1 ≠ xsq.1 := by
    intro h
    have : x.1 * (x.1 - 1) = 0 := by
      change x.1 = x.1 ^ 2 at h
      linear_combination -h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact x.2.1 h0
    · exact x.2.2 (sub_eq_zero.mp h1)
  have hdiv_eq : puncDiv hx_ne_xsq = x := by
    apply Subtype.ext
    change x.1 ^ 2 / x.1 = x.1
    field_simp
  have h2 := invSum_sub_add x xsq hx_ne_xsq
  rw [hxsq_zero, sub_zero, hdiv_eq] at h2
  have htwo : (2 : ℚ) • invSum x = 0 := by
    rw [two_smul]
    exact h2
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

variable [CharZero K]

/-- Inversion antisymmetry in `PreBlochQ K`: `[z] + [z⁻¹] = 0`. -/
theorem preBlochMk_add_inv (z : Punc K) :
    preBlochMk z + preBlochMk (puncInv z) = 0 := by
  change invSum z = 0
  by_cases hz : z.1 = -1
  · let p2 : Punc K := ⟨2, by norm_num, by norm_num⟩
    let pm2 : Punc K := ⟨-2, by norm_num, by norm_num⟩
    have h2 : invSum p2 = 0 := invSum_eq_zero_of_ne_neg_one p2 (by norm_num)
    have hm2 : invSum pm2 = 0 := invSum_eq_zero_of_ne_neg_one pm2 (by norm_num)
    have hne : p2.1 ≠ pm2.1 := by norm_num
    have hdiv : puncDiv hne = z := by
      apply Subtype.ext
      change (-2 : K) / 2 = z.1
      rw [hz]
      norm_num
    have h := invSum_sub_add p2 pm2 hne
    rw [h2, hm2, sub_self, zero_add, hdiv] at h
    exact h
  · exact invSum_eq_zero_of_ne_neg_one z hz

theorem preBlochMk_inv (z : Punc K) :
    preBlochMk (puncInv z) = -preBlochMk z :=
  eq_neg_of_add_eq_zero_right (preBlochMk_add_inv z)

/-- Reflection antisymmetry in `PreBlochQ K`: `[z] + [1 - z] = 0`. -/
theorem preBlochMk_add_one_sub (z : Punc K) :
    preBlochMk z + preBlochMk (puncOneSub z) = 0 := by
  let half : Punc K := ⟨(2 : K)⁻¹, by norm_num, by norm_num⟩
  let neg1 : Punc K := ⟨-1, by norm_num, by norm_num⟩
  let two : Punc K := ⟨2, by norm_num, by norm_num⟩
  have hneg1 : preBlochMk neg1 = 0 := by
    have h := preBlochMk_add_inv neg1
    have e : puncInv neg1 = neg1 := Subtype.ext (by change (-1 : K)⁻¹ = -1; norm_num)
    rw [e] at h
    have h2 : (2 : ℚ) • preBlochMk neg1 = 0 := by rw [two_smul]; exact h
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hhalf_one_sub : puncOneSub half = half := by
    apply Subtype.ext
    change 1 - (2 : K)⁻¹ = (2 : K)⁻¹
    norm_num
  have hneg1_one_sub : puncOneSub neg1 = two := by
    apply Subtype.ext
    change 1 - (-1 : K) = 2
    norm_num
  have htwo_inv : puncInv two = half := Subtype.ext rfl
  have htwo : preBlochMk two = -preBlochMk half := by
    have h := preBlochMk_add_inv two
    rw [htwo_inv] at h
    exact eq_neg_of_add_eq_zero_left h
  have hconst := oneSubSum_eq half neg1
  rw [hhalf_one_sub, hneg1_one_sub, hneg1, zero_add, htwo] at hconst
  have h3 : (3 : ℚ) • preBlochMk half = 0 := by
    have h3' : preBlochMk half + preBlochMk half + preBlochMk half = 0 := by
      rw [hconst, neg_add_cancel]
    calc (3 : ℚ) • preBlochMk half
        = (2 : ℚ) • preBlochMk half + preBlochMk half := by
          rw [show (3 : ℚ) = 2 + 1 by norm_num, add_smul, one_smul]
      _ = preBlochMk half + preBlochMk half + preBlochMk half := by rw [two_smul]
      _ = 0 := h3'
  have hhalf_zero : preBlochMk half = 0 :=
    (smul_eq_zero.mp h3).resolve_left (by norm_num)
  rw [oneSubSum_eq z half, hhalf_one_sub, hhalf_zero, add_zero]

theorem preBlochMk_one_sub (z : Punc K) :
    preBlochMk (puncOneSub z) = -preBlochMk z :=
  eq_neg_of_add_eq_zero_right (preBlochMk_add_one_sub z)

theorem preBlochMk_inv_one_sub (z : Punc K) :
    preBlochMk (puncInvOneSub z) = preBlochMk z := by
  unfold puncInvOneSub
  rw [preBlochMk_inv, preBlochMk_one_sub, neg_neg]

theorem preBlochMk_one_sub_inv (z : Punc K) :
    preBlochMk (puncOneSubInv z) = preBlochMk z := by
  unfold puncOneSubInv
  rw [preBlochMk_one_sub, preBlochMk_inv, neg_neg]

theorem preBlochMk_div_sub_one (z : Punc K) :
    preBlochMk (puncDivSubOne z) = -preBlochMk z := by
  unfold puncDivSubOne
  rw [preBlochMk_inv, preBlochMk_one_sub_inv]

/-! ## Full `S₄`-antisymmetry of cross-ratios -/

/-- Cross-ratio of 4 pairwise distinct points in `K`, using the GTZ/Dupont–Zickert convention
`[x₀ : x₁ : x₂ : x₃] = ((x₀ - x₃)(x₁ - x₂)) / ((x₀ - x₂)(x₁ - x₃))`. -/
def puncCrossRatio (x : Fin 4 → K) (hx : Function.Injective x) : Punc K :=
  ⟨((x 0 - x 3) * (x 1 - x 2)) / ((x 0 - x 2) * (x 1 - x 3)),
    div_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide))) (sub_ne_zero.mpr (hx.ne (by decide))))
      (mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide))) (sub_ne_zero.mpr (hx.ne (by decide)))),
    by
      intro h
      have hden : (x 0 - x 2) * (x 1 - x 3) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide))) (sub_ne_zero.mpr (hx.ne (by decide)))
      have heq := (div_eq_one_iff_eq hden).mp h
      have hfac : (x 0 - x 1) * (x 2 - x 3) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp hfac with h01 | h23
      · exact hx.ne (by decide : (0 : Fin 4) ≠ 1) (sub_eq_zero.mp h01)
      · exact hx.ne (by decide : (2 : Fin 4) ≠ 3) (sub_eq_zero.mp h23)⟩

private lemma puncCrossRatio_swap_01 (x : Fin 4 → K) (hx : Function.Injective x) :
    preBlochMk (puncCrossRatio (x ∘ Equiv.swap 0 1) (hx.comp (Equiv.swap 0 1).injective)) =
      -preBlochMk (puncCrossRatio x hx) := by
  rw [← preBlochMk_inv]
  apply preBlochMk_congr
  change ((x 1 - x 3) * (x 0 - x 2)) / ((x 1 - x 2) * (x 0 - x 3)) =
    (((x 0 - x 3) * (x 1 - x 2)) / ((x 0 - x 2) * (x 1 - x 3)))⁻¹
  rw [inv_div]
  ring

private lemma puncCrossRatio_swap_12 (x : Fin 4 → K) (hx : Function.Injective x) :
    preBlochMk (puncCrossRatio (x ∘ Equiv.swap 1 2) (hx.comp (Equiv.swap 1 2).injective)) =
      -preBlochMk (puncCrossRatio x hx) := by
  rw [← preBlochMk_div_sub_one]
  apply preBlochMk_congr
  change ((x 0 - x 3) * (x 2 - x 1)) / ((x 0 - x 1) * (x 2 - x 3)) =
    (1 - (((x 0 - x 3) * (x 1 - x 2)) / ((x 0 - x 2) * (x 1 - x 3)))⁻¹)⁻¹
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h03 : x 0 - x 3 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h12 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h13 : x 1 - x 3 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h23 : x 2 - x 3 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  apply eq_inv_of_mul_eq_one_left
  field_simp [h01, h02, h03, h12, h13, h23]
  ring

private lemma puncCrossRatio_swap_23 (x : Fin 4 → K) (hx : Function.Injective x) :
    preBlochMk (puncCrossRatio (x ∘ Equiv.swap 2 3) (hx.comp (Equiv.swap 2 3).injective)) =
      -preBlochMk (puncCrossRatio x hx) := by
  rw [← preBlochMk_inv]
  apply preBlochMk_congr
  change ((x 0 - x 2) * (x 1 - x 3)) / ((x 0 - x 3) * (x 1 - x 2)) =
    (((x 0 - x 3) * (x 1 - x 2)) / ((x 0 - x 2) * (x 1 - x 3)))⁻¹
  rw [inv_div]

private lemma puncCrossRatio_swap_02 (x : Fin 4 → K) (hx : Function.Injective x) :
    preBlochMk (puncCrossRatio (x ∘ Equiv.swap 0 2) (hx.comp (Equiv.swap 0 2).injective)) =
      -preBlochMk (puncCrossRatio x hx) := by
  rw [← preBlochMk_one_sub]
  apply preBlochMk_congr
  change ((x 2 - x 3) * (x 1 - x 0)) / ((x 2 - x 0) * (x 1 - x 3)) =
    1 - ((x 0 - x 3) * (x 1 - x 2)) / ((x 0 - x 2) * (x 1 - x 3))
  have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h20 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h13 : x 1 - x 3 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  field_simp
  ring

private lemma puncCrossRatio_swap_13 (x : Fin 4 → K) (hx : Function.Injective x) :
    preBlochMk (puncCrossRatio (x ∘ Equiv.swap 1 3) (hx.comp (Equiv.swap 1 3).injective)) =
      -preBlochMk (puncCrossRatio x hx) := by
  rw [← preBlochMk_one_sub]
  apply preBlochMk_congr
  change ((x 0 - x 1) * (x 3 - x 2)) / ((x 0 - x 2) * (x 3 - x 1)) =
    1 - ((x 0 - x 3) * (x 1 - x 2)) / ((x 0 - x 2) * (x 1 - x 3))
  have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h13 : x 1 - x 3 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h31 : x 3 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  field_simp
  ring

private lemma puncCrossRatio_swap_03 (x : Fin 4 → K) (hx : Function.Injective x) :
    preBlochMk (puncCrossRatio (x ∘ Equiv.swap 0 3) (hx.comp (Equiv.swap 0 3).injective)) =
      -preBlochMk (puncCrossRatio x hx) := by
  rw [← preBlochMk_div_sub_one]
  apply preBlochMk_congr
  change ((x 3 - x 0) * (x 1 - x 2)) / ((x 3 - x 2) * (x 1 - x 0)) =
    (1 - (((x 0 - x 3) * (x 1 - x 2)) / ((x 0 - x 2) * (x 1 - x 3)))⁻¹)⁻¹
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h10 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h03 : x 0 - x 3 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h12 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h13 : x 1 - x 3 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h32 : x 3 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  apply eq_inv_of_mul_eq_one_left
  field_simp [h01, h10, h02, h03, h12, h13, h32]
  ring

private lemma puncCrossRatio_swap (a b : Fin 4) (hab : a ≠ b)
    (x : Fin 4 → K) (hx : Function.Injective x) :
    preBlochMk (puncCrossRatio (x ∘ Equiv.swap a b) (hx.comp (Equiv.swap a b).injective)) =
      -preBlochMk (puncCrossRatio x hx) := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact puncCrossRatio_swap_01 x hx
  · exact puncCrossRatio_swap_02 x hx
  · exact puncCrossRatio_swap_03 x hx
  · rw [Equiv.swap_comm]; exact puncCrossRatio_swap_01 x hx
  · exact absurd rfl hab
  · exact puncCrossRatio_swap_12 x hx
  · exact puncCrossRatio_swap_13 x hx
  · rw [Equiv.swap_comm]; exact puncCrossRatio_swap_02 x hx
  · rw [Equiv.swap_comm]; exact puncCrossRatio_swap_12 x hx
  · exact absurd rfl hab
  · exact puncCrossRatio_swap_23 x hx
  · rw [Equiv.swap_comm]; exact puncCrossRatio_swap_03 x hx
  · rw [Equiv.swap_comm]; exact puncCrossRatio_swap_13 x hx
  · rw [Equiv.swap_comm]; exact puncCrossRatio_swap_23 x hx
  · exact absurd rfl hab

/-- Full `S₄`-antisymmetry of cross-ratios in `PreBlochQ K`. -/
theorem preBlochMk_crossRatio_perm (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → K) (hx : Function.Injective x) :
    preBlochMk (puncCrossRatio (x ∘ σ) (hx.comp σ.injective)) =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • preBlochMk (puncCrossRatio x hx) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one =>
    simp only [Equiv.Perm.coe_one, Function.comp_id, map_one, Units.val_one, Int.cast_one, one_smul]
  | swap_mul f a b hab ih =>
    have hcomp : x ∘ ⇑(Equiv.swap a b * f) = (x ∘ Equiv.swap a b) ∘ f := rfl
    have h1 := ih (x ∘ Equiv.swap a b) (hx.comp (Equiv.swap a b).injective)
    have h2 := puncCrossRatio_swap a b hab x hx
    rw [map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_neg, Int.cast_one, neg_one_mul, neg_smul]
    calc preBlochMk (puncCrossRatio (x ∘ ⇑(Equiv.swap a b * f))
            (hx.comp (Equiv.swap a b * f).injective))
        = preBlochMk (puncCrossRatio ((x ∘ Equiv.swap a b) ∘ f)
            ((hx.comp (Equiv.swap a b).injective).comp f.injective)) := rfl
      _ = ((Equiv.Perm.sign f : ℤ) : ℚ) •
            preBlochMk (puncCrossRatio (x ∘ Equiv.swap a b)
              (hx.comp (Equiv.swap a b).injective)) := h1
      _ = ((Equiv.Perm.sign f : ℤ) : ℚ) • (-preBlochMk (puncCrossRatio x hx)) := by rw [h2]
      _ = -(((Equiv.Perm.sign f : ℤ) : ℚ) • preBlochMk (puncCrossRatio x hx)) := smul_neg _ _

end Identities

end Ramakrishnan.BorelSurge
