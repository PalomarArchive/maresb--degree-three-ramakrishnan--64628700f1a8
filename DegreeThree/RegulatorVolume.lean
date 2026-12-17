module

public import DegreeThree.RamakrishnanStatement

/-!
# The volume identity

The imaginary part of the regulator at an embedding is the Bloch–Wigner volume there. With
`T = (2πi)² = -4π²` this is equation (2) of the paper, `T Im q = D_s(β)`.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

namespace Ramakrishnan

/-- `ℚ`-linear projection `ℂ ⊗[ℚ] ℂ →ₗ[ℚ] ℝ` sending `a ⊗ₜ b ↦ a.re * b.im`. -/
private def imWedge : TensorProduct ℚ ℂ ℂ →ₗ[ℚ] ℝ :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => a.re * b.im
          map_add' := fun b₁ b₂ => by simp [mul_add]
          map_smul' := fun q b => by
            simp only [Rat.smul_def, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
              zero_mul, add_zero, RingHom.id_apply]
            ring }
      map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
      map_smul' := fun q a => by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Rat.smul_def,
          Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero,
          RingHom.id_apply]
        ring }

private lemma imWedge_wedgeQ (a b : ℂ) : imWedge (wedgeQ a b) = a.re * b.im - b.re * a.im := by
  simp [imWedge, wedgeQ]

private lemma imWedge_nyWedgeGen (z : ℂ) :
    imWedge (nyWedgeGen z) = blochWigner z / (2 * Real.pi ^ 2) := by
  simp only [nyWedgeGen, map_add, imWedge_wedgeQ, complexRogers, blochWigner]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiv_tau : ∀ w : ℂ,
      (w / (2 * (Real.pi : ℂ) * Complex.I)).re = w.im / (2 * Real.pi) ∧
      (w / (2 * (Real.pi : ℂ) * Complex.I)).im = -w.re / (2 * Real.pi) := by
    intro w
    constructor
    · simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_apply]
      field_simp [hpi]
      ring
    · simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_apply]
      field_simp [hpi]
      ring
  have h1 := hdiv_tau (Complex.log z)
  have h2 := hdiv_tau (Complex.log (1 - z))
  rw [h1.1, h1.2, h2.1, h2.2]
  have hdiv_pi2 : ∀ w : ℂ, (w / (2 * (Real.pi : ℂ) ^ 2)).im = w.im / (2 * Real.pi ^ 2) := by
    intro w
    have : 2 * (Real.pi : ℂ) ^ 2 = ((2 * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_im]
  rw [hdiv_pi2]
  simp only [Complex.one_re, Complex.one_im, one_mul, mul_zero, sub_zero,
    Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.log_re, Complex.log_im]
  field_simp [hpi]
  ring

/-- Every representative `q` of the regulator of `β` at `s` satisfies `-4π² Im q = D_s(β)`. -/
theorem regulator_volume {K : Type} [Field K] {s : K →+* ℂ} (d : RegulatorData K s)
    (β : BlochGroup K) (q : ℂ) (hq : Submodule.Quotient.mk q = d.reg β) :
    -(4 * Real.pi ^ 2) * q.im = d.bwMap s β := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ β
  have hsum : ∀ b : PreBloch K, imWedge (nyWedgePre s b) = bwPre s b / (2 * Real.pi ^ 2) := by
    intro b
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_div]
    | single z r =>
      simp only [nyWedgePre, bwPre, Finsupp.linearCombination_single, map_smul, imWedge_nyWedgeGen,
        Rat.smul_def, mul_div_assoc]
  have h := congrArg imWedge (d.reg_spec c)
  rw [← hq, hsum, ← d.bwMap_spec] at h
  change imWedge (wedgeQ 1 (-2 * q)) = _ at h
  rw [imWedge_wedgeQ] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [Complex.one_re, Complex.one_im, mul_zero, sub_zero, one_mul, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, zero_mul,
    add_zero] at h
  field_simp at h
  linarith

end Ramakrishnan
