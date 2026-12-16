import BorelInterface
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelBound
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableKunneth
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableWeight
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableExtension
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionComplete
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsResult
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.MixedTate.MT.Change
import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Sampling
import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Transfer
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Tangent
import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Independence

/-!
# Upstream OAI K-Theory and PathSpan Assembly for Borel's Theorem in Degree Three

Assembles `HasRingKModel` and the upstream `OAI` instances, and proves
`UpstreamBorelPackage` for `Limit3` and `limit3Map`.
-/

noncomputable section

namespace Ramakrishnan.BorelSurge

open CategoryTheory NumberField
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.KTheory
open OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

theorem upstream_barGen :
    OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.BarGen :=
  @OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.BarGen.assemblyStep

private theorem upstream_stageAdditivity :
    OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.StageAdditivity :=
  @OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.StageAdditivity.assemblyStep
    upstream_barGen

private theorem upstream_stableIso :
    OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.StableIso :=
  @OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.StableIso.assemblyStep
    upstream_stageAdditivity

private theorem upstream_unitsQiso :
    OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.UnitsQiso :=
  @OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.UnitsQiso.assemblyStep
    upstream_stageAdditivity

private theorem upstream_borelBound :
    OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.BorelBound :=
  @OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable.BorelBound.assemblyStep
    upstream_stageAdditivity

private theorem upstream_hasExactKModel :
    OAI.NumberTheory.Transcendence.MixedTate.KTheory.HasExactKModel :=
  @OAI.NumberTheory.Transcendence.MixedTate.KTheory.HasExactKModel.assemblyStep

private theorem upstream_smoothPD :
    OAI.NumberTheory.Transcendence.SmoothPD.{0} :=
  @OAI.NumberTheory.Transcendence.SmoothPD.assemblyStep.{0}

private theorem upstream_hasRingKModel :
    OAI.NumberTheory.Transcendence.MixedTate.KTheory.HasRingKModel :=
  @OAI.NumberTheory.Transcendence.MixedTate.KTheory.HasRingKModel.assemblyStep
    upstream_hasExactKModel
    upstream_smoothPD
    upstream_stableIso
    upstream_unitsQiso
    upstream_borelBound

theorem upstreamBorelPackage : Ramakrishnan.BorelSurge.UpstreamBorelPackage := by
  obtain ⟨M⟩ := upstream_hasRingKModel
  refine ⟨?_, ?_⟩
  · intro E _ _ _
    obtain ⟨hfin, hrank⟩ := M.borel E 3 (by decide)
    have hbij : Function.Bijective ((M.tau E).H (-3)) :=
      M.tau_bijective E (by decide)
    let e : Limit3 E ≃ₗ[ℚ] (M.obj E).H (-3) :=
      LinearEquiv.ofBijective ((M.tau E).H (-3)).toRatLinearMap hbij
    have hfin' : Module.Finite ℚ (Limit3 E) := Module.Finite.equiv e.symm
    have hrank' : Module.finrank ℚ (Limit3 E) ≤ Fintype.card (InfinitePlace E) := by
      rw [e.finrank_eq]
      simpa [show ¬ Even (3 : ℕ) by decide] using hrank
    exact ⟨hfin', hrank'⟩
  · intro F E _ _ _ f x y hxy
    have hnat (z : Limit3 F) :
        ((M.tau E).H (-3)) (limit3Map f z) = ((M.map f).H (-3)) (((M.tau F).H (-3)) z) := by
      rw [limit3Map_apply, ← AddMonoidHom.comp_apply, ← Cx.comp_H, M.tau_nat f, Cx.comp_H,
        AddMonoidHom.comp_apply]
    have hinj_tau : Function.Injective ((M.tau F).H (-3)) :=
      (M.tau_bijective F (by decide)).1
    have hinj_map : Function.Injective ((M.map f).H (-3)) :=
      M.field_injective f (-3)
    exact hinj_tau (hinj_map (by rw [← hnat x, ← hnat y, hxy]))

private theorem upstream_freeLine :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

private theorem upstream_sampling :
    OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Sampling :=
  @OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Sampling.assemblyStep

theorem upstream_arith_interp :
    OAI.NumberTheory.Transcendence.MixedTate.Interpolation.ArithmeticInterpolation :=
  @OAI.NumberTheory.Transcendence.MixedTate.Interpolation.ArithmeticInterpolation.assemblyStep
    upstream_sampling

theorem upstream_atlas_exists :
    OAI.NumberTheory.Transcendence.MixedTate.PathSpan.AtlasExistence :=
  @OAI.NumberTheory.Transcendence.MixedTate.PathSpan.AtlasExistence.assemblyStep
    upstream_freeLine

theorem upstream_path_indep :
    OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Independence :=
  @OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Independence.assemblyStep
    upstream_freeLine

#print axioms upstreamBorelPackage
#print axioms upstream_arith_interp
#print axioms upstream_atlas_exists
#print axioms upstream_path_indep
#print axioms upstream_barGen

end Ramakrishnan.BorelSurge
