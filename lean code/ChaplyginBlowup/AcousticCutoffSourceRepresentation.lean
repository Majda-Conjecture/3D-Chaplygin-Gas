import ChaplyginBlowup.AcousticMollifiedSourceComponents
import ChaplyginBlowup.AcousticMollifiedPhysicalFields
import ChaplyginBlowup.AcousticSobolevSpatialCutoff

/-! Join the actual source representation to the same pressure and
potential traces used in the integrated laws of the spatial approximation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 5000000 in
/-- The residuals of the original cutoff balances have exactly the
canonical ordinary source with the physical commutator and the
canonical annular source. This identification uses the same fixed
mollified closed traces at every spatial point of the contributing slices. -/
theorem spatialConvolution_cutoff_source_representation {T R : ℝ} (hT : 0 ≤ T) (n : ℕ)
    {U F W E : Variables ℝ} (hU : U.Sobolev (timeMeasure T))
    (hF : F.Sobolev (timeMeasure T)) (hW : W.Sobolev (timeMeasure T))
    (P Ψ : Trace T ScalarL2)
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => (U.spatialCut R).p (t,x)) =ᵐ[volume] traceToLp hT P t)
    (hΨ : ∀ᵐ t ∂timeMeasure T, (fun x => (U.spatialCut R).potential (t,x)) =ᵐ[volume] traceToLp hT Ψ t)
    {c G f : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hS : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (fun x => c (t,x)) ∧
      (∀ x, c (t,x) ≠ 0) ∧ ContDiff ℝ ∞ (fun x => v (t,x))) :
    let τ := timeMeasure T
    let Y := U.spatialCut R
    let κ := spatialSmoothingTest n
    let pδ (t : ℝ) := spatialConvolution κ (fun x => traceExtension hT P t x)
    let qδ (t : ℝ) := gradient (spatialConvolution κ (fun x => traceExtension hT Ψ t x))
    let A (t : ℝ) (x : Space) := vectorFlux (c (t,x)) (v (t,x)) (Y.q (t,x)) (Y.p (t,x))
    let B (t : ℝ) (x : Space) := scalarFlux (c (t,x)) (v (t,x)) (Y.q (t,x)) (Y.p (t,x))
    let Aδ (t : ℝ) (x : Space) := vectorFlux (c (t,x)) (v (t,x)) (qδ t x) (pδ t x)
    let Bδ (t : ℝ) (x : Space) := scalarFlux (c (t,x)) (v (t,x)) (qδ t x) (pδ t x)
    (∀ᵐ t ∂τ, LocallyIntegrable (fun x => Y.kineticPair (t,x)) volume ∧
      LocallyIntegrable (fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) (Y.kineticPair (t,x))) volume) →
    (∀ᵐ t ∂τ, LocallyIntegrable (fun x => F.potential (t,x)) volume ∧
      LocallyIntegrable (fun x => W.potential (t,x)) volume) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      E.p (t,x) = divergence (fun y => (physicalSpatialFluxError n c v Y (t,y)).snd) x ∧
      E.q (t,x) = gradient (fun y => (physicalSpatialFluxError n c v Y (t,y)).fst) x ∧
      E.potential (t,x) = (physicalSpatialFluxError n c v Y (t,x)).fst) →
    (∀ᵐ t ∂τ, (∀ x, G (t,x) = (spatiallyMollify n F.p (t,x)+
        divergence (spatialConvolution κ (A t)-Aδ t) x)+spatiallyMollify n W.p (t,x)) ∧
      (∀ x, f (t,x) = (spatiallyMollify n F.potential (t,x)+
        (spatialConvolution κ (B t)-Bδ t) x)+spatiallyMollify n W.potential (t,x))) →
    let J (Z : Variables ℝ) : Variables ℝ :=
      ⟨spatiallyMollify n Z.p,spatiallyMollify n Z.q,spatiallyMollify n Z.potential⟩
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      G (t,x) = (J F+E+J W).p (t,x) ∧
      gradient (fun y => f (t,y)) x = (J F+E+J W).q (t,x) ∧
      f (t,x) = (J F+E+J W).potential (t,x) := by
  intro τ Y κ pδ qδ A B Aδ Bδ hLoc hSrc hErr hExact J
  have hD : ∀ᵐ t ∂τ,
      Differentiable ℝ (fun x => spatiallyMollify n F.potential (t,x)) ∧
      Differentiable ℝ (fun x => spatiallyMollify n W.potential (t,x)) ∧
      Differentiable ℝ (fun x => (physicalSpatialFluxError n c v Y (t,x)).fst) := by
    filter_upwards [hLoc,hSrc,hS] with t hl hs hc
    have hC := contDiffOn_univ.mp (acousticFluxPairMap_contDiffOn hc.1.contDiffOn
      (fun x _ => hc.2.1 x) hc.2.2.contDiffOn)
    have hE : ContDiff ℝ ∞ (fun x => physicalSpatialFluxError n c v Y (t,x)) :=
      (spatialConvolution_smooth_of_locallyIntegrable κ hl.2).sub
        (hC.clm_apply (spatialConvolution_smooth_of_locallyIntegrable κ hl.1))
    exact ⟨(spatialConvolution_smooth_of_locallyIntegrable κ hs.1).differentiable (by simp),
      (spatialConvolution_smooth_of_locallyIntegrable κ hs.2).differentiable (by simp),
      ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp hE).differentiable (by simp)⟩
  apply spatiallyMollify_source_components_of_physical_error n hF hW hLoc hErr hD
  filter_upwards [hExact,hU.spatialConvolution_cutoffTrace_eq hT P Ψ κ (outerCutoff_smooth R) hP hΨ] with t hs ht
  have hp : pδ t = spatialConvolution κ (fun x => Y.p (t,x)) := ht.1
  have hq : qδ t = spatialConvolution κ (fun x => Y.q (t,x)) := ht.2.2
  have hA : Aδ t = fun x => vectorFlux (c (t,x)) (v (t,x))
      (spatialConvolution κ (fun y => Y.q (t,y)) x) (spatialConvolution κ (fun y => Y.p (t,y)) x) := by
    funext x
    dsimp only [Aδ]
    rw [hp,hq]
  have hB : Bδ t = fun x => scalarFlux (c (t,x)) (v (t,x))
      (spatialConvolution κ (fun y => Y.q (t,y)) x) (spatialConvolution κ (fun y => Y.p (t,y)) x) := by
    funext x
    dsimp only [Bδ]
    rw [hp,hq]
  have hs₀ := hs.1
  have hs₁ := hs.2
  rw [hA] at hs₀
  rw [hB] at hs₁
  exact ⟨hs₀,hs₁⟩

end ChaplyginBlowup.Acoustic
