import ChaplyginBlowup.AcousticFixedFeedback
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The exact weight terms in the four-component symmetric acoustic equation. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev HasContinuousBoundedSpatialDerivativesTo

/-- The scalar weight source and the vector weight term before the mass projection. -/
def acousticWeightFeedback (a R : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) : AcousticFibre →L[ℝ] AcousticFibre :=
  let L := conjugatingLogGradient a R z.2
  ⟪v z,L⟫ • ContinuousLinearMap.id ℝ AcousticFibre +
    (staticScalarFeedbackMap+staticPressureFeedbackMap) (c z • L)

theorem acousticWeightFeedback_apply (a R : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) (Y : AcousticFibre) :
    let L := conjugatingLogGradient a R z.2
    let b := ⟪v z,L⟫
    acousticWeightFeedback a R c v z Y =
      energyPairMap (b*Y.fst-c z*⟪L,Y.snd⟫, b • Y.snd-(c z*Y.fst) • L) := by
  intro L b
  change b • energyPairMap (Y.fst,Y.snd) +
    (-energyPairMap (⟪c z • L,Y.snd⟫,0) + -energyPairMap (0,Y.fst • (c z • L))) = _
  rw [← map_smul,← map_neg,← map_neg,← map_add,← map_add]
  apply congrArg energyPairMap
  apply Prod.ext
  · simp [real_inner_smul_left,sub_eq_add_neg]
  · simp [smul_smul,mul_comm,sub_eq_add_neg]

set_option maxHeartbeats 12500000 in
/-- The weight part at order `m` uses the actual background only through `m+2`. -/
theorem acousticWeightFeedback_continuousBoundedSpatialDerivatives
    {T a R : ℝ} (hR : 0 < R) (m : ℕ) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    let I := Icc (0:ℝ) T
    let A (t : I) (x : Space) := acousticWeightFeedback a R c v (t,x)
    (∀ t, ContDiff ℝ ∞ (A t)) ∧ HasContinuousBoundedSpatialDerivativesTo m A := by
  intro I A
  let L := conjugatingLogGradient a R
  have hL : ContDiff ℝ ∞ L := conjugatingLogGradient_contDiff a hR
  obtain ⟨B,hB,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hLJ : HasContinuousBoundedSpatialDerivativesTo (T := T) m (fun _ => L) :=
    of_timeIndependent L hL (fun w _ => ⟨B w,hB w⟩)
  let F (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hF (t : I) : ContDiff ℝ ∞ (F t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hFJ : HasContinuousBoundedSpatialDerivativesTo m F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G F hF hG hG₀
  have hVJ : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => v (t,x)) :=
    hFJ.map (WithLp.sndL 2 ℝ ℝ Space) hF
  have hCJ₀ : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => c (t,x)-1) :=
    hFJ.map (WithLp.fstL 2 ℝ ℝ Space) hF
  have hCJ : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => c (t,x)) := by
    simpa only [sub_add_cancel] using hCJ₀.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
  let P := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ AcousticFibre)
  let Q := staticScalarFeedbackMap+staticPressureFeedbackMap
  let b (t : I) (x : Space) := ⟪v (t,x),L x⟫
  let g (t : I) (x : Space) := c (t,x) • L x
  have hb (t : I) : ContDiff ℝ ∞ (b t) := ((innerSL ℝ).contDiff.comp (hv t)).clm_apply hL
  have hg (t : I) : ContDiff ℝ ∞ (g t) := (hc t).smul hL
  have hBJ : HasContinuousBoundedSpatialDerivativesTo m b := hVJ.bilinear (innerSL ℝ) hLJ hv (fun _ => hL)
  have hGJ : HasContinuousBoundedSpatialDerivativesTo m g := hCJ.bilinear (lsmul ℝ ℝ) hLJ hc (fun _ => hL)
  exact ⟨fun t => (P.contDiff.comp (hb t)).add (Q.contDiff.comp (hg t)),
    (hBJ.map P hb).add (hGJ.map Q hg) (fun t => P.contDiff.comp (hb t))
      (fun t => Q.contDiff.comp (hg t))⟩

end ChaplyginBlowup.Acoustic
