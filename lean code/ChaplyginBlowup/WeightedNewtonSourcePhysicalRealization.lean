import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity
import ChaplyginBlowup.WeightedInverseSourceClosedTrace

/-! The one continuous source array gives the scalar and vector forcing
in the Chapter 3 inverse, in the same normalization and weight. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 7500000 in
theorem exists_weightedInversePhysicalSource_of_spatialTrace {T a R : ℝ} (hT : 0 ≤ T)
    (S : List Space → Trace T EnergySpace)
    (hS : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t)) :
    ∃ (f : SpaceTime → ℝ) (F : SpaceTime → Space),
      Continuous f ∧ Continuous F ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => f (t,x)) ∧ ContDiff ℝ ∞ (fun x => F (t,x))) ∧
      let χ (z : SpaceTime) := conjugatingWeight a R z.2
      let P (z : SpaceTime) := energyPairMap (χ z*f z,χ z • F z)
      let D (w : List Space) := traceToLp hT (S w)
      (∀ t : Icc (0:ℝ) T, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => P (t,x)) ∧
      (∀ m, HasTimeL2SpatialWeakDerivativesTo m D) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), D [] t x = P (t,x)) ∧
      AEStronglyMeasurable P ((timeMeasure T).prod (volume : Measure Space)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT (S []) t : Space → AcousticFibre)) := by
  obtain ⟨B,hB,hBs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives S hS
  let E (z : SpaceTime) := B [] (projIcc 0 T hT z.1) z.2
  let χ (z : SpaceTime) := conjugatingWeight a R z.2
  let χInv (x : Space) := (conjugatingWeight a R x)⁻¹
  have hχ : ContDiff ℝ ∞ χInv := (conjugatingWeight_contDiff a R).inv
    (fun x => (conjugatingWeight_pos a R x).ne')
  have hE : Continuous E := continuous_eval.comp
    (((B []).continuous.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  let p := WithLp.fstL 2 ℝ ℝ Space
  let q := WithLp.sndL 2 ℝ ℝ Space
  let f (z : SpaceTime) := χInv z.2*p (E z)
  let F (z : SpaceTime) := χInv z.2 • q (E z)
  have hf : Continuous f := (hχ.continuous.comp continuous_snd).mul (p.continuous.comp hE)
  have hF : Continuous F := (hχ.continuous.comp continuous_snd).smul (q.continuous.comp hE)
  have hAt (t : Icc (0:ℝ) T) : (fun x => E (t,x)) = (B [] t : Space → AcousticFibre) := by
    funext x
    dsimp only [E]
    rw [projIcc_of_mem hT t.property]
  have hSpatial (t : Icc (0:ℝ) T) :
      ContDiff ℝ ∞ (fun x => f (t,x)) ∧ ContDiff ℝ ∞ (fun x => F (t,x)) := by
    have h := hBs [] t
    rw [← hAt t] at h
    exact ⟨hχ.mul (p.contDiff.comp h),hχ.smul (q.contDiff.comp h)⟩
  let P (z : SpaceTime) := energyPairMap (χ z*f z,χ z • F z)
  have hP (z : SpaceTime) : P z = E z := by
    change energyPairMap (χ z*(χInv z.2*p (E z)),χ z • (χInv z.2 • q (E z))) = E z
    rw [← mul_assoc,smul_smul]
    have hInv : χ z*χInv z.2 = 1 := mul_inv_cancel₀ (conjugatingWeight_pos a R z.2).ne'
    rw [hInv,one_mul,one_smul]
    exact WithLp.toLp_ofLp 2 (E z)
  have hP₀ (t : Icc (0:ℝ) T) : (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => P (t,x) := by
    filter_upwards [hB [] t] with x hx
    rw [hP,congrFun (hAt t) x]
    exact hx
  have hCont : Continuous P := (funext hP).symm ▸ hE
  exact ⟨f,F,hf,hF,hSpatial,hP₀,
    weightedInverseSource_of_closedPhysicalTrace (a := a) (R := R) hT f F S hS hCont.continuousOn hP₀⟩

end ChaplyginBlowup.Acoustic
