import ChaplyginBlowup.ClosedSoundNewtonBackground
import ChaplyginBlowup.ClosedSoundNewtonTrialParity
import ChaplyginBlowup.PhysicalNewtonForceFromFiniteResidual
import ChaplyginBlowup.NewtonTrialGauge
import ChaplyginBlowup.NewtonQuadraticNormalization
import ChaplyginBlowup.ScaledSoundNewtonBall
import ChaplyginBlowup.ScaledSlabSobolevRestrictionInjectivity

/-! Every scheduled trial in the permitted ball supplies a single physical
background and its actual negative residual, with the same strong time
layers used for the Chapter 3 inverse. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 550000 in
set_option maxHeartbeats 28000000 in
theorem exists_closedSoundNewtonTrial_with_force {T freq a R G B₀ γ : ℝ}
    (hT : 0 < T) (hf : 0 < freq) (hG : 1 ≤ G) (hγ : 0 ≤ γ)
    (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (b n : ℕ) (hb : 3 ≤ b)
    (base z : ScaledSoundCorrectionSpace hT.le hf b) :
    let E := ScaledSoundCorrectionSpace hT.le hf b
    let F := Trace T EnergySpace
    let X (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le hf (b+m)
    let P (m : ℕ) : X m →L[ℝ] E :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    let Q (m : ℕ) : ScaledSoundSourceSpace hT.le hf (b+m) →L[ℝ] F :=
      scaledSoundSourceNewtonReadout hT.le hf (b+m)
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    let A := weightedSoundRestLinear hT.le hf b a (zero_lt_one.trans_le hR)
    let B := weightedSoundBilinear hT.le hf ha (zero_lt_one.trans_le hR) b (by omega)
    let u := base+z
    let r := iterationRadius 1 n*G
    let AL : E →L[ℝ] F := angularFourierFactor • A
    let BB : E →L[ℝ] E →L[ℝ] F := angularFourierFactor • B
    W base = soundTraceReflection T (W base) →
    scaledSoundCorrectionConstraint hT.le hf b z = 0 →
    carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (B₀*G)) →
    carlemanOrderNorm r freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
    carlemanOrderNorm r freq Q (AL u+BB u u) ≠ ⊤ →
    ‖u‖ ≤ Real.exp (B₀*G)+1 ∧ carlemanOrderNorm r freq P z ≤ 1 ∧
    ∃ (v : SpaceTime → Space) (c : SpaceTime → ℝ)
      (U V : Fin 3 → List Space → Trace T EnergySpace),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)) ∧
        ContDiff ℝ ∞ (fun x : Space => c (t,x))) ∧
      U 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b u ∧
      (∀ i m t, HasSpatialWeakDerivativesTo m (fun w => U i w t)) ∧
      (∀ i m t, HasSpatialWeakDerivativesTo m (fun w => V i w t)) ∧
      (∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) ∧
      (∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (V i.castSucc w)) (V i.succ w t) (Icc 0 T) t) ∧
      (∀ t : Icc (0:ℝ) T, (U 0 [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) ∧
      (∀ t : Icc (0:ℝ) T, (V 0 [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPerturbation v c (t,x)) ∧
      (∀ t : Icc (0:ℝ) T, (V 1 [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0)) ∧
      (∀ i n, ‖spatialSobolevTraceSize (V i) n‖ ≤
        (2:ℝ)^(2*n)*(2:ℝ)^(4*(n+1)^3)*‖spatialSobolevTraceSize (U i) n‖) ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
      (∀ (t : Icc (0:ℝ) T) x, c (t,-x) = c (t,x) ∧ v (t,-x) = -v (t,x)) ∧
    ∃ (S S₁ : List Space → Trace T EnergySpace) (f : SpaceTime → ℝ) (F : SpaceTime → Space),
      S [] = -(A u+B u u) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t)) ∧
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S w))
        (S₁ w t) (Icc 0 T) t) ∧
      Continuous f ∧ Continuous F ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => f (t,x)) ∧ ContDiff ℝ ∞ (fun x => F (t,x))) ∧
      (∀ (t : Icc (0:ℝ) T) x, (F (t,x),f (t,x)) = -soundResidual v c (t,x)) ∧
      let χ (z : SpaceTime) := conjugatingWeight a R z.2
      let P (z : SpaceTime) := energyPairMap (χ z*f z,χ z • F z)
      let D (w : List Space) := traceToLp hT.le (S w)
      (∀ t : Icc (0:ℝ) T, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => P (t,x)) ∧
      (∀ m, HasTimeL2SpatialWeakDerivativesTo m D) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), D [] t x = P (t,x)) ∧
      AEStronglyMeasurable P ((timeMeasure T).prod (volume : Measure Space)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) := by
  intro E F X P Q W A B u r AL BB hReflect hConstraint hBase hBall hResidual
  have hP (m : ℕ) : Function.Injective (P m) :=
    lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT hf 2 (Nat.le_add_right b m)
  have hGauge := @carlemanOrderNorm_trial_of_scheduled_ball E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) X
    (fun m => inferInstanceAs (NormedAddCommGroup (X m))) (fun m => inferInstanceAs (NormedSpace ℝ (X m)))
    freq G B₀ γ hf hG hγ P hP n base z hBase hBall
  have hBaseNorm : ‖base‖ ≤ Real.exp (B₀*G) :=
    norm_scaledSoundCorrection_le_of_carlemanOrderNorm hT.le hf b base hBase
  have hzNorm : ‖z‖ ≤ Real.exp (-γ*G) :=
    norm_scaledSoundCorrection_le_of_carlemanOrderNorm hT.le hf b z hBall
  have hγ₀ : Real.exp (-γ*G) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (zero_le_one.trans hG))
  have huNorm : ‖u‖ ≤ Real.exp (B₀*G)+1 :=
    (norm_add_le base z).trans (add_le_add hBaseNorm (hzNorm.trans hγ₀))
  refine ⟨huNorm,hGauge.1,?_⟩
  obtain ⟨v,c,U,V,hv,hc,hSlices,hU₀,hU,hV,hUt,hVt,hURep,hVRep,hRate,hLoss,hPc,hPv⟩ :=
    exists_closedSoundNewtonBackground_of_finiteCarlemanNorm (radius := r) hT hf ha hUpper hR b u hGauge.2.2
  have hTrial (t : Icc (0:ℝ) T) : (W u t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x) := by
    have h := hURep t
    rw [hU₀] at h
    exact h
  have hParity := closedSoundNewtonTrial_even_odd (a := a) (R := R) hT.le hf b base z v c
    hConstraint hReflect (fun t => (hSlices t).1.continuous) (fun t => (hSlices t).2.continuous) hTrial
  have hN : AL u+BB u u = angularFourierFactor • (A u+B u u) :=
    @scaledQuadraticResidual_eq E F
      (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
      (inferInstanceAs (NormedAddCommGroup F)) (inferInstanceAs (NormedSpace ℝ F))
      angularFourierFactor A B u
  have hFinite : carlemanOrderNorm r freq Q (angularFourierFactor • (A u+B u u)) ≠ ⊤ :=
    fun hTop => hResidual ((congrArg (carlemanOrderNorm r freq Q) hN).trans hTop)
  have hForce := exists_physicalNewtonForce_of_finiteResidual (a := a) (R := R) (radius := r)
    hT hf ha (zero_lt_one.trans_le hR) b hb u v c hv hc
    (fun t => (hSlices t).1) (fun t => (hSlices t).2) hTrial hFinite
  exact ⟨v,c,U,V,hv,hc,hSlices,hU₀,hU,hV,hUt,hVt,hURep,hVRep,hRate,hLoss,hPc,hPv,hParity,hForce⟩

end ChaplyginBlowup.Acoustic
