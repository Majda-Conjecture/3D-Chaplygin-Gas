import ChaplyginBlowup.ScaledSoundCorrectionFiniteCarleman
import ChaplyginBlowup.UnweightedSoundTimeLayers
import ChaplyginBlowup.ClosedSobolevSpaceTimeExtensionWithWords
import ChaplyginBlowup.ClosedSoundBackgroundFromNewtonLayers

/-! The actual trial state produces one closed-time physical background
with the same weighted value and the Sobolev paths used by Chapter 3. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff BoundedContinuousFunction ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newton

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 17500000 in
theorem exists_closedSoundNewtonBackground_of_finiteCarlemanNorm
    {T freq a R radius : ℝ} (hT : 0 < T) (hf : 0 < freq)
    (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (b : ℕ)
    (u : ScaledSoundCorrectionSpace hT.le hf b) :
    let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le hf (b+m) →L[ℝ] ScaledSoundCorrectionSpace hT.le hf b :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    carlemanOrderNorm radius freq P u ≠ ⊤ →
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
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) := by
  intro P hFinite
  obtain ⟨U,hBase,hU,hUt⟩ :=
    exists_allOrderTimeLayers_of_finiteCorrectionCarlemanNorm (radius := radius) hT hf b u hFinite
  obtain ⟨V,hV,hV₀,hVt,hLoss⟩ := exists_unweightedSoundTimeLayers hT.le ha hUpper hR 2 U hU hUt
  obtain ⟨F,G,_,hRep,hTDer,hSlice,hSmooth,_⟩ :=
    exists_joint_contDiffTwo_extension_with_spatialWords_of_sobolevTimePaths (E := AcousticFibre)
      hT (V 0) (V 1) (V 2) (hV 0) (hV 1) (hV 2) (hVt 0) (hVt 1)
  let Z (z : SpaceTime) := F [] z.1 z.2
  let v (z : SpaceTime) := (Z z).snd
  let c (z : SpaceTime) := (Z z).fst+1
  have hEq : soundPerturbation v c = Z := by
    funext z
    change energyPairMap ((Z z).fst+1-1,(Z z).snd) = Z z
    rw [add_sub_cancel_right]
    exact WithLp.toLp_ofLp 2 (Z z)
  have hZ : ContDiff ℝ 2 Z := hSmooth []
  have hv : ContDiff ℝ 2 v := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp hZ
  have hc : ContDiff ℝ 2 c := ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp hZ).add contDiff_const
  have hSpatial (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) ∧
      ContDiff ℝ ∞ (fun x : Space => c (t,x)) := by
    have h := (hSlice [] t).1
    exact ⟨(WithLp.sndL 2 ℝ ℝ Space).contDiff.comp h,
      ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp h).add contDiff_const⟩
  have hVRead (t : Icc (0:ℝ) T) : (V 0 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPerturbation v c (t,x) := by
    rw [hEq]
    exact (hRep [] t).1
  have hURead (t : Icc (0:ℝ) T) : (U 0 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x) := by
    filter_upwards [hVRead t,hV₀ 0 t] with x hZx hVx
    have h := congrArg (fun p : AcousticFibre => conjugatingWeight a R x • p) (hVx.symm.trans hZx)
    simpa only [smul_smul,mul_inv_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul] using h
  have hRate (t : Icc (0:ℝ) T) : (V 1 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0) := by
    rw [hEq]
    filter_upwards [(hRep [] t).2.1] with x hx
    let ev : (Space →ᵇ AcousticFibre) →L[ℝ] AcousticFibre := BoundedContinuousFunction.evalCLM ℝ x
    have hPath : HasDerivAt (fun s : ℝ => (s,x)) ((1,0):SpaceTime) t :=
      (hasDerivAt_id (t:ℝ)).prodMk (hasDerivAt_const (t:ℝ) x)
    have hLeft := ev.hasFDerivAt.comp_hasDerivAt (t:ℝ) (hTDer [] t).1
    have hRight := ((hZ.differentiable (by norm_num) (t,x)).hasFDerivAt).comp_hasDerivAt (t:ℝ) hPath
    exact hx.trans (hLeft.unique hRight)
  exact ⟨v,c,U,V,hv,hc,hSpatial,hBase,hU,hV,hUt,hVt,hURead,hVRead,hRate,hLoss,
    exists_closedBackgroundSobolevPaths_of_soundTimeLayers hT v c V hV hVt hVRead⟩

end ChaplyginBlowup.Acoustic
