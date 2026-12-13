import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.SoundTimeLayersFibreMap

/-! The current Newton background determines the two original
closed-time Sobolev paths required by the physical right inverse. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 9500000 in
theorem exists_closedBackgroundSobolevPaths_of_soundTimeLayers
    {T : ℝ} (hT : 0 < T) (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i n t, HasSpatialWeakDerivativesTo n (fun w => U i w t))
    (hTime : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
    (hBase : ∀ t : Icc (0:ℝ) T, (U 0 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPerturbation v c (t,x)) :
    Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) := by
  let p := WithLp.fstL 2 ℝ ℝ Space
  let q := WithLp.sndL 2 ℝ ℝ Space
  obtain ⟨C,hC,hCt,hC₀⟩ := exists_soundTimeLayers_fibreMap hT.le 2 p U hU hTime
  obtain ⟨V,hV,hVt,hV₀⟩ := exists_soundTimeLayers_fibreMap hT.le 2 q U hU hTime
  refine ⟨⟨⟨C 0,C 1,C 2,hC 0,hC 1,hC 2,hCt 0,hCt 1,?_⟩⟩,
    ⟨⟨V 0,V 1,V 2,hV 0,hV 1,hV 2,hVt 0,hVt 1,?_⟩⟩⟩
  · intro t
    filter_upwards [hC₀ 0 [] t,hBase t] with x hx hEq
    change U 0 [] t x = soundPerturbation v c (t,x) at hEq
    rw [hx,hEq]
    rfl
  · intro t
    filter_upwards [hV₀ 0 [] t,hBase t] with x hx hEq
    change U 0 [] t x = soundPerturbation v c (t,x) at hEq
    rw [hx,hEq,sub_zero]
    rfl

end ChaplyginBlowup.Acoustic
