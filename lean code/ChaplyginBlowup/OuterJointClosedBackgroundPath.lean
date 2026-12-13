import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.SpatialWeakProduct

/-! Combine the two given paths of the original sound and velocity into
one space-time background without any spatial support restriction. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem exists_joint_closed_background_path {T : ℝ} {hT : 0 < T} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (C : ClosedBackgroundSobolevPath hT c 1) (V : ClosedBackgroundSobolevPath hT v 0) :
    Nonempty (ClosedBackgroundSobolevPath hT (soundPerturbation v c) 0) := by
  let L := energyPairMap.comp (inl ℝ ℝ Space)
  let R := energyPairMap.comp (inr ℝ ℝ Space)
  let A := L.compLpL 2 (volume : Measure Space)
  let B := R.compLpL 2 (volume : Measure Space)
  let join (u : List Space → Trace T (HilbertSpatialL2 ℝ)) (w : List Space → Trace T (HilbertSpatialL2 Space))
      (l : List Space) : Trace T EnergySpace :=
    A.compLeftContinuous ℝ (Icc 0 T) (u l) + B.compLeftContinuous ℝ (Icc 0 T) (w l)
  have spatial (u : List Space → Trace T (HilbertSpatialL2 ℝ)) (w : List Space → Trace T (HilbertSpatialL2 Space))
      (du : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => u l t))
      (dw : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => w l t)) (n : ℕ) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo n (fun l => join u w l t) := by
    intro l e h
    exact ((du n t l e h).compLpL L).add ((dw n t l e h).compLpL R)
  have time (u u' : List Space → Trace T (HilbertSpatialL2 ℝ)) (w w' : List Space → Trace T (HilbertSpatialL2 Space))
      (du : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (u l)) (u' l t) (Icc 0 T) t)
      (dw : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (w l)) (w' l t) (Icc 0 T) t)
      (l : List Space) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT.le (join u w l)) (join u' w' l t) (Icc 0 T) t :=
    (A.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (du l t)).add
      (B.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (dw l t))
  refine ⟨⟨join C.value V.value,join C.rate V.rate,join C.accel V.accel,
    spatial _ _ C.valueSpatial V.valueSpatial,spatial _ _ C.rateSpatial V.rateSpatial,
    spatial _ _ C.accelSpatial V.accelSpatial,time _ _ _ _ C.valueDeriv V.valueDeriv,
    time _ _ _ _ C.rateDeriv V.rateDeriv,?_⟩⟩
  intro t
  filter_upwards [Lp.coeFn_add (A (C.value [] t)) (B (V.value [] t)),L.coeFn_compLpL (C.value [] t),
    R.coeFn_compLpL (V.value [] t),C.represents t,V.represents t] with x plus l r hc hv
  change (A (C.value [] t)+B (V.value [] t)) x = soundPerturbation v c (t,x)-0
  rw [plus]
  change A (C.value [] t) x + B (V.value [] t) x = _
  rw [l,r,hc,hv,sub_zero,sub_zero]
  change energyPairMap (c (t,x)-1,0)+energyPairMap (0,v (t,x)) = energyPairMap (c (t,x)-1,v (t,x))
  rw [← map_add]
  simp

end ChaplyginBlowup.Acoustic
