import ChaplyginBlowup.ScaledSoundCorrectionConstraint
import ChaplyginBlowup.ScaledSlabSobolevBaseTrace
import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticWeightedForces

/-! The closed correction constraint gives the initial sound and
reflection conditions for the same continuous physical representative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5000000 in
theorem physicalSoundRepresentative_reflection {T a R : ℝ}
    (W : Trace T EnergySpace) (hParity : W = soundTraceReflection T W)
    (u : Icc (0:ℝ) T → Space → AcousticFibre) (hu : ∀ t, Continuous (u t))
    (hV : ∀ t, (W t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • u t x) :
    ∀ (t : Icc (0:ℝ) T) x, u t x = soundFibreReflection (u t (-x)) := by
  let χ := conjugatingWeight a R
  have hχ : Continuous χ := (conjugatingWeight_contDiff a R).continuous
  intro t x
  have hNeg : (fun y : Space => W t (-y)) =ᵐ[volume] fun y => χ (-y) • u t (-y) :=
    (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae_eq_comp (hV t)
  have hSym := soundTraceReflection_ae W t
  rw [← hParity] at hSym
  have hEq : (fun y => χ y • u t y) =ᵐ[volume]
      fun y => χ y • soundFibreReflection (u t (-y)) := by
    filter_upwards [hV t,hSym,hNeg] with y hy hs hn
    change W t y = soundFibreReflection (W t (-y)) at hs
    change W t (-y) = χ (-y) • u t (-y) at hn
    have he : χ (-y) = χ y := by simp [χ,conjugatingWeight,norm_neg]
    rw [← hy,hs,hn,he,map_smul]
  have hRight : Continuous (fun y => χ y • soundFibreReflection (u t (-y))) :=
    hχ.smul (soundFibreReflection.continuous.comp ((hu t).comp continuous_neg))
  have hAt := congrFun (Measure.eq_of_ae_eq hEq (hχ.smul (hu t)) hRight) x
  have hC := congrArg (fun z : AcousticFibre => (χ x)⁻¹ • z) hAt
  have hχ₀ : χ x ≠ 0 := (conjugatingWeight_pos a R x).ne'
  simpa only [smul_smul,inv_mul_cancel₀ hχ₀,one_smul] using hC


set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 13000000 in
theorem physicalSoundCorrection_constraints
    {T freq a R : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ)
    (U : ScaledSoundCorrectionSpace hT hf b)
    (hZero : scaledSoundCorrectionConstraint hT hf b U = 0)
    (u : Icc (0:ℝ) T → Space → AcousticFibre) (hu : ∀ t, Continuous (u t))
    (hRep : ∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b U t : Space → AcousticFibre)
      =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) :
    (∀ x, (u (leftEndpoint hT) x).fst = 0) ∧
    ∀ (t : Icc (0:ℝ) T) x, u t x = soundFibreReflection (u t (-x)) := by
  let W := scaledSoundCorrectionBaseTrace hT hf b U
  let χ := conjugatingWeight a R
  let t₀ := leftEndpoint hT
  have hχ : Continuous χ := (conjugatingWeight_contDiff a R).continuous
  obtain ⟨hParity,hInit⟩ := (scaledSoundCorrectionConstraint_eq_zero_iff hT hf b U).mp hZero
  have hV (t : Icc (0:ℝ) T) : (W t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • u t x := by
    change (scaledSoundCorrectionBaseTrace hT hf b U t : Space → AcousticFibre) =ᵐ[volume] _
    rw [scaledSoundCorrectionBaseTrace_value,← scaledSlabSobolevBaseTrace_apply]
    exact hRep t
  constructor
  · intro x
    have hInit' : acousticScalarL2 (W t₀) = 0 := by
      change acousticScalarL2 (scaledSoundCorrectionBaseTrace hT hf b U (leftEndpoint hT)) = 0
      rw [scaledSoundCorrectionBaseTrace_value]
      exact hInit
    have hAe := acousticScalarL2_ae (W t₀)
    rw [hInit'] at hAe
    have h : (fun _ : Space => (0:ℝ)) =ᵐ[volume]
        fun y => χ y * (u t₀ y).fst := by
      filter_upwards [hAe,hV t₀,Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure Space))]
        with y hy hU h0
      change (0 : HilbertSpatialL2 ℝ) y = 0 at h0
      rw [show (0:ℝ) = (0 : HilbertSpatialL2 ℝ) y from h0.symm,hy,hU]
      rfl
    have hCont : Continuous (fun y => χ y * (u t₀ y).fst) :=
      hχ.mul ((WithLp.fstL 2 ℝ ℝ Space).continuous.comp (hu t₀))
    have hp := (congrFun (Measure.eq_of_ae_eq h continuous_const hCont) x).symm
    exact (mul_eq_zero.mp hp).resolve_left (conjugatingWeight_pos a R x).ne'
  · exact physicalSoundRepresentative_reflection W hParity u hu hV

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 10000000 in
theorem physicalSoundUpdate_constraints
    {T freq a R : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ)
    (base z : ScaledSoundCorrectionSpace hT hf b)
    (hZero : scaledSoundCorrectionConstraint hT hf b z = 0)
    (u₀ u : Icc (0:ℝ) T → Space → AcousticFibre)
    (hu₀ : ∀ t, Continuous (u₀ t)) (hu : ∀ t, Continuous (u t)) :
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b
    let χ := conjugatingWeight a R
    W base = soundTraceReflection T (W base) →
    (∀ t, (W base t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • u₀ t x) →
    (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • u t x) →
    (∀ x, (u (leftEndpoint hT) x).fst = (u₀ (leftEndpoint hT) x).fst) ∧
    ∀ (t : Icc (0:ℝ) T) x, u t x = soundFibreReflection (u t (-x)) := by
  intro W χ hBase hRep₀ hRep
  have hAdd : W (base+z) = W base+W z := W.map_add base z
  have hSub (t : Icc (0:ℝ) T) : W z t = W (base+z) t-W base t := by
    rw [hAdd,ContinuousMap.add_apply]
    simp
  have hDiff (t : Icc (0:ℝ) T) : (W z t : Space → AcousticFibre) =ᵐ[volume]
      fun x => χ x • (u t x-u₀ t x) := by
    rw [hSub t]
    filter_upwards [Lp.coeFn_sub (W (base+z) t) (W base t),hRep t,hRep₀ t] with x hx hux hux₀
    change (W (base+z) t-W base t : EnergySpace) x = W (base+z) t x-W base t x at hx
    change (W (base+z) t-W base t : EnergySpace) x = _
    change W (base+z) t x = _ at hux
    change W base t x = _ at hux₀
    rw [hx,hux,hux₀,smul_sub]
  have hInit (x : Space) : (u (leftEndpoint hT) x).fst-(u₀ (leftEndpoint hT) x).fst = 0 :=
    (physicalSoundCorrection_constraints hT hf b z hZero (fun t x => u t x-u₀ t x)
      (fun t => (hu t).sub (hu₀ t)) hDiff).1 x
  have hz : W z = soundTraceReflection T (W z) := ((scaledSoundCorrectionConstraint_eq_zero_iff hT hf b z).mp hZero).1
  have hSum : W (base+z) = soundTraceReflection T (W (base+z)) := calc
    _ = W base+W z := hAdd
    _ = soundTraceReflection T (W base)+soundTraceReflection T (W z) := congrArg₂ (· + ·) hBase hz
    _ = _ := ((soundTraceReflection T).map_add _ _).symm.trans (congrArg (soundTraceReflection T) hAdd.symm)
  constructor
  · exact fun x => sub_eq_zero.mp (hInit x)
  · exact physicalSoundRepresentative_reflection (W (base+z)) hSum u hu hRep

end ChaplyginBlowup.Acoustic
