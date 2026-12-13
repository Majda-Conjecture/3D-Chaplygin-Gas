import ChaplyginBlowup.ClosedSobolevPhysicalTensors
import ChaplyginBlowup.ClosedSobolevTimeLipschitz
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! Closed-time Sobolev qualification of the given physical representative. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff NNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The original field minus its constant far-field state and its two
closed-time derivatives are paths in every spatial Sobolev space. -/
structure ClosedBackgroundSobolevPath {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : SpaceTime → E) (offset : E) where
  value : List Space → Trace T (HilbertSpatialL2 E)
  rate : List Space → Trace T (HilbertSpatialL2 E)
  accel : List Space → Trace T (HilbertSpatialL2 E)
  valueSpatial : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => value l t)
  rateSpatial : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => rate l t)
  accelSpatial : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => accel l t)
  valueDeriv : ∀ l (t : Icc (0:ℝ) T),
    HasDerivWithinAt (traceExtension hT.le (value l)) (rate l t) (Icc 0 T) (t:ℝ)
  rateDeriv : ∀ l (t : Icc (0:ℝ) T),
    HasDerivWithinAt (traceExtension hT.le (rate l)) (accel l t) (Icc 0 T) (t:ℝ)
  represents : ∀ t : Icc (0:ℝ) T, (value [] t : Space → E) =ᵐ[volume] fun x => f (t,x)-offset

/-- Identify the closed-time Sobolev representative and its time derivative
with the given field, including the two end slices. -/
theorem ClosedBackgroundSobolevPath.physical_coefficients {T : ℝ} {hT : 0 < T}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : SpaceTime → E} {offset : E} (P : ClosedBackgroundSobolevPath hT f offset)
    {U : Set SpaceTime} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hSU : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ U) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => f (t,x))) ∧
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) f (t,x))) ∧
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => f (z.1,x)) z.2) S) ∧
    (∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : Icc (0:ℝ) T) x => f (t,x))) ∧
    (∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : Icc (0:ℝ) T) x => directional (1,0) f (t,x))) ∧
    ∃ L K : ℝ≥0,
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖f (t,x)-f (s,x)‖ ≤ L*dist t s) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
        ‖fderiv ℝ (fun y => f (t,y)) x-fderiv ℝ (fun y => f (s,y)) x‖ ≤ K*dist t s) := by
  intro S
  obtain ⟨u,g,hRep,hu,hSlice,hRate,hTens,hWords,hRateWords⟩ :=
    exists_joint_sobolevTimePath_with_spatialTensors hT P.value P.rate P.accel
      P.valueSpatial P.rateSpatial P.accelSpatial P.valueDeriv P.rateDeriv
  have hfc (t : Icc (0:ℝ) T) : Continuous (fun x : Space => f (t,x)) :=
    hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => hSU ⟨t.property,mem_univ x⟩)
  have hsub (t : Icc (0:ℝ) T) : (fun x => u (t,x)) = fun x => f (t,x)-offset :=
    Measure.eq_of_ae_eq ((hRep t).1.symm.trans (P.represents t))
      (hSlice t).1.continuous ((hfc t).sub continuous_const)
  let v (z : SpaceTime) := u z + offset
  have hv : ContDiff ℝ 2 v := hu.add contDiff_const
  have he (t : Icc (0:ℝ) T) : (fun x => v (t,x)) = fun x => f (t,x) :=
    funext fun x => (congrArg (fun y => y+offset) (congrFun (hsub t) x)).trans (sub_add_cancel _ _)
  have heS : EqOn v f S := fun z hz => congrFun (he ⟨z.1,hz.1⟩) z.2
  have hUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hRateS (z : SpaceTime) (hz : z ∈ S) : directional (1,0) f z = g z := by
    have hd := (hf.contDiffAt (hU.mem_nhds (hSU hz))).differentiableAt (by norm_num)
    have hdv := hv.differentiable (by norm_num) z
    have hJac : fderiv ℝ f z = fderiv ℝ v z := by
      rw [← hd.fderivWithin (hUnique z hz),← hdv.fderivWithin (hUnique z hz)]
      exact fderivWithin_congr' heS.symm hz
    rw [← hRate]
    unfold directional
    rw [hJac]
    simp only [v,fderiv_add_const]
  have h₁ (t : Icc (0:ℝ) T) : (fun x => directional (1,0) f (t,x)) = fun x => g (t,x) :=
    funext fun x => hRateS (t,x) ⟨t.property,mem_univ x⟩
  have hval : (fun (t : Icc (0:ℝ) T) x => v (t,x)) = fun (t : Icc (0:ℝ) T) x => f (t,x) := funext he
  have hr : (fun (t : Icc (0:ℝ) T) x => directional (1,0) f (t,x)) = fun (t : Icc (0:ℝ) T) x => g (t,x) := funext h₁
  refine ⟨fun t => by rw [← he t]; exact (hSlice t).1.add contDiff_const,fun t => by rw [h₁ t]; exact (hSlice t).2,?_,?_,?_,?_⟩
  · intro k
    have h := contDiffOn_one_iteratedSpatialMap (f := u) (L := fun y => y+offset) k
      (fun z _ => (hSlice z.1).1.contDiffAt)
      (fun _ _ => (contDiff_id.add contDiff_const).contDiffAt) hTens
    exact h.congr fun z hz => congrArg (fun q : Space → E => iteratedFDeriv ℝ k q z.2)
      (he ⟨z.1,hz.1⟩).symm
  · intro k
    rw [← hval]
    exact (hWords k).add (HasContinuousBoundedSpatialDerivativesTo.const offset)
      (fun t => (hSlice t).1) (fun _ => contDiff_const)
  · rw [hr]
    exact hRateWords
  · obtain ⟨L,K,hL,hK⟩ := exists_closed_time_lipschitz_value_and_fderiv_of_sobolevTimePaths
      hT (fun z => f z-offset) P.value P.rate P.accel P.valueSpatial P.rateSpatial P.accelSpatial
      P.valueDeriv P.rateDeriv (fun t => (hfc t).sub continuous_const) P.represents
    exact ⟨L,K,by simpa only [sub_sub_sub_cancel_right] using hL,by simpa only [fderiv_sub_const] using hK⟩

end ChaplyginBlowup.Acoustic
