import ChaplyginBlowup.ClosedSobolevSpaceTimeExtension
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.ClosedSpatialJetComposition

/-! The actual spatial tensors and first time rates of the closed
Sobolev representative give the qualifications used by the particle
flow and its material coefficients. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem contDiffOn_spatialTensors_of_actual_words
    {S : Set SpaceTime} {f : SpaceTime → E} (A : List Space → SpaceTime → E)
    (hSlice : ∀ t, ContDiff ℝ ∞ (fun x => f (t,x)))
    (hA : ∀ l, ContDiffOn ℝ 1 (A l) S)
    (hWord : ∀ (l : List Space) (z : SpaceTime), z ∈ S →
      A l z = orderedDerivative l (fun x => f (z.1,x)) z.2) (m : ℕ) :
    ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ m (fun x => f (z.1,x)) z.2) S := by
  let R (w : Fin m → Fin 3) :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap
      (fun i => (EuclideanSpace.proj (w i) : Space →L[ℝ] ℝ))
  let L (w : Fin m → Fin 3) :=
    ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => Space) E (R w)
  have hSum : ContDiffOn ℝ 1 (fun z : SpaceTime =>
      ∑ w : Fin m → Fin 3, L w (A ((List.ofFn w).map axis) z)) S := by
    exact ContDiffOn.sum fun w _ => (L w).contDiff.comp_contDiffOn (hA ((List.ofFn w).map axis))
  apply hSum.congr
  intro z hz
  apply ContinuousMultilinearMap.ext
  intro u
  rw [tensor_apply_sum_coordinateWord]
  simp only [_root_.sum_apply, L, R, ContinuousMultilinearMap.smulRightL_apply,
    ContinuousMultilinearMap.smulRight_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [iteratedFDeriv_apply_coordinateWord m w (hSlice z.1),hWord _ z hz]
  rfl

set_option maxHeartbeats 14000000 in
/-- The same `C²_t H^k_x` path yields actual C¹ space tensors on the
closed cylinder. Both the background and its true time derivative have
continuous bounded spatial words of every fixed order. -/
theorem exists_joint_sobolevTimePath_with_spatialTensors {T : ℝ} (hT : 0 < T)
    (U V W : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t))
    (hW : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ)) :
    ∃ f g : SpaceTime → E,
      (∀ t : Icc (0:ℝ) T, (U [] t : Space → E) =ᵐ[volume] (fun x => f (t,x)) ∧
        (V [] t : Space → E) =ᵐ[volume] (fun x => g (t,x))) ∧
      ContDiff ℝ 2 f ∧ (∀ t : ℝ, ContDiff ℝ ∞ (fun x => f (t,x)) ∧
        ContDiff ℝ ∞ (fun x => g (t,x))) ∧
      directional (1,0) f = g ∧
      (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => f (z.1,x)) z.2)
        (Icc 0 T ×ˢ (univ : Set Space))) ∧
      (∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : Icc (0:ℝ) T) x => f (t,x))) ∧
      ∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : Icc (0:ℝ) T) x => g (t,x)) := by
  obtain ⟨F,G,H,hRep,hRate,hSlice,hJoint⟩ :=
    exists_joint_contDiffTwo_extension_of_sobolevTimePaths hT U V W hU hV hW hUV hVW
  let f (z : SpaceTime) := F [] z.1 z.2
  let g (z : SpaceTime) := G [] z.1 z.2
  have hFT (t : ℝ) (x : Space) : HasDerivAt (fun s => f (s,x)) (g (t,x)) t := by
    let ev : (Space →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
    exact ev.hasFDerivAt.comp_hasDerivAt t (hRate [] t).1
  have hG : directional (1,0) f = g := by
    funext z
    obtain ⟨t,x⟩ := z
    exact (slice_derivative ((hJoint []).differentiable (by norm_num) (t,x))).unique (hFT t x)
  have hWord (l : List Space) (t : Icc (0:ℝ) T) :
      (F l t : Space → E) = orderedDerivative l (fun x => f (t,x)) := by
    have hUactual (l : List Space) :
        (U l t : Space → E) =ᵐ[volume] orderedDerivative l (fun x => f (t,x)) := by
      induction l with
      | nil => exact (hRep [] t).1
      | cons e l ih =>
        have hSmooth := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l
          (hSlice [] t).1.contDiffOn)
        exact (hU (l.length+1) t l e (Nat.lt_succ_self l.length)).ae_eq_fderiv_of_contDiff hSmooth ih
    have hSmooth := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hSlice [] t).1.contDiffOn)
    exact Measure.eq_of_ae_eq ((hRep l t).1.symm.trans (hUactual l)) (F l t).continuous hSmooth.continuous
  refine ⟨f,g,fun t => ⟨(hRep [] t).1,(hRep [] t).2.1⟩,hJoint [],hSlice [],hG,?_,?_,?_⟩
  · intro k
    exact contDiffOn_spatialTensors_of_actual_words (fun l z => F l z.1 z.2) (fun t => (hSlice [] t).1)
      (fun l => ((hJoint l).of_le (by norm_num)).contDiffOn)
      (fun l z hz => congrFun (hWord l ⟨z.1,hz.1⟩) z.2) k
  · intro k
    exact hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl U (fun t x => f (t,x))
      (fun t => (hSlice [] t).1) (hU (k+2)) (fun t => (hRep [] t).1)
  · intro k
    exact hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl V (fun t x => g (t,x))
      (fun t => (hSlice [] t).2) (hV (k+2)) (fun t => (hRep [] t).2.1)

namespace Acoustic

set_option maxHeartbeats 14000000 in
/-- A single positive-neighborhood representative supplies the physical
sound speed and velocity, their true first time rates, and the closed
spatial tensors needed by the original particle flow. -/
theorem exists_positive_slab_background_with_physical_tensors_of_timePaths
    {T : ℝ} (hT : 0 < T) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (U V W : List Space → Trace T EnergySpace)
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (hV : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t))
    (hW : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ))
    (hc : ∀ t : Icc (0:ℝ) T, Continuous (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, Continuous (fun x => v (t,x)))
    (hRep : ∀ t : Icc (0:ℝ) T, (U [] t : Space → WithLp 2 (ℝ × Space)) =ᵐ[volume] fun x =>
      energyPairMap (c (t,x)-1,v (t,x)))
    (hPositive : ∀ (t : Icc (0:ℝ) T) x, 0 < c (t,x)) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    ∃ (c' : SpaceTime → ℝ) (v' : SpaceTime → Space) (O : Set SpaceTime),
      ContDiff ℝ 2 c' ∧ ContDiff ℝ 2 v' ∧ IsOpen O ∧ S ⊆ O ∧
      (∀ z ∈ O, 0 < c' z) ∧ EqOn c' c S ∧ EqOn v' v S ∧
      (∀ t : ℝ, ContDiff ℝ ∞ (fun x => c' (t,x)) ∧ ContDiff ℝ ∞ (fun x => v' (t,x))) ∧
      (∀ t : ℝ, ContDiff ℝ ∞ (fun x => directional (1,0) c' (t,x)) ∧
        ContDiff ℝ ∞ (fun x => directional (1,0) v' (t,x))) ∧
      (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => c' (z.1,x)) z.2) S ∧
        ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v' (z.1,x)) z.2) S) ∧
      ∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : Icc (0:ℝ) T) x => v' (t,x)) ∧
        HasContinuousBoundedSpatialDerivativesTo k (fun (t : Icc (0:ℝ) T) x => directional (1,0) v' (t,x)) := by
  intro S
  obtain ⟨f,g,hFG,hF,hSlice,hRate,hTens,hFB,hGB⟩ :=
    exists_joint_sobolevTimePath_with_spatialTensors hT U V W hU hV hW hUV hVW
  let p := WithLp.fstL 2 ℝ ℝ Space
  let q := WithLp.sndL 2 ℝ ℝ Space
  let c' (z : SpaceTime) := p (f z)+1
  let v' (z : SpaceTime) := q (f z)
  let Φ (y : WithLp 2 (ℝ × Space)) := p y+1
  have hΦ : ContDiff ℝ ∞ Φ := p.contDiff.add contDiff_const
  have hc' : ContDiff ℝ 2 c' := (p.contDiff.comp hF).add contDiff_const
  have hv' : ContDiff ℝ 2 v' := q.contDiff.comp hF
  have hId (t : Icc (0:ℝ) T) (x : Space) : f (t,x) = energyPairMap (c (t,x)-1,v (t,x)) := by
    have he := (hFG t).1.symm.trans (hRep t)
    have hR : Continuous (fun x => energyPairMap (c (t,x)-1,v (t,x))) :=
      energyPairMap.continuous.comp (((hc t).sub continuous_const).prodMk (hv t))
    exact congrFun (Measure.eq_of_ae_eq he (hSlice t).1.continuous hR) x
  have hcEq : EqOn c' c S := by
    intro z hz
    rw [show c' z = p (f z)+1 from rfl,hId ⟨z.1,hz.1⟩ z.2]
    change c z-1+1 = c z
    exact sub_add_cancel _ _
  have hvEq : EqOn v' v S := by
    intro z hz
    rw [show v' z = q (f z) from rfl,hId ⟨z.1,hz.1⟩ z.2]
    rfl
  have hRateC : directional (1,0) c' = fun z => p (g z) := by
    funext z
    obtain ⟨t,x⟩ := z
    have h := slice_derivative (hF.differentiable (by norm_num) (t,x))
    change HasDerivAt (fun s => f (s,x)) (directional (1,0) f (t,x)) t at h
    rw [hRate] at h
    have hj : HasDerivAt (fun s => c' (s,x)) (p (g (t,x))) t :=
      HasDerivAt.add_const 1 (p.hasFDerivAt.comp_hasDerivAt t h)
    exact (slice_derivative (hc'.differentiable (by norm_num) (t,x))).unique hj
  have hRateV : directional (1,0) v' = fun z => q (g z) := by
    funext z
    rw [show v' = q ∘ f from rfl,directional_map q (1,0)
      (hF.differentiable (by norm_num) z),hRate]
  refine ⟨c',v',c' ⁻¹' Ioi 0,hc',hv',isOpen_Ioi.preimage hc'.continuous,?_,fun _ hz => hz,
    hcEq,hvEq,?_,?_,?_,?_⟩
  · intro z hz
    show 0 < c' z
    rw [hcEq hz]
    exact hPositive ⟨z.1,hz.1⟩ z.2
  · intro t
    exact ⟨hΦ.comp (hSlice t).1,q.contDiff.comp (hSlice t).1⟩
  · intro t
    rw [hRateC,hRateV]
    exact ⟨p.contDiff.comp (hSlice t).2,q.contDiff.comp (hSlice t).2⟩
  · intro k
    refine ⟨?_,?_⟩
    · exact contDiffOn_one_iteratedSpatialMap (f := f) (L := Φ) k
        (fun z _ => (hSlice z.1).1.contDiffAt) (fun _ _ => hΦ.contDiffAt) hTens
    · exact contDiffOn_one_iteratedSpatialMap (f := f) (L := q) k
        (fun z _ => (hSlice z.1).1.contDiffAt) (fun _ _ => q.contDiff.contDiffAt) hTens
  · intro k
    exact ⟨(hFB k).map q (fun t => (hSlice t).1),
      hRateV.symm ▸ (hGB k).map q (fun t => (hSlice t).2)⟩

end Acoustic

end ChaplyginBlowup
