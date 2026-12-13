import ChaplyginBlowup.FirstPacketExactEnthalpyFromPrepared
import ChaplyginBlowup.FirstPacketExactStateFlowAtRadius
import ChaplyginBlowup.ManuscriptExactStateCurvature
import ChaplyginBlowup.SoundEnthalpyPhysicalHessianReadout

/-! The exact first Newton state as a curvature background. The smooth
representatives agree with the selected solution at both time faces, and
one upper bound works on every shorter time window. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Physical density Hessian and raw and effective Jacobi curvature for
one representative pair, with the mass residual and time margin on each
shorter window of the same solution. -/
def ExactPhysicalPacketCurvature (T absolute timeBudget : ℝ) (f : Flow) : Prop :=
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  ∃ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (upper : ℝ),
    let ρ (w : SpaceTime) := (c w)⁻¹
    ContDiff ℝ 2 c ∧ ContDiff ℝ 2 v ∧ ContDiffOn ℝ ∞ c S ∧ ContDiffOn ℝ ∞ v S ∧
    (∀ (t : Icc (0:ℝ) T) x, c (t,x) = (f.ρ t x)⁻¹ ∧ v (t,x) = f.v t x) ∧
    EqOn (relativeMassResidual ρ v) 0 S ∧ EqOn (momentumResidual ρ v) 0 S ∧
    EqOn (velocityJacobian (momentumResidual ρ v)) 0 S ∧
    0 ≤ upper ∧ upper*T^2/Real.pi^2 ≤ timeBudget ∧
    (∀ U : ℝ, 0 ≤ U → U ≤ T →
      ManuscriptNewtonTrialLowGeometry.massIntegral U c v = 0 ∧
      1-timeBudget ≤ 1-(upper*U^2/Real.pi^2)*Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral U c v)) ∧
    ∀ (t : Icc (0:ℝ) T) x,
      let H := fderiv ℝ (gradient (fun y : Space => (1-((f.ρ t y)⁻¹)^2)/2)) x
      jacobiCurvature ρ v (t,x) = H ∧ effectiveJacobiCurvature ρ v (t,x) = H ∧
      ‖H‖ ≤ absolute ∧ ∀ e : Space, ⟪H e,e⟫_ℝ ≤ upper*‖e‖^2

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 9500 in
set_option maxHeartbeats 18000000 in
theorem FirstPacketExactStateFlowAtRadius.physical_curvature_of_enthalpy
    {T freq R : ℝ} {hT : 0 < T} {hf : 1 ≤ freq} {hR : 1 ≤ R}
    {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ} {Z : SpaceTime → SoundState} {f : Flow}
    {Cinv κ₀ Qmax ε C Bphys γ Cq Dq absolute timeBudget : ℝ}
    (data : FirstPacketExactStateFlowAtRadius hT hf hR q bLin b hb N Z f Cinv κ₀ Qmax ε C Bphys γ Cq Dq)
    (bounds : ExactPacketEnthalpyBounds T absolute timeBudget f) :
    ExactPhysicalPacketCurvature T absolute timeBudget f := by
  obtain ⟨_slices,_base,_baseTrace,_reflect,_finite,_joint,_trial,_z,u,_U,_ζ,identity,solves,
    _initial,_decay,_regularity,_parity,_range,_six,_gap,_history,_gate,_price,_accuracy,_constraint,
    _trace,smooth,_time,_diff,_jet,_weak,_sob,_point,c,v,Bg,g,_Φ,hc,hv,_velocitySmooth,_Pc,_Pv,
    agrees,_maps⟩ := data
  have field (t : Icc (0:ℝ) T) (x : Space) : c (t,x) = (f.ρ t x)⁻¹ ∧ v (t,x) = f.v t x := by
    rw [identity]
    change c (t,x) = (((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹)⁻¹ ∧ v (t,x) = (u (projIcc 0 T hT.le (t:ℝ)) x).snd
    rw [projIcc_of_mem hT.le t.property,inv_inv]
    exact agrees t x
  obtain ⟨smoothC,smoothV⟩ := closedSoundState_contDiffOn_of_physicalPair hT u smooth agrees
  obtain ⟨_density,_sound,mass,mom,dmom,raw,effective,_oldBounds⟩ :=
    g.exactState_curvature_and_margin solves (by norm_num) hc hv field
  obtain ⟨upper,hu,paid,slices⟩ := bounds
  refine ⟨c,v,upper,hc,hv,smoothC,smoothV,field,mass,mom,dmom,hu,paid,?_,?_⟩
  · intro U hU hUT
    have times : Icc (0:ℝ) U ⊆ Icc 0 T := Icc_subset_Icc_right hUT
    have sub := Set.prod_mono times (Subset.rfl : (univ : Set Space) ⊆ univ)
    have massU := (exactClosedBackground_massCaps_zero hU (mass.mono sub)).2
    have paidU := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hUT 2) hu)
      (sq_nonneg Real.pi)).trans paid
    exact ⟨massU,by rw [massU,Real.exp_zero,mul_one]; linarith only [paidU]⟩
  · intro t x H
    have member : ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) := ⟨t.property,mem_univ _⟩
    have same := velocityJacobian_spatialGradient_enthalpy_of_slice_representative
      (c := fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (representative := c) (t:ℝ) x
      (fun _ => (hc.differentiable (by norm_num)).differentiableAt) (fun y => (field t y).1)
    exact ⟨(raw member).trans same,(effective member).trans same,slices t x⟩

end ChaplyginBlowup.Seed
