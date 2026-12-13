import ChaplyginBlowup.ActualThirdPacketForwardGeometry
import ChaplyginBlowup.OuterCorrectedSlowVelocityGradient

/-! The center shear of an actual positive Newton step transports the previous
packet's frame onto the new closed window. The same window, the measured
curvature of its predecessor and the full coupling history give the forward
geometry for the following packet. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace EulerPacketNormalizedPrimary EulerPacketMovingFrame
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option maxHeartbeats 8500000 in
/-- Renew the moving frame using the parent's material coordinates and the
rank-one shear read from the Newton solution, including both end times. -/
theorem IsOuterPacketForwardGeometry.next_window_frame_from_physical_shear
    {μ z R Bflow Cnext Bprev cost : ℝ} {j k : ℕ}
    {first : ExactOuterLayer μ z (j+1)} {next : ExactOuterLayer μ z (j+2)}
    {Φ Φnew : ℝ → Space ≃ₜ Space} {u : Space → ℝ → Space}
    {D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (j+1))))}
    {F F₁ W W₁ : ℝ → ℝ} (geometry : IsOuterPacketForwardGeometry first Φ u D F F₁ W W₁)
    (particles : OuterCenterParticleFlow μ first.nextPacketStop first.flow Φ)
    (hμ : 0 < μ) (step : ExactOuterLayerUpdate k Bprev cost first next)
    (window : OuterParentOnNextWindow next first.nextPacketStop R Bflow Cnext Φnew) :
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*first.target,0)
      (EulerPacketCrossProduct.cross first.normal first.amplitudeDirection)
    let normal (t : ℝ) := (velocityJacobian (fun w : SpaceTime => (Φ w.1).symm w.2) (t,0)).adjoint m₀
    let amp (t : ℝ) := u 0 (μ*t)
    let height (t : ℝ) := D.amplitude*(‖normal t‖*‖amp t‖)/Real.exp (-8*outerFastScale z (j+1))
    next.normal = unit (normal next.target) → next.amplitudeDirection = unit (amp next.target) →
    ∀ E : Icc (0:ℝ) first.nextPacketStop → Space →L[ℝ] Space,
      (∀ s, ‖E s‖ ≤ (outerLayerFrequency z (j+1))^(-(1/4):ℝ) ∧
        spatialMatrixFrobeniusNorm (E s) ≤ (outerLayerFrequency z (j+1))^(-(1/4):ℝ) ∧
        μ⁻¹ • fderiv ℝ (next.flow.v s) 0 = μ⁻¹ • fderiv ℝ (first.flow.v s) 0 +
          height s • (innerSL ℝ (unit (normal s))).smulRight (unit (amp s)) + E s) →
      OuterPreviousFrameOnClosedWindow first next := by
  intro _ normal amp _ pNext qNext E shear
  unfold OuterPreviousFrameOnClosedWindow
  intro L J B B₁
  let U := first.nextPacketStop
  let I := Icc (0:ℝ) U
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*first.target,0)
    (EulerPacketCrossProduct.cross first.normal first.amplitudeDirection)
  let m (s : I) := (velocityJacobian (fun w : SpaceTime => (Φ w.1).symm w.2) (s,0)).adjoint m₀
  let A := outerShearSize z (j+2)
  let ν := Real.exp (-8*outerFastScale z (j+1))
  let p (τ : ℝ) := unit (D.r D.center τ)
  let q (τ : ℝ) := unit (D.w D.center τ)
  let h := primaryShear (A/D.targetSize) (D.r D.center) (D.w D.center)
  have hU : 0 < U := window.target_pos.trans (window.advance.trans (window.target_before_stop.trans window.stop_inside))
  have hL : 0 ≤ L := (mul_pos hμ window.target_pos).le
  have Sstop := mul_le_mul_of_nonneg_left window.stop_inside.le hμ.le
  have sub : J ⊆ Icc (0:ℝ) (μ*U) := Icc_subset_Icc hL Sstop
  have targetEq : D.targetTime = L := geometry.target.trans (congrArg (μ*·) step.nextTarget.symm)
  have interval : J ⊆ Icc D.targetTime (D.time D.H) := by rw [targetEq,geometry.stop]; exact Icc_subset_Icc_right Sstop
  have read := particles.center_on_slow_clock hμ hU m₀
  have physical (s : I) : D.M D.center (μ*s) = B (μ*s) ∧
      D.r D.center (μ*s) = m s ∧ D.w D.center (μ*s) = u 0 (μ*s) := by
    have atS := read (μ*s) ⟨mul_nonneg hμ.le s.property.1,mul_le_mul_of_nonneg_left s.property.2 hμ.le⟩
    have mat : D.M D.center (μ*s) = slowParticleVelocityGradient μ first.flow Φ (μ*s,0) := by
      rw [geometry.gradient]; change slowParticleVelocityGradient μ first.flow Φ (μ*s,(D.center:Space)) = _; rw [geometry.center]
    refine ⟨mat.trans atS.1,?_,?_⟩
    · rw [geometry.ray]
      change transportedPhaseCovector (slowParticleMap μ Φ) m₀ (μ*s,(D.center:Space)) = _
      rw [geometry.center,atS.2.1,mul_div_cancel_left₀ _ hμ.ne']
    · rw [geometry.amplitude]; change u (D.center:Space) (μ*s) = _; rw [geometry.center]
  let t : I := ⟨next.target,window.target_pos.le,window.advance.le.trans (window.target_before_stop.le.trans window.stop_inside.le)⟩
  have ht : μ*(t:ℝ) = L := rfl
  have atP : p L = next.normal := by rw [← ht]; exact (congrArg unit (physical t).2.1).trans pNext.symm
  have atQ : q L = next.amplitudeDirection := by rw [← ht]; exact (congrArg unit (physical t).2.2).trans qNext.symm
  have atB : B L = next.parentGradient := by
    change μ⁻¹ • fderiv ℝ (first.flow.v ((μ*next.target)/μ)) 0 = _
    rw [mul_div_cancel_left₀ _ hμ.ne',step.parentAtTarget]
  have tilt : ⟪EulerPacketCrossProduct.cross next.normal next.amplitudeDirection,
        next.parentGradient next.amplitudeDirection⟫_ℝ = next.coupling*next.tilt := by
    have pos : 0 < next.coupling := (by norm_num : (0:ℝ) < 1/2).trans_le next.couplingRange.1
    change _ = next.coupling*(⟪EulerPacketCrossProduct.cross next.normal next.amplitudeDirection,
      next.parentGradient next.amplitudeDirection⟫_ℝ/next.coupling)
    field_simp [pos.ne']
  have coef : D.amplitude/ν = A/D.targetSize := (div_eq_div_iff (Real.exp_pos _).ne' geometry.comparison.target_positive.ne').mpr
    (by rw [geometry.comparison.amplitude_normalization,geometry.cutoff,geometry.height]; exact mul_comm _ _)
  have height (s : I) : h (μ*s) = D.amplitude*(‖m s‖*‖u 0 (μ*s)‖)/ν := by
    change (A/D.targetSize)*(‖D.r D.center (μ*s)‖*‖D.w D.center (μ*s)‖) = _
    rw [← coef,(physical s).2.1,(physical s).2.2]
    ring
  have ⟨hTarget,frame,_⟩ := Ray.PhysicalGeometryConclusion.next_frame_on_targetInterval geometry.comparison (A := A) (Real.exp_pos _)
  let atTime (τ : ℝ) := projIcc (0:ℝ) U hU.le (τ/μ)
  refine ⟨p,q,h,fun τ => E (atTime τ),atP,atQ,atB,targetEq ▸ hTarget,?_,?_,?_⟩
  · rw [atP,atQ,atB]; rfl
  · rwa [atP,atQ,atB]
  intro τ hτ
  have τold := sub hτ
  have htphys : τ/μ ∈ I := ⟨div_nonneg τold.1 hμ.le,(div_le_iff₀ hμ).mpr (by simpa only [mul_comm μ] using τold.2)⟩
  let s : I := ⟨τ/μ,htphys⟩
  have slow : μ*(s:ℝ) = τ := by dsimp only [s]; field_simp [hμ.ne']
  have readS := physical s
  rw [slow] at readS
  obtain ⟨oneP,oneQ,orth,positive,dp,dq,dh⟩ := frame τ (interval hτ)
  rw [readS.1] at dp dq dh
  have dh' := (dh.mono interval).congr_deriv (by ring :
    -(⟪p τ,B τ (p τ)⟫_ℝ+⟪q τ,B τ (q τ)⟫_ℝ)*h τ = (-⟪p τ,B τ (p τ)⟫_ℝ-⟪q τ,B τ (q τ)⟫_ℝ)*h τ)
  have hRate := (read τ τold).2.2.mono sub
  have chosen : atTime τ = s := projIcc_of_mem hU.le htphys
  simp only [chosen]
  obtain ⟨error,frob,split⟩ := shear s
  refine ⟨oneP,oneQ,orth,positive,dp.mono interval,dq.mono interval,dh',hRate,error,frob,?_⟩
  have heightS := height s
  rw [slow] at heightS
  change _ = B τ+h τ • (innerSL ℝ (unit (D.r D.center τ))).smulRight (unit (D.w D.center τ))+E s
  rw [heightS,readS.2.1,readS.2.2]
  change μ⁻¹ • fderiv ℝ (next.flow.v s) 0 = μ⁻¹ • fderiv ℝ (first.flow.v s) 0+
    (D.amplitude*(‖m s‖*‖u 0 (μ*s)‖)/ν) • (innerSL ℝ (unit (m s))).smulRight (unit (u 0 (μ*s)))+E s at split
  rw [slow] at split
  exact split

set_option maxHeartbeats 6500000 in
/-- On the Mach scale fixed before the layer, the next material packet obeys
the forward and relative size estimates. Its target uses every preceding
coupling ratio, and its Riccati bound uses the pressure of the actual parent. -/
theorem eventually_positive_packet_geometric_estimates_on_corrected_window
    {Dmach Cnext Cprev : ℝ} (hMach : 0 < Dmach) (hNext : 0 ≤ Cnext)
    (hPrev : 0 ≤ Cprev) (CH : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/Dmach))^(1/4:ℝ)
      ∀ (j : ℕ) {q : ℕ} {U Bprev cost R Bflow seedTime absolute priorTime priorBudget : ℝ}
        {first : ExactOuterLayer μ z (j+1)} {next : ExactOuterLayer μ z (j+2)} {Φ : ℝ → Space ≃ₜ Space},
        ExactOuterLayerUpdate q Bprev cost first next →
        OuterParentOnNextWindow next first.nextPacketStop R Bflow Cnext Φ →
        OuterPreviousFrameOnClosedWindow first next →
        OuterPacketPositiveRayHistory next seedTime absolute Φ → OuterPacketMaterialAmplitude next Φ Cnext CH →
        OuterClosedSlowVelocityGradient μ U (outerShearSize z (j+1)) first.flow →
        SlowPacketHistoryCurvature μ (μ*U) priorTime
          (Cprev*outerShearSize z j*outerShearSize z (j+1)) priorBudget first.flow →
        first.nextPacketStop ≤ U → outerShearSize z j ≤ outerShearSize z (j+1) →
        ∀ past : Fin (j+3) → ℝ, past 0 = 1 → past (Fin.last (j+2)) = next.coupling →
        (∀ i : Fin (j+2), |past i.succ/past i.castSucc-1| ≤ 22*(outerFrameScale z i ^ 4)⁻¹) →
        OuterPacketGeometricEstimates next Φ Cnext CH := by
  let CM := outerPacketVelocityGradientCost
  let G₀ := CM+Cprev+1
  have hCM : 0 ≤ CM := outerPacketVelocityGradientCost_pos.le
  have oneG : 1 ≤ G₀ := by dsimp only [G₀]; linarith only [hCM,hPrev]
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  filter_upwards [self_mem_nhdsWithin,fast.eventually (eventually_ge_atTop (11:ℝ)),
    eventually_outer_material_packet_forward_geometry hMach hNext CH G₀ oneG,
    eventually_outer_material_packet_relative_size hMach hNext CH] with μ positive large forward relative
  intro z j q U Bprev cost R Bflow seedTime absolute priorTime priorBudget first next Φ
    step window frame history wave velocity curvature nested oldShear past start last ratios
  have hμ : 0 < μ := positive
  have hz : 11 ≤ z := large
  let B (τ : ℝ) := μ⁻¹ • fderiv ℝ (first.flow.v (τ/μ)) 0
  let A := outerShearSize z (j+1)
  have zeroA : 0 ≤ A := Real.exp_nonneg _
  obtain ⟨_,_,_,spatial⟩ := curvature
  have bounds (τ : ℝ) (ht : τ ∈ Icc (μ*next.target) (μ*next.nextPacketStop)) :
      ‖B τ‖ ≤ G₀*A ∧ ‖-(slowPressureSpatialHessian μ first.flow (τ,0)+(B τ).comp (B τ))‖ ≤ (G₀*A)^2 := by
    have old : τ ∈ Icc 0 (μ*U) := ⟨(mul_pos hμ window.target_pos).le.trans ht.1,
      ht.2.trans (mul_le_mul_of_nonneg_left (window.stop_inside.le.trans nested) hμ.le)⟩
    have phys : τ/μ ∈ Icc 0 U := ⟨div_nonneg old.1 hμ.le,
      (div_le_iff₀ hμ).mpr (by simpa only [mul_comm μ] using old.2)⟩
    have size : ‖B τ‖ ≤ CM*A := (velocity ⟨τ/μ,phys⟩ 0).1
    have hessian : ‖slowPressureSpatialHessian μ first.flow (τ,0)‖ ≤ Cprev*A^2 :=
      (spatial ⟨τ,old⟩ 0).1.trans
        (by rw [pow_two,← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left oldShear hPrev) zeroA)
    have comp := (opNorm_comp_le (B τ) (B τ)).trans (mul_le_mul size size (norm_nonneg _) (mul_nonneg hCM zeroA))
    have scalar : Cprev ≤ (Cprev+1)^2 := by nlinarith only [sq_nonneg Cprev,hPrev]
    refine ⟨size.trans (mul_le_mul_of_nonneg_right (by dsimp only [G₀]; linarith only [hPrev]) zeroA),?_⟩
    rw [norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add hessian comp).trans ?_)
    dsimp only [G₀]
    nlinarith only [mul_le_mul_of_nonneg_right scalar (sq_nonneg A),
      mul_nonneg (mul_nonneg hCM (add_nonneg hPrev zero_le_one)) (sq_nonneg A)]
  obtain ⟨hτ,hn,ξ,u,family,two,coeff,coord,size,diff,material,D,F,F₁,W,W₁,geom⟩ :=
    forward j step window frame history wave bounds
  have early := relative (j+1) geom history window coeff size
  have hFrameScale : 12000 ≤ outerFrameScale z 0 :=
    (by norm_num : (12000:ℝ) ≤ 11^4).trans (pow_le_pow_left₀ (by norm_num) hz 4)
  have target := geom.target_frame_of_coupling_history material hμ ((by norm_num : (2:ℝ) ≤ 11).trans hz)
    hFrameScale step window past start last ratios
  exact ⟨hτ,hn,ξ,u,family,two,coeff,coord,size,diff,material,target,D,F,F₁,W,W₁,geom,early⟩

end ChaplyginBlowup.Seed
