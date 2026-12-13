import ChaplyginBlowup.FirstChildSlowGradientOnWindow
import ChaplyginBlowup.FirstPacketRayJacobianAtSeedScale
import ChaplyginBlowup.RayPhysicalNextFrame

/-! The old frame for the second packet is the normalized ray
of the first packet. Its equations and shear refer to the same two
exact physical solutions throughout the next activation window. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace EulerPacketNormalizedPrimary EulerPacketMovingFrame
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

private theorem FirstOuterRayPhysicalFlow.center_matrix_eq_slow_gradient
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) {τ : ℝ} (ht : τ ∈ Icc 0 S) :
    ray.data.M ray.data.center τ = μ⁻¹ • velocityJacobian v (τ/μ,0) := by
  let t : Icc (0:ℝ) (S/μ) :=
    ⟨τ/μ,div_nonneg ht.1 hμ.le,div_le_div_of_nonneg_right ht.2 hμ.le⟩
  have htime : μ*(t:ℝ) = τ := by dsimp only [t]; field_simp [hμ.ne']
  have h := ray.gradient t ray.data.center
  rw [ray.center,ray.center_fixed t,htime] at h
  change velocityJacobian v (τ/μ,0) = μ • ray.data.M ray.data.center τ at h
  rw [h,smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
theorem IsFirstPacketExactOuterChild.previous_frame_on_activation_window
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b N : ℕ} {hb : 6 ≤ b}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
    (cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter
      ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    (hz : 0 < z) (hℓ : 0 < ℓ) (target : ray.data.targetTime = outerSlowWidth z 0) (theta : ray.data.Θ ≤ 4*(z^4)^2)
    (grad : FirstChildSlowGradientOnWindow ray child) :
    let D := ray.data
    let L := μ*child.target
    let I := Icc L S
    let B (τ : ℝ) := μ⁻¹ • fderiv ℝ (old.flow.v (τ/μ)) 0
    let p (τ : ℝ) := unit (D.r D.center τ)
    let qdir (τ : ℝ) := unit (D.w D.center τ)
    let h := ray.centerShearHeight
    p L = child.normal ∧ qdir L = child.amplitudeDirection ∧ B L = child.parentGradient ∧
    h L = outerShearSize z 1 ∧
    ⟪p L,B L (qdir L)⟫_ℝ = child.coupling ∧
    ⟪EulerPacketCrossProduct.cross (p L) (qdir L),B L (qdir L)⟫_ℝ = child.coupling*child.tilt ∧
    ∃ E : ℝ → Space →L[ℝ] Space,
      ∀ t ∈ I, ‖p t‖ = 1 ∧ ‖qdir t‖ = 1 ∧ ⟪p t,qdir t⟫_ℝ = 0 ∧ 0 < h t ∧
        HasDerivWithinAt p (rayRate (B t) (p t)) I t ∧
        HasDerivWithinAt qdir (velocityRate (B t) (p t) (qdir t)) I t ∧
        HasDerivWithinAt h ((-⟪p t,B t (p t)⟫_ℝ-⟪qdir t,B t (qdir t)⟫_ℝ)*h t) I t ∧
        ‖B t‖ ≤ 96*outerShearSize z 0 ∧
        ‖E t‖ ≤ (outerLayerFrequency z 0)^(-(1/4):ℝ) ∧
        spatialMatrixFrobeniusNorm (E t) ≤ (outerLayerFrequency z 0)^(-(1/4):ℝ) ∧
        μ⁻¹ • fderiv ℝ (child.flow.v (t/μ)) 0 = B t+h t • rankOne ℝ (qdir t) (p t)+E t := by
  intro D L I B p qdir h
  have time : L = D.targetTime := by
    dsimp only [L]
    rw [cert.1]
    change μ*(D.targetTime/μ) = D.targetTime
    field_simp [hμ.ne']
  have clock : D.targetTime ∈ Icc (0:ℝ) S := by rw [← ray.window]; exact D.target_time_mem
  have sub : I ⊆ Icc 0 S := Icc_subset_Icc_left (time ▸ clock.1)
  have reparam : L/μ = child.target := by dsimp only [L]; field_simp [hμ.ne']
  have atP : p L = child.normal := time ▸ cert.2.2.2.2.1.symm
  have atQ : qdir L = child.amplitudeDirection := time ▸ cert.2.2.2.2.2.1.symm
  have atB : B L = child.parentGradient := by
    change μ⁻¹ • fderiv ℝ (old.flow.v (L/μ)) 0 = _
    rw [reparam,cert.2.2.1]
  obtain ⟨_full,E,center,atHeight,_err,_array,_split⟩ := grad
  obtain ⟨F,F₁,Z,Z₁,geometry⟩ := ray.geometry
  obtain ⟨_,oriented,_,_⟩ := Ray.PhysicalGeometryConclusion.next_frame_on_targetInterval geometry ray.height_pos
  have old_eq {t : ℝ} (ht : t ∈ I) : D.M D.center t = B t := ray.center_matrix_eq_slow_gradient hμ (sub ht)
  have hScale : D.amplitude/ℓ = D.hchild/D.targetSize := by
    apply (div_eq_div_iff (hℓ.ne') geometry.target_positive.ne').mpr
    simpa only [ray.amplitude_radius,mul_comm D.hchild ℓ] using geometry.amplitude_normalization
  have hRead : h = primaryShear (D.hchild/D.targetSize) (D.r D.center) (D.w D.center) := by
    funext t
    change D.amplitude*(‖D.r D.center t‖*‖D.w D.center t‖)/ℓ =
      (D.hchild/D.targetSize)*(‖D.r D.center t‖*‖D.w D.center t‖)
    calc
      _ = (D.amplitude/ℓ)*(‖D.r D.center t‖*‖D.w D.center t‖) := by ring
      _ = _ := by rw [hScale]
  have frame : EulerPacketMovingFrame.frameMatrix child.parentGradient child.normal child.amplitudeDirection 0 1 =
      ⟪child.normal,child.parentGradient child.amplitudeDirection⟫_ℝ := rfl
  have tiltValue : ⟪EulerPacketCrossProduct.cross child.normal child.amplitudeDirection,
      child.parentGradient child.amplitudeDirection⟫_ℝ = child.coupling*child.tilt := by
    have positive : 0 < child.coupling := (by norm_num : (0:ℝ) < 1/2).trans_le child.couplingRange.1
    dsimp only [ExactOuterLayer.tilt]
    change _ = child.coupling*(⟪EulerPacketCrossProduct.cross child.normal child.amplitudeDirection,
      child.parentGradient child.amplitudeDirection⟫_ℝ/child.coupling)
    field_simp [positive.ne']
  refine ⟨atP,atQ,atB,atHeight,by rw [atP,atB,atQ]; exact frame.symm,
    by rwa [atP,atB,atQ],E,?_⟩
  intro t ht
  have horizon : D.time D.H = S := ray.horizon
  have onGeometry : t ∈ Icc D.targetTime (D.time D.H) :=
    ⟨time ▸ ht.1,horizon.symm ▸ ht.2⟩
  obtain ⟨hp,hq,orth,pos,dp,dq,dh⟩ := oriented t onGeometry
  have domain : Icc D.targetTime (D.time D.H) = I := by
    change Icc D.targetTime (D.time D.H) = Icc L S
    rw [← time,horizon]
  rw [domain,old_eq ht] at dp dq dh
  rw [← hRead] at dh
  have dHeight := dh.congr_deriv (by ring : -(⟪p t,B t (p t)⟫_ℝ+⟪qdir t,B t (qdir t)⟫_ℝ)*h t =
    (-⟪p t,B t (p t)⟫_ℝ-⟪qdir t,B t (qdir t)⟫_ℝ)*h t)
  have hOld : ‖B t‖ ≤ 96*outerShearSize z 0 := by
    rw [← old_eq ht]
    have inTime : t ∈ Icc D.t₀ (D.time D.H) := by
      have start : D.t₀ = 0 := ray.start
      rw [start,horizon]
      exact sub ht
    let τ := scaledTime D.t₀ D.a D.ε t
    have atτ : τ ∈ Icc 0 D.H := scaledTime_mem D.a_pos D.epsilon_pos inTime
    have scale : D.time τ = t := physicalTime_scaledTime D.a_pos.ne' D.epsilon_pos.ne'
    rw [← scale]
    exact physicalGeometry_first_parent_gradient_le_on_horizon D (pow_pos hz 4) theta ray.start target D.center atτ
  obtain ⟨error,array,identity⟩ := center t (sub ht)
  exact ⟨hp,hq,orth,hRead.symm ▸ pos,dp,dq,dHeight,hOld,error,array,identity⟩

end ChaplyginBlowup.Seed
