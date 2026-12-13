import ChaplyginBlowup.SecondPacketActualRelativeSize
import ChaplyginBlowup.SecondPacketLeadingClosedSpatial
import ChaplyginBlowup.FirstChildSlowGradientOnWindow
import ChaplyginBlowup.AngleEstimate
import ChaplyginBlowup.OuterCurvatureBudget
import ChaplyginBlowup.PacketLeadingHessianNorm

/-! The absolute and signed fast enthalpy Hessian on the actual second
window use the same cutoff and amplitude on the old and forward pieces. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketMovingFrame

set_option maxRecDepth 12500 in
set_option maxHeartbeats 19000000 in
theorem physicalGeometry_packet_relative_hessian_bounds
    {ι : Type*} {D : PhysicalGeometryData ι} {F F₁ Z Z₁ : ℝ → ℝ}
    (geom : PhysicalGeometryConclusion D F F₁ Z Z₁) (ξ : ι)
    {t μ ℓ χ B d : ℝ} (ht : t ∈ Icc 0 (D.time D.H))
    (hμ : 0 ≤ μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hRadius : D.δ = ℓ)
    (hχ : χ ∈ Icc 0 1) (hM : ‖D.M ξ t‖ ≤ B) (hr : D.r ξ t ≠ 0) (hd : 0 ≤ d)
    (history : ∀ t ∈ Icc 0 D.t₀, ‖D.r ξ t‖*‖D.w ξ t‖ ≤ d*D.targetSize)
    (early : ∀ τ ∈ Icc 0 1, D.size ξ τ ≤ d*D.targetSize)
    (absolute : ‖D.r ξ t‖*‖D.w ξ t‖ ≤ (64*Real.exp 6+1)*D.targetSize) (β : ℝ) :
    let A := 64*Real.exp 6
    let r := D.r ξ t
    let u := D.w ξ t
    let s := deriv (Angle.profile ℓ) β
    let a := μ*D.amplitude*χ
    |s| *‖a • u‖*‖r‖ ≤ (A+1)*μ*D.hchild ∧
    ∀ q : Space, ⟪leadingPacketEnthalpyHessian r a ((μ*⟪r,D.M ξ t u⟫_ℝ)*s) q,q⟫_ℝ ≤
      (2*μ^2*D.hchild*B*(ℓ*A+d))*‖q‖^2 := by
  intro A r u s a
  have hA : 0 ≤ A := by unfold A; positivity
  have normalizes (a : ℝ) : D.amplitude*(a*D.targetSize) = ℓ*D.hchild*a := by
    rw [mul_left_comm D.amplitude,geom.amplitude_normalization,hRadius,mul_comm a]
  have aFull : D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*(A+1) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left absolute geom.amplitude_nonneg).trans_eq (normalizes _)
  have hWindow : (0 ≤ ⟪r,D.M ξ t u⟫_ℝ ∧ D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*A) ∨
      D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*d := by
    by_cases h : t ≤ D.t₀
    · right
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (history t ⟨ht.1,h⟩) geom.amplitude_nonneg).trans_eq (normalizes d)
    let τ := scaledTime D.t₀ D.a D.ε t
    have hτ : τ ∈ Icc 0 D.H := scaledTime_mem D.a_pos D.epsilon_pos ⟨(lt_of_not_ge h).le,ht.2⟩
    have hClock : D.time τ = t := physicalTime_scaledTime D.a_pos.ne' D.epsilon_pos.ne'
    have hSize : D.size ξ τ = ‖r‖*‖u‖ := by rw [PhysicalGeometryData.size,hClock]
    by_cases late : 1 ≤ τ
    · have sign := (geom.positive_pressure ξ τ ⟨late,hτ.2⟩).le
      rw [hClock] at sign
      refine Or.inl ⟨sign,?_⟩
      rw [mul_assoc,← hSize]
      exact (mul_le_mul_of_nonneg_left (geom.horizon_size ξ τ ⟨late,hτ.2⟩)
        geom.amplitude_nonneg).trans_eq (normalizes A)
    · right
      rw [mul_assoc,← hSize]
      exact (mul_le_mul_of_nonneg_left (early τ ⟨hτ.1,(lt_of_not_ge late).le⟩)
        geom.amplitude_nonneg).trans_eq (normalizes d)
  have hSlope := Angle.slope_bounds hℓ hℓ₁ β
  have ds : s = Angle.slope ℓ β := congrFun (Angle.deriv_profile hℓ hℓ₁) β
  have sNeg : -s ≤ 1 := by rw [ds]; linarith only [hSlope.1]
  have sAbs : |s| ≤ ℓ⁻¹ := by
    rw [ds]
    exact abs_le.mpr ⟨(neg_le_neg ((one_le_inv₀ hℓ).mpr hℓ₁)).trans hSlope.1,hSlope.2⟩
  have cut : ‖a • u‖ ≤ μ*D.amplitude*‖u‖ := by
    have h := mul_nonneg hμ geom.amplitude_nonneg
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg h hχ.1)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h hχ.2) (norm_nonneg _)
  refine ⟨?_,?_⟩
  · calc
      _ ≤ ℓ⁻¹*(μ*D.amplitude*‖u‖)*‖r‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul sAbs cut (norm_nonneg _) (inv_nonneg.mpr hℓ.le)) (norm_nonneg _)
      _ = ℓ⁻¹*μ*(D.amplitude*‖r‖*‖u‖) := by ring
      _ ≤ ℓ⁻¹*μ*(ℓ*D.hchild*(A+1)) :=
        mul_le_mul_of_nonneg_left aFull (mul_nonneg (inv_nonneg.mpr hℓ.le) hμ)
      _ = _ := by field_simp [hℓ.ne']
  · intro q
    have eq : leadingPacketEnthalpyHessian r a ((μ*⟪r,D.M ξ t u⟫_ℝ)*s) =
        leadingPacketEnthalpyHessian r (μ^2*D.amplitude*χ) (⟪r,D.M ξ t u⟫_ℝ*s) := by
      unfold leadingPacketEnthalpyHessian
      congr 1
      dsimp only [a]
      ring
    rw [eq]
    have hCases : (0 ≤ ⟪r,D.M ξ t u⟫_ℝ ∧ -s ≤ 1 ∧ D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*A) ∨
        (|s| ≤ 1/ℓ ∧ D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*d) := by
      rcases hWindow with ⟨sign,pay⟩ | pay
      · exact Or.inl ⟨sign,sNeg,pay⟩
      · exact Or.inr ⟨by simpa only [one_div] using sAbs,pay⟩
    simpa only [mul_one] using leadingPacket_hessian_upper_of_ray_windows (μ := μ)
      hr (D.M ξ t) geom.amplitude_nonneg hχ hℓ D.child_nonneg hM zero_le_one hA hd hCases q

/-- Restrict the first measured slow gradient to physical times on the
actual next window. -/
theorem FirstChildSlowGradientOnWindow.on_closed_packet_slices
    {μ z S₁ ℓ₁ K R B C : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S₁ ℓ₁ K (Function.uncurry old.flow.v)}
    (gradient : FirstChildSlowGradientOnWindow ray child) (hμ : 0 < μ)
    (window : FirstChildOnNextPacketWindow child (S₁/μ) R B C) :
    ∀ (t : Icc (0:ℝ) child.nextPacketStop) x,
      ‖μ⁻¹ • fderiv ℝ (child.flow.v t) x‖ ≤ (64*Real.exp 6+3)*outerShearSize z 1 := by
  intro t x
  have ht : μ*(t:ℝ) ∈ Icc 0 S₁ := by
    refine ⟨mul_nonneg hμ.le t.property.1,?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hμ).mp (t.property.2.trans window.2.2.2.2.2.1.le)
  have read := (gradient.1 ⟨μ*(t:ℝ),ht⟩ x).1
  change ‖μ⁻¹ • fderiv ℝ (child.flow.v (μ*(t:ℝ)/μ)) x‖ ≤ _ at read
  rwa [show μ*(t:ℝ)/μ = t by field_simp] at read

set_option maxRecDepth 15500 in
set_option maxHeartbeats 26500000 in
/-- The signed leading matrix of a positive packet uses the measured slow
gradient on the physical closed window of its own parent. -/
theorem CenteredPacketProfileParticles.physical_leading_hessian_of_closed_gradient
    {μ z U R Bflow Cnext seedTime absolute budget CH gradientCost : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ)
    (hCost : 0 ≤ gradientCost)
    (gradient : ∀ (t : Icc (0:ℝ) child.nextPacketStop) x,
      ‖μ⁻¹ • fderiv ℝ (child.flow.v t) x‖ ≤ gradientCost*outerShearSize z 1) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let ℓ := Real.exp (-8*z^2)
    let τ := μ*child.target
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (τ,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let b (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    let v := Function.uncurry child.flow.v
    ∀ {hτ : 0 < τ} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    let d := Real.exp (-(z^4)/32)
    (∀ a t, t ∈ Icc 0 D.t₀ → ‖D.r a t‖*‖D.w a t‖ ≤ d*D.targetSize) →
    (∀ a t, t ∈ Icc 0 1 → D.size a t ≤ d*D.targetSize) →
    (∀ a t, t ∈ Icc 0 (D.time D.H) → ‖D.r a t‖*‖D.w a t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
    let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
    let Cgrad := gradientCost*outerShearSize z 1
    let Kabs := 2*μ^2*D.hchild*Cgrad*(64*Real.exp 6+1)
    let Klead := 2*μ^2*D.hchild*Cgrad*(ℓ*(64*Real.exp 6)+d)
    0 ≤ Kabs ∧ 0 ≤ Klead ∧
      ∀ (t : I) (x : Space) β,
        let s := deriv (Angle.profile ℓ) β
        let J := velocityJacobian v (t,x)
        let H := leadingPacketEnthalpyHessian (b (t,x)) 1 (⟪b (t,x),J (a (t,x))⟫_ℝ*s)
        |s| *‖a (t,x)‖*‖b (t,x)‖ ≤ (64*Real.exp 6+1)*μ*D.hchild ∧
        ‖H‖ ≤ Kabs ∧ ∀ e : Space, ⟪H e,e⟫_ℝ ≤ Klead*‖e‖^2 := by
  intro T I ℓ τ Y m₀ b v hτ hn ξ u hu D F F₁ Z Z₁ data d history early peak a Cgrad Kabs Klead
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  have parts := data
  obtain ⟨_,_,_,_,endTime,radius,_,_,_,_,_,_,matrix,rayRead,amplitudeRead,_,geom⟩ := parts
  obtain ⟨_,_,_,_,_,_,nonzero,_,along,support⟩ := center.literal_second_packet_amplitude hμ window hu data
  obtain ⟨_,amplitude⟩ := center.smooth_second_packet_amplitude hμ window hu
  have hCgrad : 0 ≤ Cgrad := mul_nonneg hCost (Real.exp_nonneg _)
  have hKabs : 0 ≤ Kabs := by unfold Kabs; positivity [D.child_nonneg]
  have hKlead : 0 ≤ Klead := by unfold Klead d; positivity [D.child_nonneg,hℓ.le]
  refine ⟨hKabs,hKlead,?_⟩
  intro t x β s J H
  obtain ⟨y,rfl⟩ := (Φ t).surjective x
  by_cases hy : y ∈ Metric.closedBall (0:Space) ℓ
  · let a₀ : Metric.closedBall (0:Space) ℓ := ⟨y,hy⟩
    let χ := ManuscriptPacketCutoff.scaledSpatialCutoff ℓ y
    let M := D.M a₀ (μ*t)
    let n := D.r a₀ (μ*t)
    let w := D.w a₀ (μ*t)
    have tUndo : μ*(t:ℝ)/μ = t := by field_simp
    have ht : μ*(t:ℝ) ∈ Icc 0 (D.time D.H) := by
      rw [endTime]
      exact ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
    have Jread : J = μ • M := by
      dsimp only [M]
      rw [matrix]
      change J = μ • slowParticleVelocityGradient μ child.flow Φ (μ*t,y)
      rw [slowParticleVelocityGradient_eq_scaled,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
      change _ = fderiv ℝ (child.flow.v (μ*(t:ℝ)/μ)) (Φ (μ*(t:ℝ)/μ) y)
      rw [tUndo]
      rfl
    have Mbound : ‖M‖ ≤ Cgrad := by
      dsimp only [M]
      rw [matrix]
      change ‖slowParticleVelocityGradient μ child.flow Φ (μ*t,y)‖ ≤ Cgrad
      rw [slowParticleVelocityGradient_eq_scaled,tUndo]
      exact gradient t (Φ t y)
    have nRead : b (t,Φ t y) = n := by
      dsimp only [n]
      rw [rayRead]
      exact (amplitude y t).1
    have wRead : a (t,Φ t y) = (μ*D.amplitude*χ) • w := by
      have e : w = u y (μ*t) := by dsimp only [w]; rw [amplitudeRead]
      rw [e]
      exact along t t.property y
    have nn : n ≠ 0 := by
      have h : b (t,Φ t y) ≠ 0 := (nonzero (t,Φ t y) ⟨t.property,mem_univ _⟩).1
      rwa [nRead] at h
    have cχ : χ ∈ Icc 0 1 := by
      unfold χ
      rw [manuscript_scaledSpatialCutoff_eq]
      exact SpatialCutoff.cutoff_range (ℓ⁻¹ • y)
    obtain ⟨shear,upper⟩ := physicalGeometry_packet_relative_hessian_bounds geom a₀ ht hμ.le
      hℓ hℓ₁ radius cχ Mbound nn (Real.exp_nonneg _) (history a₀) (early a₀) (peak a₀ _ ht) β
    have split : H = leadingPacketEnthalpyHessian n (μ*D.amplitude*χ) ((μ*⟪n,M w⟫_ℝ)*s) := by
      dsimp only [H]
      rw [nRead,wRead,Jread]
      simp only [smul_apply,map_smul,real_inner_smul_right]
      unfold leadingPacketEnthalpyHessian
      congr 1
      ring
    have hJ : ‖J‖ ≤ μ*Cgrad := by
      rw [Jread,norm_smul,Real.norm_of_nonneg hμ.le]
      exact mul_le_mul_of_nonneg_left Mbound hμ.le
    have hShear : |s| *‖a (t,Φ t y)‖*‖b (t,Φ t y)‖ ≤ (64*Real.exp 6+1)*μ*D.hchild := by
      rw [nRead,wRead]
      exact shear
    refine ⟨hShear,?_,fun e => by rw [split]; exact upper e⟩
    exact (leadingPacketEnthalpyHessian_norm_le _ _ J s).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hJ zero_le_two) hShear
        (by positivity [D.child_nonneg]) (by positivity)).trans_eq (by unfold Kabs; ring))
  · have aZero : a (t,Φ t y) = 0 := by
      by_contra h
      obtain ⟨y',hy',same⟩ := support t t.property (subset_tsupport _ h)
      have ey : y' = y := (Φ t).injective same
      exact hy (Metric.closedBall_subset_closedBall (by linarith only [hℓ]) (ey ▸ hy'))
    have hZero : H = 0 := by simp [H,aZero,leadingPacketEnthalpyHessian]
    simp only [aZero,norm_zero,mul_zero,zero_mul,hZero,zero_apply,inner_zero_left]
    exact ⟨by positivity [D.child_nonneg],hKabs,fun e => mul_nonneg hKlead (sq_nonneg _)⟩

set_option maxRecDepth 15500 in
set_option maxHeartbeats 26500000 in
/-- On the same precise second packet, the earlier relative-size
bounds give the full signed leading matrix in physical coordinates. -/
theorem FirstChildSecondCenterData.second_packet_physical_leading_hessian
    {μ z S₁ ℓ₁ K R Bflow Cnext seedTime absolute budget ζ CH : ℝ}
    {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S₁ ℓ₁ K (Function.uncurry old.flow.v)}
    {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child (S₁/μ) R Bflow Cnext)
    (center : FirstChildSecondCenterData child (S₁/μ) R Bflow Cnext seedTime absolute budget ζ Φ)
    (gradient : FirstChildSlowGradientOnWindow ray child) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let ℓ := Real.exp (-8*z^2)
    let τ := μ*child.target
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (τ,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let b (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    let v := Function.uncurry child.flow.v
    ∀ {hτ : 0 < τ} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    let d := Real.exp (-(z^4)/32)
    (∀ a t, t ∈ Icc 0 D.t₀ → ‖D.r a t‖*‖D.w a t‖ ≤ d*D.targetSize) →
    (∀ a t, t ∈ Icc 0 1 → D.size a t ≤ d*D.targetSize) →
    (∀ a t, t ∈ Icc 0 (D.time D.H) → ‖D.r a t‖*‖D.w a t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
    let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
    let Cgrad := (64*Real.exp 6+3)*outerShearSize z 1
    let Kabs := 2*μ^2*D.hchild*Cgrad*(64*Real.exp 6+1)
    let Klead := 2*μ^2*D.hchild*Cgrad*(ℓ*(64*Real.exp 6)+d)
    0 ≤ Kabs ∧ 0 ≤ Klead ∧
      ∀ (t : I) (x : Space) β,
        let s := deriv (Angle.profile ℓ) β
        let J := velocityJacobian v (t,x)
        let H := leadingPacketEnthalpyHessian (b (t,x)) 1 (⟪b (t,x),J (a (t,x))⟫_ℝ*s)
        |s| *‖a (t,x)‖*‖b (t,x)‖ ≤ (64*Real.exp 6+1)*μ*D.hchild ∧
        ‖H‖ ≤ Kabs ∧ ∀ e : Space, ⟪H e,e⟫_ℝ ≤ Klead*‖e‖^2 := by
  apply center.profile_particles.physical_leading_hessian_of_closed_gradient hμ window
    (by positivity : 0 ≤ 64*Real.exp 6+3)
  exact gradient.on_closed_packet_slices hμ window

set_option maxHeartbeats 10000000 in
/-- Combine the old/early geometric decrease and the signed late leading
term before multiplying by the Mach and time factors. -/
theorem second_packet_leading_hessian_decay {z : ℝ} (hz : 10 ≤ z) :
    let A := 64*Real.exp 6
    let ℓ := Real.exp (-8*z^2)
    let d := Real.exp (-(z^4)/32)
    Real.exp (z^2)*Real.exp z*(ℓ*A+d) ≤ (A+1)*Real.exp (-z^2) := by
  intro A ℓ d
  have hA : 0 ≤ A := by unfold A; positivity
  have z1 : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 10).trans hz
  have zz : z ≤ z^2 := by simpa only [pow_one] using pow_le_pow_right₀ z1 (by decide : 1 ≤ 2)
  have z100 : 100 ≤ z^2 := by
    simpa only [show (10:ℝ)^2 = 100 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hz 2
  have z4 : 3*z^2 ≤ z^4/32 := by
    nlinarith only [mul_le_mul_of_nonneg_right
      ((by norm_num : (96:ℝ) ≤ 100).trans z100) (sq_nonneg z)]
  have late : Real.exp (z^2)*Real.exp z*ℓ ≤ Real.exp (-z^2) := by
    unfold ℓ
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [zz,sq_nonneg z]
  have early : Real.exp (z^2)*Real.exp z*d ≤ Real.exp (-z^2) := by
    unfold d
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [zz,z4]
  calc
    _ = A*(Real.exp (z^2)*Real.exp z*ℓ)+(Real.exp (z^2)*Real.exp z*d) := by ring
    _ ≤ A*Real.exp (-z^2)+Real.exp (-z^2) := add_le_add (mul_le_mul_of_nonneg_left late hA) early
    _ = _ := by ring

/-- Explicit signed budget for the leading pressure Hessian. Its exponential
decay survives changing the fixed physical gradient constant. -/
theorem signed_packet_hessian_time_decay {z μ T gradientCost : ℝ} (hz : 10 ≤ z)
    (hμ : 0 ≤ μ) (hT : 0 ≤ T) (hClock : μ*T ≤ 1) (hCost : 0 ≤ gradientCost) :
    let ℓ := Real.exp (-8*z^2)
    let d := Real.exp (-(z^4)/32)
    let A := 64*Real.exp 6
    let B := gradientCost*outerShearSize z 1
    let Klead := 2*μ^2*outerShearSize z 2*B*(ℓ*A+d)
    0 ≤ Klead ∧ Klead*T^2/Real.pi^2 ≤ 2*gradientCost*(A+1)*Real.exp (-z^2) := by
  intro ℓ d A' B Klead
  let A := 64*Real.exp 6
  let C := 2*gradientCost*(A+1)
  have bound := second_packet_leading_hessian_decay hz
  have pos : 0 ≤ Klead := by
    change 0 ≤ 2*μ^2*Real.exp (z^2)*(gradientCost*Real.exp z)*
      (Real.exp (-8*z^2)*(64*Real.exp 6)+Real.exp (-(z^4)/32))
    positivity [hCost]
  refine ⟨pos,?_⟩
  have qtime : (μ*T)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (mul_nonneg hμ hT) hClock 2
  have pi : 1 ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have e : Klead*T^2 ≤ C*Real.exp (-z^2) := calc
    _ = (μ*T)^2*(2*gradientCost*(Real.exp (z^2)*Real.exp z*(ℓ*A'+d))) := by
      dsimp only [Klead,B,A,outerShearSize,outerFastScale]
      ring
    _ ≤ 1*(2*gradientCost*((A+1)*Real.exp (-z^2))) :=
      mul_le_mul qtime (mul_le_mul_of_nonneg_left bound (by positivity [hCost]))
        (by positivity [hCost,show 0 ≤ A' by unfold A'; positivity]) zero_le_one
    _ = _ := by unfold C; ring
  exact (div_le_self (mul_nonneg pos (sq_nonneg _)) pi).trans e

/-- A fixed measured gradient constant sets a single local scale threshold for the signed cost. -/
theorem eventually_positive_packet_signed_hessian_time_budget
    (η gradientCost : ℝ) (hη : 0 < η) (hCost : 0 ≤ gradientCost) :
    ∀ᶠ z : ℝ in atTop, ∀ {μ T : ℝ}, 0 ≤ μ → 0 ≤ T → μ*T ≤ 1 →
    let ℓ := Real.exp (-8*z^2)
    let d := Real.exp (-(z^4)/32)
    let A := 64*Real.exp 6
    let B := gradientCost*outerShearSize z 1
    let Klead := 2*μ^2*outerShearSize z 2*B*(ℓ*A+d)
    0 ≤ Klead ∧ Klead*T^2/Real.pi^2 ≤ η/2 := by
  let A := 64*Real.exp 6
  let C := 2*gradientCost*(A+1)
  have fall : Tendsto (fun z : ℝ => C*Real.exp (-z^2)) atTop (𝓝 0) := by
    simpa only [Real.rpow_ofNat,Real.rpow_zero,one_mul,neg_one_mul,mul_zero] using
      (stretched_exponential_dominates_power (by norm_num : (0:ℝ) < 2)
        (by norm_num : (0:ℝ) < 1) (0:ℝ)).const_mul C
  filter_upwards [eventually_ge_atTop (10:ℝ),fall.eventually (Iio_mem_nhds (half_pos hη))]
    with z hz cost
  intro μ T hμ hT hClock
  obtain ⟨pos,decay⟩ := signed_packet_hessian_time_decay hz hμ hT hClock
    hCost
  exact ⟨pos,decay.trans (le_of_lt cost)⟩

/-- Time-weighted cost of the leading signed curvature on the second window. -/
theorem eventually_second_packet_signed_hessian_time_budget
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop, ∀ {μ T : ℝ}, 0 ≤ μ → 0 ≤ T → μ*T ≤ 1 →
    let ℓ := Real.exp (-8*z^2)
    let d := Real.exp (-(z^4)/32)
    let A := 64*Real.exp 6
    let B := (64*Real.exp 6+3)*outerShearSize z 1
    let Klead := 2*μ^2*outerShearSize z 2*B*(ℓ*A+d)
    0 ≤ Klead ∧ Klead*T^2/Real.pi^2 ≤ η/2 :=
  eventually_positive_packet_signed_hessian_time_budget η (64*Real.exp 6+3) hη (by positivity)

end ChaplyginBlowup.Seed
