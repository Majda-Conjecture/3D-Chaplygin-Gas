import ChaplyginBlowup.SecondPacketActualForwardGeometry
import ChaplyginBlowup.SecondPacketEarlySizeBudget
import ChaplyginBlowup.RayGeometryActivationNorm
import ChaplyginBlowup.PacketRelativeSizeOnFullWindow

/-! Both early estimates and the full-window peak use the uncut
amplitude, ray and target of the same actual second packet. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketMovingFrame

def SecondPacketActualRelativeSize {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) (Cnext CH : ℝ) : Prop :=
  let L := μ*child.target
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0) n
  let P := secondPacketHistoryLabelCap μ z Cnext CH
  let Λ := Metric.closedBall (0 : Space) (Real.exp (-8*z^2))
  ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u ∧
    ∃ (D : PhysicalGeometryData Λ) (F F₁ Z Z₁ : ℝ → ℝ),
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ ∧ D.s₀⁻¹ ≤ 2*P ∧
      (∀ a t, t ∈ Icc 0 D.t₀ → ‖D.r a t‖*‖D.w a t‖ ≤ Real.exp (-(z^4)/32)*D.targetSize) ∧
      (∀ a t, t ∈ Icc 0 1 → D.size a t ≤ Real.exp (-(z^4)/32)*D.targetSize) ∧
      (∀ a t, t ∈ Icc 0 (D.time D.H) → ‖D.r a t‖*‖D.w a t‖ ≤ (64*Real.exp 6+1)*D.targetSize) ∧
      0 < D.amplitude ∧ Real.log D.amplitude ≤ -(z^4)/32

def SecondPacketActualRelativeSizeWithHistory {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) (Cnext CH : ℝ) : Prop :=
  let L := μ*child.target
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0) n
  let P := secondPacketHistoryLabelCap μ z Cnext CH
  let Λ := Metric.closedBall (0 : Space) (Real.exp (-8*z^2))
  ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u ∧
    (∀ a t, t ∈ Icc 0 L → ‖u a t‖ ≤ P^34) ∧
    ∃ (D : PhysicalGeometryData Λ) (F F₁ Z Z₁ : ℝ → ℝ),
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ ∧ D.s₀⁻¹ ≤ 2*P ∧
      (∀ a t, t ∈ Icc 0 D.t₀ → ‖D.r a t‖*‖D.w a t‖ ≤ Real.exp (-(z^4)/32)*D.targetSize) ∧
      (∀ a t, t ∈ Icc 0 1 → D.size a t ≤ Real.exp (-(z^4)/32)*D.targetSize) ∧
      (∀ a t, t ∈ Icc 0 (D.time D.H) → ‖D.r a t‖*‖D.w a t‖ ≤ (64*Real.exp 6+1)*D.targetSize) ∧
      0 < D.amplitude ∧ Real.log D.amplitude ≤ -(z^4)/32

set_option maxRecDepth 14000 in
set_option synthInstance.maxHeartbeats 650000 in
set_option maxHeartbeats 20000000 in
theorem eventually_second_packet_actual_relative_size_with_history (Cnext CH : ℝ) (hNext : 0 ≤ Cnext) :
    ∀ᶠ z : ℝ in atTop, ∀ {μ U R Bflow seedTime absolute budget : ℝ}
      {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    0 < μ → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ →
    SecondPacketActualGeometryWithHistory child Φ Cnext CH →
    SecondPacketActualRelativeSizeWithHistory child Φ Cnext CH := by
  let C := secondPacketHistoryActionConstant CH
  let A := 3+16*(37:ℝ)^3*(1+8*(C+1)*(4*C*(C+1)+1))
  let B := 2+3*((3:ℝ)^16*Cnext)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_second_packet_early_size_budget A B hB]
    with z hz paid
  intro μ U R Bflow seedTime absolute budget child Φ hμ mach window data history
  let L := μ*child.target
  let S := μ*child.nextPacketStop
  let X := slowParticleMap μ Φ
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector X (L,0) n
  let P := secondPacketHistoryLabelCap μ z Cnext CH
  let ℓ := Real.exp (-8*z^2)
  let Λ := Metric.closedBall (0 : Space) ℓ
  obtain ⟨hP,coeff,hL,hn,ξ,u,hu,pastBound,D,F,F₁,Z,Z₁,properties⟩ := history
  have prop := properties
  obtain ⟨center,t₀,_slab,_target,_end,radius,height,_coupling,σeq,_ε,_x,theta,_matrix,ray,amplitude,_small,geom⟩ := prop
  have last : L ≤ S := mul_le_mul_of_nonneg_left (window.2.1.le.trans window.2.2.2.2.1.le) hμ.le
  have sub : Icc (0:ℝ) L ⊆ Icc 0 S := Icc_subset_Icc_right last
  have cAt : L ∈ Icc 0 S := ⟨hL.le,last⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,full,_,normN,normM,originalRay,_⟩ := data
  change ‖n‖ = 1 at normN
  change ‖m₀‖ = 1 at normM
  change transportedPhaseCovector X m₀ (L,0) = ‖(velocityJacobian X (L,0)).adjoint n‖⁻¹ • n at originalRay
  have invActual : ‖(velocityJacobian X (L,0)).adjoint n‖ ≤ P := by
    have h := ((velocityJacobian X (L,0)).adjoint.le_opNorm n)
    rw [adjoint.norm_map,normN,mul_one] at h
    exact h.trans ((coeff L cAt).1 0).1
  have rayAt : D.r D.center D.t₀ = ‖(velocityJacobian X (L,0)).adjoint n‖⁻¹ • n := by
    change D.t₀ = L at t₀
    rw [ray,t₀]
    change transportedPhaseCovector X m₀ (L,(D.center:Space)) = _
    rw [center]
    exact originalRay
  let s := ‖(velocityJacobian X (L,0)).adjoint n‖⁻¹
  have sPos : 0 < s := by
    have hNonzero := ((full.2.2 (0:Space) L cAt).2.2.2.2.2 m₀ hn).2.1
    change transportedPhaseCovector X m₀ (L,0) ≠ 0 at hNonzero
    rw [originalRay] at hNonzero
    have h : s ≠ 0 := fun zero => hNonzero (by change s • n = 0; rw [zero,zero_smul])
    exact lt_of_le_of_ne (inv_nonneg.mpr (norm_nonneg _)) h.symm
  have sInv : s⁻¹ ≤ P := by dsimp only [s]; rwa [inv_inv]
  have near : s ≤ 2*D.s₀ := by
    have bound := D.activation_ray_norm_le_twice_scale D.center
    rw [rayAt] at bound
    change ‖s • n‖ ≤ _ at bound
    simpa only [norm_smul,Real.norm_of_nonneg sPos.le,normN,mul_one] using bound
  have dsInv : D.s₀⁻¹ ≤ 2*P := calc
    _ = 2*(2*D.s₀)⁻¹ := by rw [mul_inv_rev]; ring
    _ ≤ 2*s⁻¹ := mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (mul_pos zero_lt_two D.ray_scale_pos) sPos).mpr near) zero_le_two
    _ ≤ _ := mul_le_mul_of_nonneg_left sInv zero_le_two
  have hP₀ : 0 ≤ P := (by norm_num : (0:ℝ) ≤ 2).trans hP
  have normRay (a : Λ) (τ : ℝ) (ht : τ ∈ Icc 0 L) : ‖D.r a τ‖ ≤ P := by
    rw [ray]
    change ‖(inverseFlowJacobian X (τ,a)).adjoint m₀‖ ≤ P
    have h := (inverseFlowJacobian X (τ,a)).adjoint.le_opNorm m₀
    rw [adjoint.norm_map,normM,mul_one] at h
    exact h.trans (((coeff τ (sub ht)).1 a).2.1)
  have prev (a : Λ) (τ : ℝ) (ht : τ ∈ Icc 0 D.t₀) :
      ‖D.r a τ‖*‖D.w a τ‖ ≤ (2*P^36)*D.s₀ := by
    rw [t₀] at ht
    have peak := (mul_le_mul (normRay a τ ht) (pastBound a τ ht) (norm_nonneg _) hP₀)
    rw [amplitude]
    calc
      _ ≤ P^35 := peak.trans_eq (by rw [pow_succ]; ring)
      _ = (P^35*D.s₀⁻¹)*D.s₀ := by rw [mul_assoc,inv_mul_cancel₀ D.ray_scale_pos.ne',mul_one]
      _ ≤ (P^35*(2*P))*D.s₀ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left dsInv (pow_nonneg hP₀ _)) D.ray_scale_pos.le
      _ = _ := by rw [pow_succ P 35]; ring
  have βpos : 0 < child.tilt := Real.sqrt_pos.mp (σeq ▸ D.sigma_pos)
  have square : D.σ^2 = child.tilt := by rw [σeq,Real.sq_sqrt βpos.le]
  have tilt : child.tilt*(z^4)^2 ≤ 2 := child.tiltRange.2
  have rate := second_packet_tilt_growth_rate D.sigma_pos square tilt
  have growth : P ≤ A*Real.exp (B*z^(7/4:ℝ)) :=
    (second_packet_history_label_cap_growth hz hμ hNext mach CH).2.2
  obtain ⟨first,early⟩ := paid hP₀ D.Theta_pos.le theta growth rate
  have capOne : Real.exp (-(z^4)/32) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg (zero_le_one.trans hz) _)) (by norm_num))
  have absolute := geom.full_size_le_of_history (by positivity : 0 ≤ 2*P^36) prev (first.trans capOne) (early.trans capOne)
  have scalePositive : 0 < D.δ*D.hchild := by
    rw [radius,height]
    exact mul_pos (Real.exp_pos (-8*z^2)) (Real.exp_pos (z^2))
  have alphaPositive : 0 < D.amplitude := pos_of_mul_pos_left
    (geom.amplitude_normalization ▸ scalePositive) geom.target_positive.le
  have hScale : D.δ*D.hchild ≤ 1 := by
    rw [radius,height]
    change Real.exp (-8*z^2)*Real.exp (z^2) ≤ 1
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  have p36 : P ≤ P^36 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_two.trans hP) (by decide : 1 ≤ 36)
  have prefactor : 4*D.Θ*D.δ*D.hchild/D.s₀ ≤ 4*D.Θ*(2*P^36) := calc
    _ = (4*D.Θ)*(D.δ*D.hchild)*D.s₀⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ (4*D.Θ)*1*(2*P) := mul_le_mul
      (mul_le_mul_of_nonneg_left hScale (by positivity [D.Theta_pos])) dsInv
      (inv_nonneg.mpr D.ray_scale_pos.le) (by positivity [D.Theta_pos])
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p36 zero_le_two) (by positivity [D.Theta_pos])
  have alphaSmall : D.amplitude ≤ Real.exp (-(z^4)/32) :=
    geom.amplitude_exponential.trans
      ((mul_le_mul_of_nonneg_right prefactor (Real.exp_pos _).le).trans first)
  have logAlpha : Real.log D.amplitude ≤ -(z^4)/32 := by
    have level := Real.log_le_log alphaPositive alphaSmall
    rwa [Real.log_exp] at level
  refine ⟨hL,hn,ξ,u,hu,pastBound,D,F,F₁,Z,Z₁,properties,dsInv,?_,?_,absolute,alphaPositive,logAlpha⟩
  · intro a τ ht
    let g := 1/(4*D.σ)
    have hex : Real.exp (-g)*Real.exp g = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    have pay := mul_le_mul_of_nonneg_left geom.target_growth
      (show 0 ≤ (2*P^36)*Real.exp (-g) by positivity)
    calc
      _ ≤ (2*P^36)*D.s₀ := prev a τ ht
      _ = ((2*P^36)*Real.exp (-g))*(D.s₀*Real.exp g) := by
        rw [show ((2*P^36)*Real.exp (-g))*(D.s₀*Real.exp g) =
          ((2*P^36)*D.s₀)*(Real.exp (-g)*Real.exp g) by ring,hex,mul_one]
      _ ≤ ((2*P^36)*Real.exp (-g))*(4*D.Θ*D.targetSize) := pay
      _ = (4*D.Θ*(2*P^36)*Real.exp (-g))*D.targetSize := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right first geom.target_positive.le
  · intro a τ ht
    exact (div_le_iff₀ geom.target_positive).mp ((geom.early_size a τ ht).trans early)

theorem eventually_second_packet_actual_relative_size (Cnext CH : ℝ) (hNext : 0 ≤ Cnext) :
    ∀ᶠ z : ℝ in atTop, ∀ {μ U R Bflow seedTime absolute budget : ℝ}
      {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    0 < μ → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ →
    SecondPacketActualGeometryWithHistory child Φ Cnext CH →
    SecondPacketActualRelativeSize child Φ Cnext CH := by
  refine (eventually_second_packet_actual_relative_size_with_history Cnext CH hNext).mono ?_
  intro z pays μ U R Bflow seedTime absolute budget child Φ hμ mach window data history
  obtain ⟨hL,hn,ξ,u,amplitude,_past,geometry⟩ := pays hμ mach window data history
  exact ⟨hL,hn,ξ,u,amplitude,geometry⟩

end ChaplyginBlowup.Seed
