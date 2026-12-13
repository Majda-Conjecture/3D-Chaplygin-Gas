import ChaplyginBlowup.FirstChildSecondHistoryGradient
import ChaplyginBlowup.RayHistoryActivationOnClosedInterval
import ChaplyginBlowup.RayParticleTerminalCoordinate

/-! A single two-dimensional terminal coordinate for the second packet.
The history minimizer at label zero has the required normalization in
the actual first child's frame. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

def secondPacketHistoryActionConstant (CH : ℝ) : ℝ :=
  11*(2+(64*Real.exp 6+3)+Real.sqrt CH)

def FirstChildNormalizedSecondHistory {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) (CH : ℝ) : Prop :=
  let X := slowParticleMap μ Φ
  let L := μ*child.target
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector X (L,0) n
  let A := outerShearSize z 1
  let C := secondPacketHistoryActionConstant CH
  ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξT : EuclideanSpace ℝ (Fin 2)),
    let R := fixedTransverseFrame m₀ hn
    let Y (a : Space) := velocityJacobian X (L,a) (R ξT)
    ‖Y 0‖ ≤ 8*(C+1)*(4*C*(C+1)+1)/A ∧
    ∀ a : Space,
      let M (τ : ℝ) := slowParticleVelocityGradient μ child.flow Φ (τ,a)
      let H (τ : ℝ) := slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) a)
      let m (τ : ℝ) := transportedPhaseCovector X m₀ (τ,a)
      ∃ hH : ContinuousOn H (Icc 0 L), TransverseH1HistoryWithTerminalAmplitude hL hH M m (Y a)
        (fun u => a = 0 → ⟪u,child.amplitudeDirection⟫_ℝ = 1 ∧
          -(8*(C+1)^2) ≤ ⟪u,child.normal⟫_ℝ ∧ ⟪u,child.normal⟫_ℝ ≤ 0)

set_option maxRecDepth 13000 in
set_option maxHeartbeats 16000000 in
theorem FirstChildSecondCenterData.normalized_second_packet_history
    {μ z U R Bflow Cnext seedTime CH budget ζ : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (hCH : 0 ≤ CH) (hζ : ζ ≤ (16*(secondPacketHistoryActionConstant CH+1))⁻¹)
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime
      (CH*outerShearSize z 0*outerShearSize z 1) budget ζ Φ)
    (gradient : SecondPacketHistoryGradientAtActivation child ζ Φ) :
    FirstChildNormalizedSecondHistory child Φ CH := by
  unfold FirstChildNormalizedSecondHistory
  intro X L n m₀ A C
  let Aold := outerShearSize z 0
  let CM := 64*Real.exp 6+3
  let M (a : Space) (τ : ℝ) := slowParticleVelocityGradient μ child.flow Φ (τ,a)
  let H (a : Space) (τ : ℝ) := slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) a)
  let m (a : Space) (τ : ℝ) := transportedPhaseCovector X m₀ (τ,a)
  obtain ⟨_,oneOld,oldOrder,hTime,remainderBudget⟩ := center.2.1
  have oneA : 1 ≤ A := oneOld.trans oldOrder
  have hA : 0 < A := zero_lt_one.trans_le oneA
  have hCM : 0 ≤ CM := by dsimp only [CM]; positivity
  have hC : 1 ≤ C := by
    change 1 ≤ 11*(2+CM+Real.sqrt CH)
    linarith only [hCM,Real.sqrt_nonneg CH]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,action,_,ray⟩ := center.1
  obtain ⟨_,short,_,_,normal,hn,family⟩ := ray
  obtain ⟨hL,_,_,_,coercive⟩ := action
  obtain ⟨_,_,matrix⟩ := short
  obtain ⟨_familyTime,paths⟩ := family
  obtain ⟨Mbound,E,_Eop,_Earray,small,_array,negative,shear⟩ := gradient
  let rem := child.parentGradient+E
  have small' : ‖rem‖ ≤ A/(16*(C+1)) := small.trans
    ((mul_le_mul_of_nonneg_right hζ hA.le).trans_eq (by rw [div_eq_mul_inv,mul_comm]))
  have interval : Icc (0:ℝ) L ⊆ Icc 0 (μ*child.nextPacketStop) :=
    Icc_subset_Icc_right (mul_le_mul_of_nonneg_left (window.2.1.le.trans window.2.2.2.2.1.le) hμ.le)
  have capM (t : ℝ) (ht : t ∈ Icc 0 L) : ‖M 0 t‖ ≤ CM*A := (Mbound ⟨t,interval ht⟩ 0).1
  obtain ⟨hH,bound,energy⟩ := coercive (0:Space)
  have capH (t : ℝ) (ht : t ∈ Icc 0 L) : ‖H 0 t‖ ≤ CH*A^2 := calc
    _ ≤ CH*Aold*A := (bound t ht).2.1
    _ ≤ CH*A^2 := by
      rw [pow_two,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left oldOrder hCH) hA.le
  have price : 11*(L⁻¹+1+CM*A+Real.sqrt (CH*A^2)) ≤ C*A := by
    change _ ≤ (11*(2+CM+Real.sqrt CH))*A
    rw [Real.sqrt_mul hCH,Real.sqrt_sq hA.le]
    nlinarith only [hTime,oneA]
  have crossP : ⟪EulerPacketCrossProduct.cross child.normal child.amplitudeDirection,child.normal⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (EulerPacketMovingFrame.inner_cross_first _ _)
  have crossQ : ⟪EulerPacketCrossProduct.cross child.normal child.amplitudeDirection,child.amplitudeDirection⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (EulerPacketMovingFrame.inner_cross_second _ _)
  have planeP : ⟪m 0 L,child.normal⟫_ℝ = 0 := by
    change ⟪transportedPhaseCovector X m₀ (L,0),child.normal⟫_ℝ = 0
    rw [normal,real_inner_smul_left,crossP,mul_zero]
  have planeQ : ⟪m 0 L,child.amplitudeDirection⟫_ℝ = 0 := by
    change ⟪transportedPhaseCovector X m₀ (L,0),child.amplitudeDirection⟫_ℝ = 0
    rw [normal,real_inner_smul_left,crossQ,mul_zero]
  obtain ⟨Y,hY,Ybound,normalized⟩ := exists_transverseHistoryH1_activation_of_closed_rates
    hL hA hC (mul_nonneg hCM hA.le) (mul_nonneg hCH (sq_nonneg A)) price hH
    (fun t ht => (bound t ht).1) (fun t ht => (matrix 0 t ht).2.2.2.2.1)
    (fun t ht => ((matrix 0 t ht).2.2.2.2.2 m₀ hn).2.2)
    (fun t ht => ((matrix 0 t ht).2.2.2.2.2 m₀ hn).2.1)
    (fun w hw => (energy w hw).1) capM capH child.normal child.amplitudeDirection planeP planeQ
    child.normalUnit child.amplitudeUnit child.perpendicular rem shear
    (negative.trans_lt (by norm_num)) small'
  let Q := fixedTransverseFrame m₀ hn
  have onto (y : Space) (hy : ⟪m₀,y⟫_ℝ = 0) : ∃ x, Q x = y := by
    change y ∈ Set.range Q
    rw [range_fixedTransverseFrame]
    exact hy
  let ξT := Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (L,0) Y)
  have terminal : velocityJacobian X (L,0) (Q ξT) = Y :=
    (particleFlow_terminal_coordinate Q onto (matrix 0 L ⟨hL.le,le_rfl⟩).1 hY).1
  refine ⟨hL,hn,ξT,?_,?_⟩
  · change ‖velocityJacobian X (L,0) (Q ξT)‖ ≤ _
    rwa [terminal]
  intro a
  by_cases ha : a = 0
  · subst a
    refine ⟨hH,?_⟩
    change TransverseH1HistoryWithTerminalAmplitude hL hH (M 0) (m 0)
      (velocityJacobian X (L,0) (Q ξT)) _
    rw [terminal]
    obtain ⟨u,history,norm⟩ := normalized
    exact ⟨u,history,fun _ => norm⟩
  · obtain ⟨continuous,_,minimum⟩ := paths a
    exact ⟨continuous,(minimum ξT).with_terminal_amplitude (fun _ e => (ha e).elim)⟩

end ChaplyginBlowup.Seed
