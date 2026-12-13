import ChaplyginBlowup.OuterPacketHistoryOnSeedClock
import ChaplyginBlowup.OuterCorrectedSlowVelocityGradient
import ChaplyginBlowup.RayHistoryActivationOnClosedInterval
import ChaplyginBlowup.RayParticleTerminalCoordinate
import ChaplyginBlowup.RayClosedHistoryAmplitudeExtension

/-! Normalized activation and forward propagation on the physical
particles of a positive outer layer. The chosen two-dimensional
coordinate is common to all labels, including the central trajectory. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev

/-- Extend the actual minimizing history, preserving its weak derivative,
endpoint form and uniqueness on the old closed interval. -/
theorem IsTransverseH1History.extend_amplitude {L S : ℝ} {hL : 0 < L}
    {M H : ℝ → Space →L[ℝ] Space} {hH : ContinuousOn H (Icc 0 L)}
    {m previous : ℝ → Space} {Y : Space}
    (history : IsTransverseH1History hL hH M m Y previous) (hLS : L ≤ S)
    (hM : ContinuousOn M (Icc 0 S))
    (hm : ∀ t ∈ Icc 0 S, HasDerivWithinAt m (-((M t).adjoint (m t))) (Icc 0 S) t)
    (nonzero : ∀ t ∈ Icc 0 S, m t ≠ 0) :
    ∃ u : ℝ → Space, EqOn u previous (Icc 0 L) ∧ IsTransverseH1History hL hH M m Y u ∧
      ∀ t ∈ Icc 0 S, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t ∧ ⟪m t,u t⟫_ℝ = 0 := by
  obtain ⟨ξ,w,initial,terminal,dξ,dprev,orth,tr,weak,boundary,unique⟩ := history
  obtain ⟨u,same,du,tangent⟩ := extend_amplitude_from_history_of_closed_rates hL hLS hM hm nonzero
    dprev (fun t ht => (orth t ht).2)
  have past : Icc (0:ℝ) L ⊆ Icc 0 S := Icc_subset_Icc_right hLS
  refine ⟨u,same,⟨ξ,w,initial,terminal,?_,fun t ht => du t (past ht),?_,tr,?_,?_,unique⟩,
    fun t ht => ⟨du t ht,tangent t ht⟩⟩
  · intro t ht
    simpa only [same ht] using dξ t ht
  · exact fun t ht => ⟨(orth t ht).1,tangent t (past ht)⟩
  · filter_upwards [weak,MeasureTheory.ae_restrict_mem (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        measurableSet_Ioc] with t wt ht
    rwa [same (Ioc_subset_Icc_self ht)]
  · intro η left tangency
    rw [same (show L ∈ Icc 0 L from ⟨hL.le,le_rfl⟩)]
    exact boundary η left tangency

end ChaplyginBlowup.Ray

namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

def outerPacketHistoryActionCost (CH : ℝ) : ℝ :=
  11*(2+outerPacketVelocityGradientCost+Real.sqrt CH)

theorem one_le_outerPacketHistoryActionCost (CH : ℝ) : 1 ≤ outerPacketHistoryActionCost CH := by
  unfold outerPacketHistoryActionCost
  linarith only [outerPacketVelocityGradientCost_pos,Real.sqrt_nonneg CH]

/-- The uncut amplitude on a specified set of particle maps with a
specified terminal coordinate. Its history and forward traces can be
used at other orders without choosing the amplitude again. -/
structure IsOuterPacketAmplitudeFamily {μ z : ℝ} {n : ℕ} (child : ExactOuterLayer μ z n)
    (Φ : ℝ → Space ≃ₜ Space) (CH : ℝ) (hL : 0 < μ*child.target)
    (m₀ : Space) (hn : m₀ ≠ 0) (ξT : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space) : Prop where
  endpoint_size : let C := outerPacketHistoryActionCost CH
    ‖velocityJacobian (slowParticleMap μ Φ) (μ*child.target,0) (fixedTransverseFrame m₀ hn ξT)‖ ≤
      8*(C+1)*(4*C*(C+1)+1)/outerShearSize z n
  center_tangent : ⟪u 0 (μ*child.target),child.amplitudeDirection⟫_ℝ = 1
  center_lower : -(8*(outerPacketHistoryActionCost CH+1)^2) ≤ ⟪u 0 (μ*child.target),child.normal⟫_ℝ
  center_upper : ⟪u 0 (μ*child.target),child.normal⟫_ℝ ≤ 0
  path : ∀ a : Space,
    let X := slowParticleMap μ Φ
    let L := μ*child.target
    let S := μ*child.nextPacketStop
    let Y := velocityJacobian X (L,a) (fixedTransverseFrame m₀ hn ξT)
    let M (t : ℝ) := slowParticleVelocityGradient μ child.flow Φ (t,a)
    let H (t : ℝ) := slowPressureSpatialHessian μ child.flow (t,Φ (t/μ) a)
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t,a)
    (∀ t ∈ Icc 0 S, m t ≠ 0 ∧ HasDerivWithinAt m (-((M t).adjoint (m t))) (Icc 0 S) t ∧
      HasDerivAt (u a) (amplitudeRhs (M t) (m t) (u a t)) t ∧ ⟪m t,u a t⟫_ℝ = 0) ∧
    ∃ hH : ContinuousOn H (Icc 0 L), IsTransverseH1History hL hH M m Y (u a)

/-- The terminal coordinate and amplitude family are chosen once for
the physical activation normal of this exact layer. -/
def OuterPacketNormalizedAmplitude {μ z : ℝ} {n : ℕ} (child : ExactOuterLayer μ z n)
    (Φ : ℝ → Space ≃ₜ Space) (CH : ℝ) : Prop :=
  let X := slowParticleMap μ Φ
  let L := μ*child.target
  let normal := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector X (L,0) normal
  ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξT : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
    IsOuterPacketAmplitudeFamily child Φ CH hL m₀ hn ξT u

/-- The sign and size of the true center remainder select the normalized
history at label zero. Its canonical terminal coordinate determines all
other histories, which continue on the same closed particle family. -/
theorem OuterPacketPositiveRayHistory.normalized_forward_amplitude
    {μ z seedTime CH U R B Cnext : ℝ} {n : ℕ}
    {child : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space}
    (history : OuterPacketPositiveRayHistory child seedTime (CH*outerShearSize z n*outerShearSize z (n+1)) Φ)
    (window : OuterParentOnNextWindow child U R B Cnext Φ) (hμ : 0 < μ) (hCH : 0 ≤ CH)
    (oneA : 1 ≤ outerShearSize z (n+1)) (oldOrder : outerShearSize z n ≤ outerShearSize z (n+1))
    (hTime : (μ*child.target)⁻¹ ≤ outerShearSize z (n+1))
    (global : OuterClosedSlowVelocityGradient μ U (outerShearSize z (n+1)) child.flow)
    {rem : Space →L[ℝ] Space}
    (shear : ∀ e, slowParticleVelocityGradient μ child.flow Φ (μ*child.target,0) e =
      (outerShearSize z (n+1)*⟪child.normal,e⟫_ℝ) • child.amplitudeDirection+rem e)
    (negative : ⟪rem child.normal,child.normal⟫_ℝ < 0)
    (small : ‖rem‖ ≤ outerShearSize z (n+1)/(16*(outerPacketHistoryActionCost CH+1))) :
    OuterPacketNormalizedAmplitude child Φ CH := by
  classical
  unfold OuterPacketNormalizedAmplitude
  intro X L normal m₀
  let S := μ*child.nextPacketStop
  let C := outerPacketHistoryActionCost CH
  let A := outerShearSize z (n+1)
  let Aold := outerShearSize z n
  let CM := outerPacketVelocityGradientCost
  let M (a : Space) (t : ℝ) := slowParticleVelocityGradient μ child.flow Φ (t,a)
  let H (a : Space) (t : ℝ) := slowPressureSpatialHessian μ child.flow (t,Φ (t/μ) a)
  let m (a : Space) (t : ℝ) := transportedPhaseCovector X m₀ (t,a)
  have hA : 0 < A := zero_lt_one.trans_le oneA
  have hCM : 0 ≤ CM := outerPacketVelocityGradientCost_pos.le
  obtain ⟨action,full,short,_,_,normalAt,hn,family⟩ := history
  obtain ⟨hL,_,_,_,coercive⟩ := action
  obtain ⟨_,_,matrix⟩ := short
  have hLS : L ≤ S := mul_le_mul_of_nonneg_left (window.advance.le.trans window.target_before_stop.le) hμ.le
  have capM (t : ℝ) (ht : t ∈ Icc 0 L) : ‖M 0 t‖ ≤ CM*A := by
    have time : t/μ ≤ child.target := (div_le_iff₀ hμ).mpr (by simpa only [L,mul_comm μ] using ht.2)
    have inside := window.advance.le.trans (window.target_before_stop.le.trans window.stop_inside.le)
    dsimp only [M]
    rw [slowParticleVelocityGradient_eq_scaled]
    exact (global ⟨t/μ,div_nonneg ht.1 hμ.le,time.trans inside⟩ (Φ (t/μ) 0)).1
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
  have crossP : ⟪normal,child.normal⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (EulerPacketMovingFrame.inner_cross_first _ _)
  have crossQ : ⟪normal,child.amplitudeDirection⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (EulerPacketMovingFrame.inner_cross_second _ _)
  have planeP : ⟪m 0 L,child.normal⟫_ℝ = 0 := by
    change ⟪transportedPhaseCovector X m₀ (L,0),child.normal⟫_ℝ = 0
    rw [normalAt,real_inner_smul_left,crossP,mul_zero]
  have planeQ : ⟪m 0 L,child.amplitudeDirection⟫_ℝ = 0 := by
    change ⟪transportedPhaseCovector X m₀ (L,0),child.amplitudeDirection⟫_ℝ = 0
    rw [normalAt,real_inner_smul_left,crossQ,mul_zero]
  obtain ⟨Y,tangent,Ybound,normalized⟩ := exists_transverseHistoryH1_activation_of_closed_rates
    hL hA (one_le_outerPacketHistoryActionCost CH) (mul_nonneg hCM hA.le) (mul_nonneg hCH (sq_nonneg A))
    price hH (fun t ht => (bound t ht).1) (fun t ht => (matrix 0 t ht).2.2.2.2.1)
    (fun t ht => ((matrix 0 t ht).2.2.2.2.2 m₀ hn).2.2) (fun t ht => ((matrix 0 t ht).2.2.2.2.2 m₀ hn).2.1)
    (fun w hw => (energy w hw).1) capM capH child.normal child.amplitudeDirection planeP planeQ
    child.normalUnit child.amplitudeUnit child.perpendicular rem shear negative small
  let Q := fixedTransverseFrame m₀ hn
  have onto (y : Space) (hy : ⟪m₀,y⟫_ℝ = 0) : ∃ x, Q x = y := by
    change y ∈ Set.range Q
    rw [range_fixedTransverseFrame]
    exact hy
  let ξT := Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (L,0) Y)
  let endpoint (a : Space) := velocityJacobian X (L,a) (Q ξT)
  have terminal : endpoint 0 = Y :=
    (particleFlow_terminal_coordinate Q onto (matrix 0 L ⟨hL.le,le_rfl⟩).1 tangent).1
  let normalization (v : Space) := ⟪v,child.amplitudeDirection⟫_ℝ = 1 ∧
    -(8*(C+1)^2) ≤ ⟪v,child.normal⟫_ℝ ∧ ⟪v,child.normal⟫_ℝ ≤ 0
  have minimum (a : Space) : ∃ h : ContinuousOn (H a) (Icc 0 L),
      TransverseH1HistoryWithTerminalAmplitude hL h (M a) (m a) (endpoint a) (fun v => a = 0 → normalization v) := by
    by_cases ha : a = 0
    · subst a
      rw [terminal]
      obtain ⟨u,historyU,value⟩ := normalized
      exact ⟨hH,u,historyU,fun _ => value⟩
    · obtain ⟨h,_,minimizes⟩ := family.2 a
      exact ⟨h,(minimizes ξT).with_terminal_amplitude (fun _ eq => (ha eq).elim)⟩
  have path (a : Space) : ∃ u : ℝ → Space,
      (a = 0 → normalization (u L)) ∧
      (∀ t ∈ Icc 0 S, m a t ≠ 0 ∧ HasDerivWithinAt (m a) (-((M a t).adjoint (m a t))) (Icc 0 S) t ∧
        HasDerivAt u (amplitudeRhs (M a t) (m a t) (u t)) t ∧ ⟪m a t,u t⟫_ℝ = 0) ∧
      ∃ h : ContinuousOn (H a) (Icc 0 L), IsTransverseH1History hL h (M a) (m a) (endpoint a) u := by
    obtain ⟨h,previous,minimizes,value⟩ := minimum a
    have rates (t : ℝ) (ht : t ∈ Icc 0 S) := (full.2.2 a t ht).2.2.2.2.2 m₀ hn
    obtain ⟨u,same,minU,du⟩ := minimizes.extend_amplitude hLS
      (fun t ht => (full.2.2 a t ht).2.2.2.2.1.continuousWithinAt)
      (fun t ht => (rates t ht).2.2) (fun t ht => (rates t ht).2.1)
    exact ⟨u,by rwa [same (show L ∈ Icc 0 L from ⟨hL.le,le_rfl⟩)],
      fun t ht => ⟨(rates t ht).2.1,(rates t ht).2.2,du t ht⟩,h,minU⟩
  choose u hu using path
  obtain ⟨along,lower,upper⟩ := (hu 0).1 rfl
  refine ⟨hL,hn,ξT,u,?_,along,lower,upper,fun a => (hu a).2⟩
  change ‖endpoint 0‖ ≤ _
  rwa [terminal]

end ChaplyginBlowup.Seed
