import ChaplyginBlowup.FirstChildSecondHistoryNormalized
import ChaplyginBlowup.RayClosedHistoryAmplitudeExtension

/-! The second packet's transverse amplitude on the full next closed
window. Its restriction to the positive history is the actual minimizer's
velocity and has the selected common terminal coordinate. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

/-- A prescribed family keeps the actual first child's transported
phase, transverse endpoint coordinate, amplitude and histories together. -/
def IsSecondPacketAmplitudeFamily {μ z CH : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) {hL : 0 < μ*child.target}
    (m₀ : Space) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2))
    (u : Space → ℝ → Space) : Prop :=
  let X := slowParticleMap μ Φ
  let L := μ*child.target
  let S := μ*child.nextPacketStop
  let C := secondPacketHistoryActionConstant CH
  let Q := fixedTransverseFrame m₀ hn
  ∀ a : Space,
    let Y := velocityJacobian X (L,a) (Q ξ)
    let M (τ : ℝ) := slowParticleVelocityGradient μ child.flow Φ (τ,a)
    let H (τ : ℝ) := slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) a)
    let m (τ : ℝ) := transportedPhaseCovector X m₀ (τ,a)
    (∀ t ∈ Icc 0 S, m t ≠ 0 ∧
      HasDerivWithinAt m (-((M t).adjoint (m t))) (Icc 0 S) t ∧
      HasDerivAt (u a) (amplitudeRhs (M t) (m t) (u a t)) t ∧ ⟪m t,u a t⟫_ℝ = 0) ∧
    (a = 0 → ⟪u a L,child.amplitudeDirection⟫_ℝ = 1 ∧
      -(8*(C+1)^2) ≤ ⟪u a L,child.normal⟫_ℝ ∧ ⟪u a L,child.normal⟫_ℝ ≤ 0) ∧
    ∃ hH : ContinuousOn H (Icc 0 L), IsTransverseH1History hL hH M m Y (u a)

def FirstChildSecondForwardAmplitude {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) (CH : ℝ) : Prop :=
  let X := slowParticleMap μ Φ
  let L := μ*child.target
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector X (L,0) n
  let A := outerShearSize z 1
  let C := secondPacketHistoryActionConstant CH
  ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξT : EuclideanSpace ℝ (Fin 2)),
    let Q := fixedTransverseFrame m₀ hn
    let Y (a : Space) := velocityJacobian X (L,a) (Q ξT)
    ‖Y 0‖ ≤ 8*(C+1)*(4*C*(C+1)+1)/A ∧
    ∃ u : Space → ℝ → Space, IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξT u

theorem FirstChildNormalizedSecondHistory.extend_to_window
    {μ z U R Bflow Cnext seedTime absolute budget ζ CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ)
    (normalized : FirstChildNormalizedSecondHistory child Φ CH) :
    FirstChildSecondForwardAmplitude child Φ CH := by
  classical
  unfold FirstChildSecondForwardAmplitude
  intro X L n m₀ A C
  let S := μ*child.nextPacketStop
  obtain ⟨hL,hn,ξT,hY,history⟩ := normalized
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,full,_⟩ := center.1
  obtain ⟨_,_,rates⟩ := full
  have hLS : L ≤ S := mul_le_mul_of_nonneg_left (window.2.1.le.trans window.2.2.2.2.1.le) hμ.le
  have past : Icc (0:ℝ) L ⊆ Icc 0 S := Icc_subset_Icc_right hLS
  have last : L ∈ Icc 0 L := ⟨hL.le,le_rfl⟩
  let Q := fixedTransverseFrame m₀ hn
  let Y (a : Space) := velocityJacobian X (L,a) (Q ξT)
  let M (a : Space) (t : ℝ) := slowParticleVelocityGradient μ child.flow Φ (t,a)
  let H (a : Space) (t : ℝ) := slowPressureSpatialHessian μ child.flow (t,Φ (t/μ) a)
  let m (a : Space) (t : ℝ) := transportedPhaseCovector X m₀ (t,a)
  have path (a : Space) : ∃ u : ℝ → Space,
      (∀ t ∈ Icc 0 S, m a t ≠ 0 ∧ HasDerivWithinAt (m a) (-((M a t).adjoint (m a t))) (Icc 0 S) t ∧
        HasDerivAt u (amplitudeRhs (M a t) (m a t) (u t)) t ∧ ⟪m a t,u t⟫_ℝ = 0) ∧
      (a = 0 → ⟪u L,child.amplitudeDirection⟫_ℝ = 1 ∧
        -(8*(C+1)^2) ≤ ⟪u L,child.normal⟫_ℝ ∧ ⟪u L,child.normal⟫_ℝ ≤ 0) ∧
      ∃ hH : ContinuousOn (H a) (Icc 0 L), IsTransverseH1History hL hH (M a) (m a) (Y a) u := by
    obtain ⟨hH,previous,minimum,normalization⟩ := history a
    obtain ⟨ξ,w,initial,terminal,dξ,dprev,orth,tr,weak,boundary,unique⟩ := minimum
    have hM : ContinuousOn (M a) (Icc 0 S) := fun t ht =>
      ((rates a t ht).2.2.2.2.1).continuousWithinAt
    have rayRate' (t : ℝ) (ht : t ∈ Icc 0 S) :=
      (rates a t ht).2.2.2.2.2 m₀ hn
    obtain ⟨u,same,du,tangent⟩ := extend_amplitude_from_history_of_closed_rates hL hLS hM
      (fun t ht => (rayRate' t ht).2.2) (fun t ht => (rayRate' t ht).2.1)
      dprev (fun t ht => (orth t ht).2)
    refine ⟨u,fun t ht => ⟨(rayRate' t ht).2.1,(rayRate' t ht).2.2,du t ht,tangent t ht⟩,
      by simpa only [same last] using normalization,hH,ξ,w,initial,terminal,?_,?_,?_,tr,?_,?_,unique⟩
    · intro t ht
      simpa only [same ht] using dξ t ht
    · exact fun t ht => du t (past ht)
    · intro t ht
      exact ⟨(orth t ht).1,tangent t (past ht)⟩
    · filter_upwards [weak,MeasureTheory.ae_restrict_mem (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        measurableSet_Ioc] with t wt ht
      rwa [same (Ioc_subset_Icc_self ht)]
    · intro η left tangency
      change historyForm hL hH w η =
        ⟪M a L (Y a)+u L,trace hL η (rightEndpoint hL.le)⟫
      rw [same last]
      exact boundary η left tangency
  choose u hu using path
  exact ⟨hL,hn,ξT,hY,u,hu⟩

end ChaplyginBlowup.Seed
