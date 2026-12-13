import ChaplyginBlowup.FirstChildSecondForwardAmplitude
import ChaplyginBlowup.ClosedSlowRayHistoryAmplitudeBound
import ChaplyginBlowup.NextPacketLowSpatialDerivatives

/-! Read the quantitative label comparison from the single normalized
second-packet family on the already chosen first exact child. -/

noncomputable section
open Set ContinuousLinearMap
namespace ChaplyginBlowup.Seed
open Acoustic Ray

def secondPacketLowCoefficientCap (μ z Cnext : ℝ) : ℝ :=
  let J := 36*Real.exp ((3:ℝ)^16*(Cnext*(outerFastScale z 2)^(7/16:ℝ)))
  4*(1+μ⁻¹)^2*(1+J)^3

def secondPacketHistoryLabelCap (μ z Cnext CH : ℝ) : ℝ :=
  let C := secondPacketHistoryActionConstant CH
  let B := secondPacketLowCoefficientCap μ z Cnext
  2+B*(1+8*(C+1)*(4*C*(C+1)+1))+Real.exp z

set_option maxHeartbeats 17500000 in
theorem FirstChildSecondRayParticleData.low_label_coefficients
    {μ z U R Bflow Cnext seedTime absolute budget : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (data : FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ) :
    SlowRayLabelCoefficientBounds μ child.nextPacketStop (secondPacketLowCoefficientCap μ z Cnext) child.flow Φ := by
  obtain ⟨_,_,_,_,regular,smoothX,_,_,_,classes,_,_,_⟩ := data
  have measured := (classes 1 le_rfl).low_spatial_derivatives
  exact closed_slow_ray_label_coefficients hμ (by positivity) window.2.2.2.2.2.2.2.1 smoothX
    regular.jacobian_isUnit measured

set_option maxHeartbeats 18500000 in
theorem FirstChildSecondForwardAmplitude.exists_closed_history_budgets
    {μ z U R Bflow Cnext seedTime absolute budget CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (hz : 1 ≤ z) (clock : μ*child.target = outerSlowWidth z 0)
    (time : (outerSlowWidth z 0)⁻¹ ≤ outerShearSize z 1)
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (data : FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ)
    (amplitude : FirstChildSecondForwardAmplitude child Φ CH) :
    let X := slowParticleMap μ Φ
    let L := μ*child.target
    let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
    let m₀ := particleFlowActivationCovector X (L,0) n
    let P := secondPacketHistoryLabelCap μ z Cnext CH
    2 ≤ P ∧ SlowRayLabelCoefficientBounds μ child.nextPacketStop P child.flow Φ ∧
    ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u ∧
      (∀ a b τ, τ ∈ Icc 0 L → ‖u b τ-u a τ‖ ≤ P^34*‖b-a‖) ∧
      ∀ a τ, τ ∈ Icc 0 L → ‖u a τ‖ ≤ P^34 := by
  intro X L n m₀ P
  let B := secondPacketLowCoefficientCap μ z Cnext
  let C := secondPacketHistoryActionConstant CH
  let Cterminal := 8*(C+1)*(4*C*(C+1)+1)
  have hC : 0 ≤ C := by
    unfold C secondPacketHistoryActionConstant
    positivity
  have hCt : 0 ≤ Cterminal := by dsimp only [Cterminal]; positivity
  have hB : 0 ≤ B := by unfold B secondPacketLowCoefficientCap; positivity
  have hA : 1 ≤ Real.exp z := Real.one_le_exp (zero_le_one.trans hz)
  have hp : 2 ≤ P := by
    change 2 ≤ 2+B*(1+Cterminal)+Real.exp z
    exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (Real.exp_pos z).le)
  have hBP : B ≤ P := by
    change B ≤ 2+B*(1+Cterminal)+Real.exp z
    nlinarith only [hB,hCt,mul_nonneg hB hCt,Real.exp_pos z]
  have htP : L⁻¹ ≤ P := by
    change (μ*child.target)⁻¹ ≤ 2+B*(1+Cterminal)+Real.exp z
    rw [clock]
    exact time.trans (le_add_of_nonneg_left (by positivity))
  have positive : 0 < L := mul_pos hμ window.1
  have hL₁ : L ≤ 1 := by
    change μ*child.target ≤ 1
    rw [clock]
    exact inv_le_one_of_one_le₀ (show 1 ≤ (z^4)^498 by exact one_le_pow₀ (one_le_pow₀ hz))
  have last : L ≤ μ*child.nextPacketStop :=
    mul_le_mul_of_nonneg_left (window.2.1.le.trans window.2.2.2.2.1.le) hμ.le
  have hbounds := data.low_label_coefficients hμ window
  have hbounds' : SlowRayLabelCoefficientBounds μ child.nextPacketStop P child.flow Φ := by
    intro τ ht
    obtain ⟨norms,diffs⟩ := hbounds τ ht
    refine ⟨fun a => ?_,fun a b => ?_⟩
    · obtain ⟨hf,hg,hm,hfm,hh⟩ := norms a
      exact ⟨hf.trans hBP,hg.trans hBP,hm.trans hBP,hfm.trans hBP,hh.trans hBP⟩
    · obtain ⟨hf,hg,hm,hfm,hh⟩ := diffs a b
      have h := mul_le_mul_of_nonneg_right hBP (norm_nonneg (b-a))
      exact ⟨hf.trans h,hg.trans h,hm.trans h,hfm.trans h,hh.trans h⟩
  obtain ⟨hL,hn,ξ,hY,u,hu⟩ := amplitude
  obtain ⟨_,_,_,_,_,_,_,_,_,_,action,_,_,rates,_,_,_,_⟩ := data
  let Q := fixedTransverseFrame m₀ hn
  let F := velocityJacobian X (L,0)
  let G := inverseFlowJacobian X (L,0)
  let Y := F (Q ξ)
  have unit := (rates.2.2 (0:Space) L ⟨positive.le,le_rfl⟩).1
  have recover : G Y = Q ξ := congrArg (fun A : Space →L[ℝ] Space => A (Q ξ))
    (Ring.inverse_mul_cancel F unit)
  have hG : ‖G‖ ≤ B := ((hbounds L ⟨positive.le,last⟩).1 0).2.1
  have hEndpoint : ‖Y‖ ≤ Cterminal := (show ‖Y‖ ≤ Cterminal/Real.exp z from hY).trans
    (div_le_self hCt hA)
  have hξ : ‖ξ‖ ≤ P := calc
    _ = ‖G Y‖ := by rw [recover,Q.norm_map]
    _ ≤ B*Cterminal := (G.le_opNorm Y).trans (mul_le_mul hG hEndpoint (norm_nonneg Y) hB)
    _ ≤ P := by
      change B*Cterminal ≤ 2+B*(1+Cterminal)+Real.exp z
      linarith only [hB,Real.exp_pos z]
  refine ⟨hp,hbounds',hL,hn,ξ,u,hu,?_,?_⟩
  · exact closed_slow_ray_history_label_comparison hL last hL₁ hp htP rates action hbounds' hn ξ hξ u
      (fun a => (hu a).2.2)
  · intro a
    exact closed_slow_ray_history_amplitude_bound hL last hL₁ hp htP rates action hbounds' hn ξ hξ a (u a)
      (hu a).2.2

theorem FirstChildSecondForwardAmplitude.exists_closed_label_comparison
    {μ z U R Bflow Cnext seedTime absolute budget CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (hz : 1 ≤ z) (clock : μ*child.target = outerSlowWidth z 0)
    (time : (outerSlowWidth z 0)⁻¹ ≤ outerShearSize z 1)
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (data : FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ)
    (amplitude : FirstChildSecondForwardAmplitude child Φ CH) :
    let X := slowParticleMap μ Φ
    let L := μ*child.target
    let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
    let m₀ := particleFlowActivationCovector X (L,0) n
    let P := secondPacketHistoryLabelCap μ z Cnext CH
    2 ≤ P ∧ SlowRayLabelCoefficientBounds μ child.nextPacketStop P child.flow Φ ∧
    ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u ∧
      ∀ a b τ, τ ∈ Icc 0 L → ‖u b τ-u a τ‖ ≤ P^34*‖b-a‖ := by
  obtain ⟨hp,coeff,hL,hn,ξ,u,hu,label,_⟩ := amplitude.exists_closed_history_budgets hμ hz clock time window data
  exact ⟨hp,coeff,hL,hn,ξ,u,hu,label⟩

end ChaplyginBlowup.Seed
