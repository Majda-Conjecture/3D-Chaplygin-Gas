import ChaplyginBlowup.FirstChildSlowGradientOnWindow
import ChaplyginBlowup.FirstChildSecondPacketAtSpatialCenter

/-! The true slow gradient on every particle of the next closed window.
The same matrix error is used in the shear identity and in the negative
compression test at the positive activation. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

def SecondPacketHistoryGradientAtActivation {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (ζ : ℝ) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let A := outerShearSize z 1
  let δ := (outerLayerFrequency z 0)^(-(1/4):ℝ)
  let CM := 64*Real.exp 6+3
  let L := μ*child.target
  (∀ (τ : Icc (0:ℝ) (μ*child.nextPacketStop)) (y : Space),
    let M := slowParticleVelocityGradient μ child.flow Φ (τ,y)
    ‖M‖ ≤ CM*A ∧ spatialMatrixFrobeniusNorm M ≤ 2*(CM*A)) ∧
  ∃ E : Space →L[ℝ] Space, ‖E‖ ≤ δ ∧ spatialMatrixFrobeniusNorm E ≤ δ ∧
    let R := child.parentGradient+E
    ‖R‖ ≤ ζ*A ∧ spatialMatrixFrobeniusNorm R ≤ ζ*A ∧ ⟪R child.normal,child.normal⟫_ℝ ≤ -1 ∧
    ∀ e : Space, slowParticleVelocityGradient μ child.flow Φ (L,0) e =
      (A*⟪child.normal,e⟫_ℝ) • child.amplitudeDirection+R e

theorem FirstChildSlowGradientOnWindow.on_next_particles
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)}
    (gradient : FirstChildSlowGradientOnWindow ray child) {R Bflow Cnext seedTime absolute budget ζ : ℝ}
    {Φ : ℝ → Space ≃ₜ Space} (hμ : 0 < μ) (hf : 1 ≤ outerLayerFrequency z 0)
    (window : FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext)
    (center : FirstChildSecondCenterData child (S/μ) R Bflow Cnext seedTime absolute budget ζ Φ) :
    SecondPacketHistoryGradientAtActivation child ζ Φ := by
  unfold SecondPacketHistoryGradientAtActivation
  intro A δ CM L
  obtain ⟨full,E,_center,_strength,size,array,split⟩ := gradient
  obtain ⟨positive,next,_,_,stop,inside,_⟩ := window
  have maxTime : μ*child.nextPacketStop ≤ S := by
    rw [mul_comm]
    exact (le_div_iff₀ hμ).mp inside.le
  have atL : L ∈ Icc 0 (μ*child.nextPacketStop) := ⟨(mul_pos hμ positive).le,
    mul_le_mul_of_nonneg_left (next.le.trans stop.le) hμ.le⟩
  have unitError : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hf (by norm_num)
  obtain ⟨negative,small,smallArray⟩ := center.2.1.2.2.2.2 (E L) (size.trans unitError)
  refine ⟨?_,E L,size,array,small,smallArray,negative,?_⟩
  · intro τ y M
    dsimp only [M]
    rw [slowParticleVelocityGradient_eq_scaled]
    exact full ⟨τ,τ.property.1,τ.property.2.trans maxTime⟩ (Φ (τ/μ) y)
  intro e
  have time : L/μ = child.target := by dsimp only [L]; field_simp [hμ.ne']
  have actual := center.2.2.2.1 L atL
  rw [time,split] at actual
  rw [actual]
  simp only [add_apply,smul_apply,smulRight_apply,innerSL_apply_apply,smul_smul]
  abel

end ChaplyginBlowup.Seed
