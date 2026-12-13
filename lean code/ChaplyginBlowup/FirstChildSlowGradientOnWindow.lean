import ChaplyginBlowup.FirstChildActualVelocityGradient

/-! The first child's slow-time gradient on the full spatial domain
and its center decomposition in the previous packet's actual frame. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace EulerPacketNormalizedPrimary
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

def FirstChildSlowGradientOnWindow {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v))
    (child : ExactOuterLayer μ z 1) : Prop :=
  let D := ray.data
  let A := outerShearSize z 1
  let δ := (outerLayerFrequency z 0)^(-(1/4):ℝ)
  let CM := 64*Real.exp 6+3
  (∀ (τ : Icc (0:ℝ) S) (x : Space),
    let M := μ⁻¹ • fderiv ℝ (child.flow.v (τ/μ)) x
    ‖M‖ ≤ CM*A ∧ spatialMatrixFrobeniusNorm M ≤ 2*(CM*A)) ∧
  ∃ E : ℝ → Space →L[ℝ] Space,
    (∀ τ ∈ Icc 0 S,
      let P := (innerSL ℝ (unit (D.r D.center τ))).smulRight (unit (D.w D.center τ))
      ‖E τ‖ ≤ δ ∧ spatialMatrixFrobeniusNorm (E τ) ≤ δ ∧
        μ⁻¹ • fderiv ℝ (child.flow.v (τ/μ)) 0 =
          μ⁻¹ • fderiv ℝ (old.flow.v (τ/μ)) 0+ray.centerShearHeight τ • P+E τ) ∧
    let L := μ*child.target
    ray.centerShearHeight L = A ∧
      ‖E L‖ ≤ δ ∧ spatialMatrixFrobeniusNorm (E L) ≤ δ ∧
      μ⁻¹ • fderiv ℝ (child.flow.v child.target) 0 =
        child.parentGradient+A • (innerSL ℝ child.normal).smulRight child.amplitudeDirection+E L

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem IsFirstPacketExactOuterChild.slow_gradient_on_window
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b N : ℕ} {hb : 6 ≤ b}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
    (cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter
      ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (leading : FirstOuterPacketLeadingProfilesOn ray (fun w => (old.flow.ρ w.1 w.2)⁻¹) N a V)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (height : ray.data.hchild = outerShearSize z 1)
    (gradient : FirstChildSpatialVelocityGradient ray child a) : FirstChildSlowGradientOnWindow ray child := by
  unfold FirstChildSlowGradientOnWindow
  intro D A δ CM
  let I := Icc (0:ℝ) (S/μ)
  let freq := outerLayerFrequency z 0
  let E (τ : ℝ) := μ⁻¹ • (fderiv ℝ (child.flow.v (τ/μ)) 0-
    fderiv ℝ (old.flow.v (τ/μ)) 0-ray.principalVelocityGradient freq a (τ/μ,0))
  have physical {τ : ℝ} (hτ : τ ∈ Icc 0 S) : τ/μ ∈ I :=
    ⟨div_nonneg hτ.1 hμ.le,div_le_div_of_nonneg_right hτ.2 hμ.le⟩
  have reparam (τ : ℝ) : μ*(τ/μ) = τ := by field_simp [hμ.ne']
  obtain ⟨target,frame⟩ := leading.center_shear_of_leading_profile (freq := freq) hℓ hℓ₁
  have atCenter (τ : ℝ) (hτ : τ ∈ Icc 0 S) :
      let P := (innerSL ℝ (unit (D.r D.center τ))).smulRight (unit (D.w D.center τ))
      ‖E τ‖ ≤ δ ∧ spatialMatrixFrobeniusNorm (E τ) ≤ δ ∧
        μ⁻¹ • fderiv ℝ (child.flow.v (τ/μ)) 0 =
          μ⁻¹ • fderiv ℝ (old.flow.v (τ/μ)) 0+ray.centerShearHeight τ • P+E τ := by
    intro P
    let t : I := ⟨τ/μ,physical hτ⟩
    obtain ⟨size,array,split,_,_⟩ := gradient t 0
    refine ⟨size,array,?_⟩
    have fast : ray.principalVelocityGradient freq a (τ/μ,0) = (μ*ray.centerShearHeight τ) • P := by
      simpa only [t,reparam] using frame t
    change μ⁻¹ • fderiv ℝ (child.flow.v (τ/μ)) 0 =
      μ⁻¹ • fderiv ℝ (old.flow.v (τ/μ)) 0+μ⁻¹ • ray.principalVelocityGradient freq a (τ/μ,0)+E τ at split
    rwa [fast,smul_smul,← mul_assoc,inv_mul_cancel₀ hμ.ne',one_mul] at split
  refine ⟨fun τ x => ?_,E,atCenter,?_⟩
  · exact (gradient ⟨τ/μ,physical τ.property⟩ x).2.2.2
  intro L
  have time : L = D.targetTime := by dsimp only [L]; rw [cert.1,reparam]
  have source : D.targetTime ∈ Icc (0:ℝ) S := by rw [← ray.window]; exact D.target_time_mem
  have atL := atCenter L (time ▸ source)
  have ht : L/μ = child.target := by dsimp only [L]; field_simp [hμ.ne']
  have strength : ray.centerShearHeight L = A := time ▸ target.trans height
  refine ⟨strength,atL.1,atL.2.1,?_⟩
  have p : unit (D.r D.center L) = child.normal := time ▸ cert.2.2.2.2.1.symm
  have qdir : unit (D.w D.center L) = child.amplitudeDirection := time ▸ cert.2.2.2.2.2.1.symm
  simpa only [ht,strength,p,qdir,← cert.2.2.1] using atL.2.2

end ChaplyginBlowup.Seed
