import ChaplyginBlowup.FirstPacketActualParentFlow
import ChaplyginBlowup.OuterSeedFirstPacketTimeGrades
import ChaplyginBlowup.OuterSeedFirstPacketVelocityWords
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! Read the same actual first phase and amplitude on the closed inverse
representative and its identified particle map. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

theorem FirstOuterPacketLeadingProfilesOn.closed_inverse_phase_amplitude
    {μ S ℓ K m : ℝ} {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K v} {N : ℕ}
    {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (profiles : FirstOuterPacketLeadingProfilesOn ray c N a V)
    (coeff : ClosedSoundVelocityRepresentatives ray.time_pos m c v)
    (Φ : ℝ → Space ≃ₜ Space) (same : EqOn Φ ray.maps (Icc 0 (S/μ)))
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hK : 0 ≤ K) (hn₀ : n₀ ≠ 0) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let interior := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let X (w : SpaceTime) := Φ w.1 w.2
    let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
    let φ (w : SpaceTime) := innerSL ℝ n₀ (Y₀ w)
    let normal (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
    ContDiffOn ℝ ∞ φ slab ∧ ContDiffOn ℝ ∞ normal slab ∧ ContDiffOn ℝ ∞ a slab ∧
      (∀ w ∈ slab, normal w ≠ 0) ∧
      (∀ (t : I) y, normal (t,X (t,y)) = transportedPhaseCovector X n₀ (t,y)) ∧
      EqOn normal (spatialGradient φ) interior ∧ EqOn (materialDerivative coeff.V φ) 0 interior ∧
      (∀ w ∈ interior, ⟪normal w,a w⟫_ℝ = 0) ∧
      (∀ w ∈ interior, materialDerivative coeff.V a w =
        amplitudeRhs (velocityJacobian coeff.V w) (normal w) (a w)) ∧
      ∀ (t : I) y, y ∉ Metric.closedBall (0:Space) (ℓ/2) → a (t,X (t,y)) = 0 := by
  intro T I slab interior X Y₀ φ normal
  obtain ⟨hφ,hnormal,_label,hGradient,hTransported,hMaterial,hNonzero⟩ := ray.closed_material_phase n₀
  have hAmp := ray.leading_amplitude_material_equation hμ hℓ hℓ₁ hK profiles
  have hOS : interior ⊆ slab := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have near (w : SpaceTime) (hw : w ∈ interior) : slab ∈ 𝓝 w :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw) hOS
  refine ⟨hφ,hnormal,profiles.2.2.1,hNonzero hn₀,?_,?_,?_,
    fun w hw => (hAmp w (hOS hw)).1,?_,?_⟩
  case refine_2 =>
    rintro ⟨t,x⟩ ht
    have hg : HasGradientAt (fun y => φ (t,y)) (normal (t,x)) x :=
      hasGradientAt_iff_hasFDerivAt.mpr (hGradient ⟨t,(hOS ht).1⟩ x)
    rw [spatialGradient_slice ((hφ.contDiffAt (near (t,x) ht)).differentiableAt (by simp)),hg.gradient]
  case refine_1 =>
    exact fun t y => by simpa only [X,normal,Y₀,transportedPhaseCovector,inverseFlowJacobian,
      velocityJacobian,same t.property] using hTransported t y
  case refine_3 =>
    intro w hw
    have h : fderivWithin ℝ φ slab w (1,v w) = 0 := hMaterial (hOS hw)
    rw [fderivWithin_of_mem_nhds (near w hw)] at h
    simpa only [materialDerivative,coeff.velocity_agree (hOS hw),Pi.zero_apply] using h
  case refine_4 =>
    intro w hw
    have h : fderivWithin ℝ a slab w (1,v w) = amplitudeRhs (velocityJacobian v w) (normal w) (a w) :=
      (hAmp w (hOS hw)).2
    rw [fderivWithin_of_mem_nhds (near w hw)] at h
    simpa only [materialDerivative,coeff.velocity_agree (hOS hw),velocityJacobian,
      eq_spatial_slice_of_eqOn coeff.velocity_agree (hOS hw).1] using h
  exact fun t y hy => by simpa only [X,same t.property] using profiles.amplitude_zero_outside hℓ hℓ₁ t y hy

end ChaplyginBlowup.Seed
