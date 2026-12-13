import ChaplyginBlowup.LagrangianMassAdjoint
import ChaplyginBlowup.LagrangianPiolaTransport
import ChaplyginBlowup.LagrangianPiolaForms
import Mathlib.MeasureTheory.Function.L2Space

/-! Change spacetime variables in the two source pairings. The sources enter only through these pairings. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

/-- The Piola displacement associated with an Eulerian field. -/
def piolaDisplacement (X : SpaceTime → Space) (ρ : SpaceTime → ℝ)
    (ξ : SpaceTime → Space) (z : SpaceTime) : Space :=
  lagrangianMass X ρ z • Piola.inverseAction (fun b => X (z.1, b)) z.2 (ξ (flowLift X z))

theorem reconstructPiolaDisplacement {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    {z : SpaceTime} (hX : DifferentiableAt ℝ X z)
    (hJ : (Piola.jacobian (fun b => X (z.1, b)) z.2).det ≠ 0)
    (hw : lagrangianMass X ρ z ≠ 0) (ξ : SpaceTime → Space) :
    (lagrangianMass X ρ z)⁻¹ • velocityJacobian X z (piolaDisplacement X ρ ξ z) =
      ξ (flowLift X z) := by
  unfold piolaDisplacement
  rw [← inverseFlowJacobian_eq_inverseAction hX, map_smul, smul_smul, inv_mul_cancel₀ hw, one_smul]
  change (velocityJacobian X z * Ring.inverse (velocityJacobian X z)) (ξ (flowLift X z)) = _
  rw [Ring.mul_inverse_cancel _ (flowJacobian_isUnit hX hJ), one_apply_eq_self]

section Flow

variable {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
  {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ} (hX : ContDiffOn ℝ ∞ X O)
  (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
  (hmap : MapsTo (flowLift X) O U)
  (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
  (hMass : EqOn (materialDerivative v ρ) (fun z => (γ z - spatialDivergence v z) * ρ z) U)

include hO hU hX hv hρ hmap hflow hMass in
theorem piolaTest_reconstruct {χ : SpaceTime → Space} (hχ : ContDiffOn ℝ ∞ χ U)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O)
    (hJ : (Piola.jacobian (fun b => X (t, b)) a).det ≠ 0)
    (hw : lagrangianMass X ρ (t, a) ≠ 0) :
    let w := lagrangianMass X ρ (t, a)
    let F := velocityJacobian X (t, a)
    let y := flowLift X (t, a)
    let θ (s : ℝ) := piolaDisplacement X ρ χ (s, a)
    χ y = w⁻¹ • F (θ t) ∧
      materialDerivative v χ y + γ y • χ y =
        w⁻¹ • F (deriv θ t) + velocityJacobian v y (χ y) := by
  intro w F y θ
  have hXd := (hX.contDiffAt (hO.mem_nhds ht)).differentiableAt (by simp)
  let u := fun z => materialDerivative v χ z + γ z • χ z - velocityJacobian v z (χ z)
  have hd : HasDerivAt θ (piolaDisplacement X ρ u (t, a)) t :=
    piolaDisplacement_hasDerivAt hO hU hX hv hmap hflow hρ hMass hχ ht hJ
  refine ⟨(reconstructPiolaDisplacement hXd hJ hw χ).symm, ?_⟩
  rw [hd.deriv, reconstructPiolaDisplacement hXd hJ hw u]
  dsimp only [u]
  abel

end Flow

theorem integrable_inner_of_memLp {μ : Measure SpaceTime} {f g : SpaceTime → Space}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun y => ⟪f y, g y⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hyf hyg
  rw [hyf, hyg]

set_option maxHeartbeats 700000 in
/-- The two-source weak pairing in Eulerian variables equals the Piola pairing
with the test displacement and its actual time derivative. -/
theorem piolaTwoSource_integral {T : ℝ} {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v χ : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hχ : ContDiffOn ℝ ∞ χ U) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    (hSlab : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hW : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), 0 < lagrangianMass X ρ z)
    (hJ : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), (Piola.jacobian (fun b => X (z.1, b)) z.2).det ≠ 0)
    (G₀ G₁ : SpaceTime → Space)
    (hG₀ : MemLp G₀ 2 (slabMassMeasure T ρ)) (hG₁ : MemLp G₁ 2 (slabMassMeasure T ρ))
    (hχ₂ : MemLp χ 2 (slabMassMeasure T ρ))
    (hDχ₂ : MemLp (fun y => materialDerivative v χ y + γ y • χ y) 2 (slabMassMeasure T ρ)) :
    let θ (s : ℝ) (a : Space) := piolaDisplacement X ρ χ (s, a)
    (∫ y, -⟪G₀ y, χ y⟫ + ⟪G₁ y, materialDerivative v χ y + γ y • χ y⟫ ∂slabMassMeasure T ρ) =
      ∫ z, let y := flowLift X z
        let F := velocityJacobian X z
        let A := velocityJacobian v y
        ⟪F.adjoint (A.adjoint (G₁ y) - G₀ y), θ z.1 z.2⟫ +
          ⟪F.adjoint (G₁ y), deriv (fun s => θ s z.2) z.1⟫ ∂slabVolume T := by
  intro θ
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn hO hX hρ.continuousOn hmap).mono hSlab).aemeasurable hSm
  have hWae : ∀ᵐ z ∂slabVolume T, 0 ≤ lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono (fun z hz => (hW z hz).le)
  have hSource : Integrable (fun y => -⟪G₀ y, χ y⟫ +
      ⟪G₁ y, materialDerivative v χ y + γ y • χ y⟫) (slabMassMeasure T ρ) :=
    (integrable_inner_of_memLp hG₀ hχ₂).neg.add (integrable_inner_of_memLp hG₁ hDχ₂)
  rw [integral_mass_pullback hpres hWm hWae hSource.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hSm] with z hz
  obtain ⟨t, a⟩ := z
  let y := flowLift X (t, a)
  let F := velocityJacobian X (t, a)
  let A := velocityJacobian v y
  have hTest := piolaTest_reconstruct hO hU hX hv hρ hmap hflow hMass hχ (hSlab hz)
    (hJ _ hz) (hW _ hz).ne'
  change χ y = (lagrangianMass X ρ (t, a))⁻¹ • F (θ t a) ∧
    materialDerivative v χ y + γ y • χ y =
      (lagrangianMass X ρ (t, a))⁻¹ • F (deriv (fun s => θ s a) t) + A (χ y) at hTest
  have h := piolaTwoSource_pairing (hW _ hz).ne' F A (G₀ y) (G₁ y) (θ t a)
    (deriv (fun s => θ s a) t)
  dsimp only at h
  rw [← hTest.1, ← hTest.2] at h
  exact h

end ChaplyginBlowup.Acoustic
