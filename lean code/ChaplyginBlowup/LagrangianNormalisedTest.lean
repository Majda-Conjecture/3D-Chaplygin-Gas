import ChaplyginBlowup.LagrangianMassOperatorBounds

/-! Transport of the normalised tests used for the velocity time derivative. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

/-- On a fixed spatial label, the physical test with inverse square-root mass
cancels the half-residual in its material derivative. -/
theorem inverseSqrtMass_tensorTest_derivative {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U) {X v ψ : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun z => (γ z - spatialDivergence v z) * ρ z) U)
    {φ : ℝ → ℝ} {e : Space → Space}
    (hpull : EqOn (ψ ∘ flowLift X) (fun z =>
      ((Real.sqrt (lagrangianMass X ρ z))⁻¹ * φ z.1) • e z.2) O)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) (hw : 0 < lagrangianMass X ρ (t, a))
    (hφ : DifferentiableAt ℝ φ t) :
    let y := flowLift X (t, a)
    materialDerivative v ψ y + (γ y / 2) • ψ y =
      ((Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ * deriv φ t) • e a := by
  intro y
  let m (s : ℝ) := (Real.sqrt (lagrangianMass X ρ (s, a)))⁻¹
  let b := γ y / 2
  have hp : HasDerivAt (fun s => ψ (flowLift X (s, a))) (materialDerivative v ψ y) t :=
    hasDerivAt_flowLift hO hU hX hmap hflow hψ ht
  have hm : HasDerivAt m (-b * m t) t :=
    inverseSqrtMass_hasDerivAt hO hU hX hv hρ hmap hflow hMass ht hw
  have hh := (hm.mul hφ.hasDerivAt).smul_const (e a)
  have hsame : (fun s => ψ (flowLift X (s, a))) =ᶠ[𝓝 t] (fun s => (m s * φ s) • e a) := by
    have ho : ∀ᶠ s : ℝ in 𝓝 t, (s, a) ∈ O :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds ht)
    filter_upwards [ho] with s hs
    exact hpull hs
  have h' : HasDerivAt (fun s => ψ (flowLift X (s, a)))
      (((-b * m t) * φ t + m t * deriv φ t) • e a) t :=
    hh.congr_of_eventuallyEq hsame
  have hD : materialDerivative v ψ y = ((-b * m t) * φ t + m t * deriv φ t) • e a :=
    hp.deriv.symm.trans h'.deriv
  have hy : ψ y = (m t * φ t) • e a := hpull ht
  change materialDerivative v ψ y + b • ψ y = (m t * deriv φ t) • e a
  rw [hD, hy, smul_smul, ← add_smul]
  congr 1
  ring

end ChaplyginBlowup.Acoustic
