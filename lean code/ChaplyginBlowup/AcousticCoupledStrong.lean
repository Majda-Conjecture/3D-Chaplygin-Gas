import ChaplyginBlowup.AcousticMassTransport
import ChaplyginBlowup.AcousticMaterialGradient

/-! The two acoustic equations in strong form and the variable-density pressure equation for the weighted system.
The potential β is a linear combination of derivatives of the original unknowns and the weighted density. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem materialDerivative_scalar {v : SpaceTime → Space} {ψ : SpaceTime → ℝ} {z : SpaceTime}
    (hψ : DifferentiableAt ℝ ψ z) :
    materialDerivative v ψ z = timePartial ψ z + ⟪v z,spatialGradient ψ z⟫ := by
  change fderiv ℝ ψ z (1,v z) = fderiv ℝ ψ z (1,0) + ⟪v z,spatialGradient ψ z⟫
  rw [real_inner_comm, spatialGradient_inner hψ]
  have he : ((1,0) : SpaceTime) + (0,v z) = (1,v z) := by simp
  rw [← he, map_add]

set_option maxHeartbeats 1600000 in
/-- Starting from the linearized equations and a smooth mass-solenoidal
decomposition, derive the exact bases for both acoustic equations and the
pressure equation. The density transport relation includes the residual γ. -/
theorem conjugated_strong_acoustic_and_mass {O : Set SpaceTime} (hO : IsOpen O)
    (a R : ℝ) {c r f γ ψ : SpaceTime → ℝ} {v w u F : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c O) (hc₀ : ∀ z ∈ O, c z ≠ 0)
    (hr : ContDiffOn ℝ ∞ r O) (hv : ContDiffOn ℝ ∞ v O) (hw : ContDiffOn ℝ ∞ w O)
    (hψ : ContDiffOn ℝ ∞ ψ O) (hu : ContDiffOn ℝ ∞ u O) :
    let ρ := fun z => (c z)⁻¹
    let wt := fun z : SpaceTime => conjugatingWeight a R z.2
    let p := fun z => -(wt z*r z)
    let q := spatialGradient ψ
    let β := fun z => materialDerivative v ψ z - (c z)^3*p z
    let H := fun z => weightedPressureBase a R v u F γ z + weightedPressureOperator a R c v z (p z,q z)
    let G := fun z => weightedScalarBase a R c f u z + weightedScalarOperator a R c γ v z (p z,q z)
    EqOn (materialDerivative v ρ) (fun z => (γ z - spatialDivergence v z)*ρ z) O →
    EqOn (fun z => materialDerivative v w z + velocityJacobian v z (w z) +
      spatialGradient (fun y => (c y)^3*r y) z) F O →
    EqOn (fun z => timePartial r z + spatialDivergence (fun y => ρ y • w y + r y • v y) z)
      (fun z => -(ρ z)^2*f z + 2*γ z*r z) O →
    EqOn (fun z => wt z • w z) (fun z => u z + q z) O →
    EqOn (spatialDivergence (fun z => ρ z • u z)) 0 O →
    ContDiffOn ℝ ∞ β O ∧
      EqOn (timePartial ψ) (fun z => scalarFlux (c z) (v z) (q z) (p z) + β z) O ∧
      EqOn (timePartial p) (fun z => spatialDivergence (fun y => vectorFlux (c y) (v y) (q y) (p y)) z +
        G z) O ∧
      EqOn (spatialDivergence (fun z => ρ z • (H z - spatialGradient β z))) 0 O := by
  intro ρ wt p q β H G hρD hMom hMass hV hDiv
  have hwt : ContDiffOn ℝ ∞ wt O := ((conjugatingWeight_contDiff a R).comp contDiff_snd).contDiffOn
  have hp : ContDiffOn ℝ ∞ p O := (hwt.mul hr).neg
  have hQ : ContDiffOn ℝ ∞ q O := spatialGradient_contDiffOn hO hψ
  have hC : ContDiffOn ℝ ∞ (fun z => (c z)^3*p z) O := (hc.pow 3).mul hp
  have hDψ := materialDerivative_contDiffOn hO hv hψ
  have hβ : ContDiffOn ℝ ∞ β O := hDψ.sub hC
  refine ⟨hβ, ?_, conjugated_acoustic_scalar_balance hO a R hc hc₀ hr hv hw hψ hu hMass hV hDiv, ?_⟩
  · intro z hz
    have he := materialDerivative_scalar (v := v)
      ((hψ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
    change timePartial ψ z = ((c z)^3*p z - ⟪v z,q z⟫) + (materialDerivative v ψ z - (c z)^3*p z)
    rw [he]
    change timePartial ψ z = ((c z)^3*p z - ⟪v z,q z⟫) + (timePartial ψ z + ⟪v z,q z⟫ - (c z)^3*p z)
    ring
  let g := fun z : SpaceTime => conjugatingLogGradient a R z.2
  let U := fun z => materialDerivative v u z + γ z • u z - velocityJacobian v z (u z)
  have hU : EqOn (fun z => H z - spatialGradient β z) U O := by
    intro z hz
    have hA : materialDerivative v (fun y => wt y • w y) z =
        materialDerivative v u z + materialDerivative v q z := by
      change directional (1,v z) (fun y => wt y • w y) z = _
      rw [directional_congr hO (1,v z) hV hz]
      exact orderedDerivative_add hO [(1,v z)] hu hQ hz
    have hGrad : spatialGradient (materialDerivative v ψ) z =
        spatialGradient β z + spatialGradient (fun y => (c y)^3*p y) z := by
      have e : EqOn (materialDerivative v ψ) (fun z => β z + (c z)^3*p z) O :=
        fun z _ => (sub_add_cancel _ _).symm
      apply ext_inner_right ℝ
      intro d
      have hβz := (hβ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      have hCz := (hC.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      rw [inner_add_left, spatialGradient_inner ((hDψ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)),
        spatialGradient_inner hβz, spatialGradient_inner hCz]
      exact (directional_congr hO (0,d) e hz).trans (orderedDerivative_add hO [(0,d)] hβ hC hz)
    have hm := conjugated_linear_momentum hO a R hc hr hw hMom hz
    change materialDerivative v (fun y => wt y • w y) z +
        velocityJacobian v z (wt z • w z) - spatialGradient (fun y => (c y)^3*p y) z =
      wt z • F z + ⟪v z,g z⟫ • (wt z • w z) - ((c z)^3*p z) • g z at hm
    have eV : wt z • w z = u z + q z := hV hz
    have hDQ : materialDerivative v q z = spatialGradient (materialDerivative v ψ) z -
        (velocityJacobian v z).adjoint (q z) :=
      materialDerivative_spatialGradient hO hv hψ hz
    rw [hA, eV, hDQ, hGrad, map_add, smul_add] at hm
    have e : H z - spatialGradient β z - U z =
        (wt z • F z + ⟪v z,g z⟫ • u z + ⟪v z,g z⟫ • q z - ((c z)^3*p z) • g z) -
        (materialDerivative v u z + (spatialGradient β z +
            spatialGradient (fun y => (c y)^3*p y) z - (velocityJacobian v z).adjoint (q z)) +
          (velocityJacobian v z (u z) + velocityJacobian v z (q z)) -
          spatialGradient (fun y => (c y)^3*p y) z) := by
      dsimp only [H,U]
      rw [weightedPressureOperator_apply]
      unfold weightedPressureBase conjugatingPressureSource velocitySkew
      simp only [sub_apply, smul_apply, id_apply, add_smul, two_smul]
      abel
    refine sub_eq_zero.mp (e.trans ?_)
    rw [add_assoc (wt z • F z)]
    exact sub_eq_zero.mpr hm.symm
  intro z hz
  have e : EqOn (fun z => ρ z • (H z - spatialGradient β z)) (fun z => ρ z • U z) O :=
    fun z hz => congrArg (fun x : Space => ρ z • x) (hU hz)
  rw [spatialDivergence_congr hO e hz]
  have h := divergence_mass_displacement hO (hc.inv hc₀) hv hu hρD hz
  change spatialDivergence (fun z => ρ z • U z) z =
    materialDerivative v (spatialDivergence (fun z => ρ z • u z)) z +
      spatialDivergence v z * spatialDivergence (fun z => ρ z • u z) z at h
  have he := directional_congr hO (1,v z) hDiv hz
  change materialDerivative v (spatialDivergence (fun z => ρ z • u z)) z =
    fderiv ℝ (fun _ : SpaceTime => (0 : ℝ)) z (1,v z) at he
  simpa [he, hDiv hz] using h

end ChaplyginBlowup.Acoustic
