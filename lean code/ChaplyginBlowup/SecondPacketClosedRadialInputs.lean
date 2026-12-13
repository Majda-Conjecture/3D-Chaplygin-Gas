import ChaplyginBlowup.SecondPacketClosedInverseBackground
import ChaplyginBlowup.FirstPacketActualParentRadialInputs

/-! The next inverse takes the single radial envelope of the exact
first child, and uses its PDE to obtain the time-coefficient bounds. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Ray Helmholtz

set_option maxRecDepth 14500 in
set_option maxHeartbeats 26000000 in
/-- The actual closed paths, Hessian and radial coefficient control
belong to the same physical parent. The radial size is an explicit
input from the preceding layer comparison. -/
theorem FirstChildSecondCenterData.closed_inverse_inputs_of_spatial_radial
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {absPhys timeBudget δ : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime)
    (physical : ExactPhysicalPacketCurvature U absPhys timeBudget child.flow)
    (hδ : 0 ≤ δ) (small : δ ≤ annularDensityThreshold*(1/2)/4)
    (radial : SeedSpatialRadialEnvelope child.nextPacketStop (ENNReal.ofReal δ) child.flow) :
    let T := child.nextPacketStop
    let hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let c₀ (p : SpaceTime) := (child.flow.ρ p.1 p.2)⁻¹
    let v₀ := Function.uncurry child.flow.v
    let ν := volume.restrict (Ioi (0:ℝ))
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo 3 (fun l => Bg l t)) →
    (∀ t : I, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => flowSoundField child.flow (t,x)) →
    ClosedBackgroundSobolevPath hT c₀ 1 → ClosedBackgroundSobolevPath hT v₀ 0 →
    ∃ (A : ClosedSoundVelocityRepresentatives hT (1/2) c₀ v₀) (k : ℝ),
      Nonempty (ClosedBackgroundSobolevPath hT A.C 1) ∧
      Nonempty (ClosedBackgroundSobolevPath hT A.V 0) ∧
      SoundEquations (fun t x => A.V (t,x)) (fun t x => A.C (t,x)) T ∧
      (∀ p ∈ S, (1/2:ℝ)+2*(1/64) ≤ A.C p ∧ A.C p ≤ 2-2*(1/64) ∧
        ‖A.V p‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*A.C p) ∧
      0 ≤ k ∧ 1-timeBudget ≤ 1-k*T^2/Real.pi^2 ∧
      (∀ᵐ p ∂slabVolume T, ‖jacobiCurvature (fun w => (A.C w)⁻¹) A.V p‖ ≤ absPhys) ∧
      (∀ᵐ p ∂slabVolume T, ∀ e : Space,
        inner ℝ (effectiveJacobiCurvature (fun w => (A.C w)⁻¹) A.V p e) e ≤ k*‖e‖^2) ∧
      (∀ (t : I) x,
        let enthalpy := chaplyginEnthalpy (fun w => (A.C w)⁻¹)
        let G (p : SpaceTime) := gradient (fun y => enthalpy (p.1,y)) p.2
        ‖velocityJacobian G (t,x)‖ ≤ absPhys ∧ ∀ e : Space,
          inner ℝ (velocityJacobian G (t,x) e) e ≤ k*‖e‖^2) ∧
      ∃ (B : ℝ → ℝ) (b₀ : ℝ), 0 ≤ b₀ ∧
        Measurable B ∧ AntitoneOn B (Ioi 0) ∧ (∀ r, 0 ≤ B r ∧ B r ≤ b₀) ∧
        IntegrableOn B (Ioi 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial A.C (t,x)| ≤ B ‖x‖ ∧
          ‖fderiv ℝ A.V (t,x) (1,0)‖ ≤ B ‖x‖) ∧
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => A.C (t,y)) x‖ ≤ B ‖x‖ ∧
          ‖velocityJacobian A.V (t,x)‖ ≤ B ‖x‖) ∧
        (∀ t ∈ Ioo 0 T, ∀ x, 2*‖velocityJacobian A.V (t,x)‖+
          |relativeMassResidual (fun w => (A.C w)⁻¹) A.V (t,x)| ≤ B ‖x‖) ∧
        eLpNorm B 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 ν ≤ ENNReal.ofReal (21*δ) ∧
        T*(eLpNorm B 4 ν).toReal^(4/3:ℝ) ≤ (21*δ)^(4/3:ℝ) := by
  intro T hT I S c₀ v₀ ν Bg weak rep Pc Pv
  obtain ⟨B,meas,_,nonneg,_,moments,gradients⟩ := radial.restrict_time (show T ≤ T from le_rfl)
  have rad (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) (_ : 0 < ‖x‖) :
      ‖fderiv ℝ (fun y => c₀ (t,y)) x‖ ≤ B ‖x‖ :=
    (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ (child.flow.v t) x))).trans
      (gradients ⟨t,Ioo_subset_Icc_self ht⟩ x)
  have size : eLpNorm B 1 ν ≤ ENNReal.ofReal (annularDensityThreshold*(1/2)/4) :=
    le_self_add.trans (moments.trans (ENNReal.ofReal_le_ofReal small))
  obtain ⟨A,k,hPc,hPv,eq,strict,hk,paid,raw,eff,hess⟩ :=
    center.closed_inverse_background_of_radial window physical Bg weak rep Pc Pv meas
      (fun r _ => nonneg r) rad size
  obtain ⟨B',M,hM,meas',anti',non',cap',integrable',time',space',feedback',small',moment'⟩ :=
    A.exact_parent_radial_inputs_of_upper_bounds (by norm_num) window.2.2.2.2.2.2.1 le_rfl hδ radial
      (fun t x => by
        have h := strict (t,x) ⟨t.property,mem_univ x⟩
        exact ⟨by linarith only [h.2.1],by linarith only [h.2.1,h.2.2]⟩)
  exact ⟨A,k,hPc,hPv,eq,strict,hk,paid,raw,eff,hess,B',M,hM,
    meas',anti',fun r => ⟨non' r,cap' r⟩,integrable',time',space',feedback',small',moment'⟩

end ChaplyginBlowup.Seed
