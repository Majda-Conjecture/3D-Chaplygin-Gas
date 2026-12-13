import ChaplyginBlowup.FirstPacketLowAmplitudeAtScale
import ChaplyginBlowup.SoundProfileClosedVelocityCommonCost

/-! The actual first-ray geometry supplies the fast coefficient in the
closed representative's low velocity parameter. The same completed prefix
pays its remaining tails through the common frequency gate. -/

noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- Construct the low velocity parameter on the same first-wave finite
sum. Its exponent is chosen before the Mach scale and profile order. -/
theorem exists_first_packet_closed_velocity_low_parameter
    {Cflow Cparent : ℝ} (hCflow : 0 ≤ Cflow) (hCparent : 0 ≤ Cparent) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {μ S ℓ K X zScale : ℝ} {v₀ a : SpaceTime → Space}
      {c₀ : SpaceTime → ℝ} {Vleading : ℕ → SoundProfile},
      ∀ ray : FirstOuterRayPhysicalFlow μ S ℓ K v₀,
      0 < μ → μ ≤ 1 → 0 < ℓ → ℓ ≤ 1 → 1 ≤ zScale → zScale^4 = X → 1 ≤ K →
      Real.log K ≤ Cflow*zScale → ray.data.Θ ≤ 4*X^2 → (X^(498:ℕ))⁻¹ ≤ S →
      ray.data.hchild = Real.exp zScale →
      let T := S/μ
      let Ω := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let Xflow (z : SpaceTime) := ray.maps z.1 z.2
      let Yflow (z : SpaceTime) := (ray.maps z.1).symm z.2
      let φ (z : SpaceTime) := innerSL ℝ n₀ (Yflow z)
      let normal (z : SpaceTime) := (velocityJacobian Yflow z).adjoint n₀
      ∀ {Pparent w R Peak freq Da Ξ ΞA Y : ℝ} {N : ℕ} {L : Set Space}
        {amp : Icc (0:ℝ) T → ℝ},
      2 ≤ Pparent → Pparent ≤ Real.exp (Cparent*zScale) →
      FirstOuterPacketLeadingProfilesOn ray c₀ N a Vleading →
      ∀ P : ClosedSoundProfilePrefix T w R N N Xflow normal L
        (fun z => (v₀ z,c₀ z)) φ amp (fun z => (Angle.profile ℓ z.2 • a z.1,0)),
      2 ≤ N → 1 ≤ freq → 0 ≤ Peak → (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
      1 ≤ Ξ → Peak ≤ Real.exp Ξ → P.CommonCostBound Ξ ΞA → ΞA ≤ Ξ →
      E*zScale ≤ Ξ → Angle.period ≤ Real.exp Ξ → Da ∈ Icc 0 (Real.exp Ξ) →
      Real.exp (276*(2*E+2)*zScale) ≤ Y →
      (∀ z ∈ Ω, ‖v₀ z‖ ≤ Pparent ∧ ‖velocityJacobian v₀ z‖ ≤ Pparent) →
      (∀ z ∈ O, ‖fderiv ℝ a z‖ ≤ Da) →
      11*((20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖)*Ξ) ≤ Real.log freq →
      let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
      let U (z : SpaceTime) := (v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
      let P₀ := 4*max (Pparent^2) (Real.exp (E*zScale))
      ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ U) Ω →
      2 ≤ P₀ ∧ Pparent ≤ P₀ ∧ Pparent^2 ≤ P₀ ∧ P₀^276 ≤ Y ∧
        ∀ z ∈ Ω, ‖v z‖+1 ≤ P₀ ∧ ‖velocityJacobian v z‖+1 ≤ P₀ := by
  obtain ⟨E,hE,hCE,paid⟩ := exists_first_packet_low_coefficient_exponent hCflow hCparent
  refine ⟨E,hE,?_⟩
  intro μ S ℓ K X zScale v₀ a c₀ Vleading ray hμ hμ₁ hℓ hℓ₁ hz hX hK hLogK hTheta hS hChild
    T Ω O Xflow Yflow φ normal Pparent w R Peak freq Da Ξ ΞA Y N L amp hP hPExp hProfiles P
    hN hf hPeak hAmp hΞ hPeakΞ hCost hΞA hLowΞ hFΞ hDaΞ hRadius hParent hDa hGate V U P₀ v hv hAgree
  have caps := paid (Vcap := Pparent) ray hμ hμ₁ hℓ hℓ₁ hz hX hK hLogK
    (by linarith only [hP]) hPExp hTheta hS hChild
  refine P.closedRepresentative_velocity_lowParameter_of_commonCost
    (A := μ*(8*Real.exp 6*ℓ*ray.data.hchild/ray.data.s₀)*(560*ray.data.Θ^10/ray.data.ε))
    (Dφ := K*(1+Pparent)) (F := Angle.period) (F₁ := ℓ⁻¹) (Da := Da)
    hP (zero_le_one.trans hE) hz
    (hPExp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCE (zero_le_one.trans hz))))
    hRadius hN ray.time_pos hf hPeak hAmp hΞ hPeakΞ hCost hΞA ⟨Angle.period_pos.le,hFΞ⟩
    ⟨caps.1,caps.2.1.trans (Real.exp_le_exp.mpr hLowΞ)⟩ hDaΞ
    ⟨zero_le_one.trans caps.2.2.1,caps.2.2.2.1.trans (Real.exp_le_exp.mpr hLowΞ)⟩
    ray.smooth_velocity hProfiles.2.2.1 (ray.closed_material_phase n₀).1
    (Angle.profile_smooth hℓ hℓ₁) ?_ ?_
    (fun q hq => hParent q ⟨⟨hq.1.1.le,hq.1.2.le⟩,hq.2⟩)
    caps.2.2.2.2 hGate v hv hAgree
  case refine_2 =>
    intro q hq
    have closed : q ∈ Ω := ⟨⟨hq.1.1.le,hq.1.2.le⟩,hq.2⟩
    refine ⟨ray.leading_amplitude_norm_le hμ hℓ hℓ₁ hProfiles ⟨q.1,closed.1⟩ q.2,hDa q hq,?_⟩
    have near : Ω ∈ 𝓝 q := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq) (fun _ hs => ⟨⟨hs.1.1.le,hs.1.2.le⟩,hs.2⟩)
    rw [← fderivWithin_of_mem_nhds near]
    exact ray.closed_phase_first_derivative_le (zero_lt_one.trans_le hK)
      (fun r hr => (hParent r hr).1) q closed
  case refine_1 =>
    exact fun θ => ⟨Angle.profile_abs_le hℓ hℓ₁ θ,by
      rw [Angle.deriv_profile hℓ hℓ₁]
      exact abs_le.mpr ⟨(neg_le_neg ((one_le_inv₀ hℓ).mpr hℓ₁)).trans
        (Angle.slope_bounds hℓ hℓ₁ θ).1,(Angle.slope_bounds hℓ hℓ₁ θ).2⟩⟩

end ChaplyginBlowup.Seed
