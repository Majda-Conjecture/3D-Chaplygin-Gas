import ChaplyginBlowup.FirstPacketActualParentLowParameter
import ChaplyginBlowup.FirstPacketClosedVelocityLowParameter
import ChaplyginBlowup.FirstPacketSlowAmplitudeAtScale

/-! Instantiate the first packet's low velocity parameter from one
actual parent and its own closed ray and cylinder class. -/

noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- Low velocity control for every common completed prefix on this
specified first ray. This predicate does not assert prefix existence. -/
def FirstOuterRayClosedVelocityBudget {μ S ℓ K : ℝ} {v₀ : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v₀) (c₀ : SpaceTime → ℝ)
    (Pparent E z : ℝ) : Prop :=
    let T := S/μ
    let Ω := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Xflow (w : SpaceTime) := ray.maps w.1 w.2
    let Yflow (w : SpaceTime) := (ray.maps w.1).symm w.2
    let φ (w : SpaceTime) := innerSL ℝ n₀ (Yflow w)
    let normal (w : SpaceTime) := (velocityJacobian Yflow w).adjoint n₀
    let P₀ := 4*max (Pparent^2) (Real.exp (E*z))
    ∀ {w R Peak freq Ξ ΞA Y : ℝ} {N : ℕ} {support : Set Space}
      {amp : Icc (0:ℝ) T → ℝ} {a : SpaceTime → Space} {Vleading : ℕ → SoundProfile},
    FirstOuterPacketLeadingProfilesOn ray c₀ N a Vleading →
    ∀ P : ClosedSoundProfilePrefix T w R N N Xflow normal support
      (fun w => (v₀ w,c₀ w)) φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0)),
    2 ≤ N → 1 ≤ freq → 0 ≤ Peak → (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
    1 ≤ Ξ → Peak ≤ Real.exp Ξ → P.CommonCostBound Ξ ΞA → ΞA ≤ Ξ →
    E*z ≤ Ξ → Angle.period ≤ Real.exp Ξ → Real.exp (276*(2*E+2)*z) ≤ Y →
    11*((20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖)*Ξ) ≤ Real.log freq →
    let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
    let U (w : SpaceTime) := (v₀ w,c₀ w)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
    ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ U) Ω →
    2 ≤ P₀ ∧ Pparent ≤ P₀ ∧ Pparent^2 ≤ P₀ ∧ P₀^276 ≤ Y ∧
      ∀ w ∈ Ω, ‖v w‖+1 ≤ P₀ ∧ ‖velocityJacobian v w‖+1 ≤ P₀

/-- The actual seed state and its cylinder class supply the parent and
slow derivative caps. Only the common completed prefix and its frequency
gates remain as inputs; the low exponent precedes Mach and truncation. -/
theorem exists_first_packet_closed_velocity_parameter_of_seed
    {Rm L Cflow Cweighted Kstate C Bparent : ℝ}
    (hRm : 0 ≤ Rm) (hL : 0 ≤ L) (hFlow : 0 ≤ Cflow)
    (hWeighted : 0 ≤ Cweighted) (hState : 0 ≤ Kstate) (hC : 0 ≤ C)
    (hBparent : 1+Kstate+Cweighted ≤ Bparent) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {μ S ℓ X z Tseed Rw propagationBudget : ℝ} {f : Flow},
      0 < μ → μ ≤ 1 → 0 < ℓ → ℓ ≤ 1 → 1 ≤ z → z^4 = X →
      (X^(498:ℕ))⁻¹ ≤ S →
      let T := S/μ
      let G := 1+(1+Rm)*Real.log (X^L)
      let K := Real.exp (Cflow*G)
      let Ω := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let v₀ := Function.uncurry f.v
      let c₀ (w : SpaceTime) := (f.ρ w.1 w.2)⁻¹
      ∀ ray : FirstOuterRayPhysicalFlow μ S ℓ K v₀,
      ray.data.Θ ≤ 4*X^2 → ray.data.hchild = Real.exp z →
      T ≤ Tseed → SeedMachStateBound Tseed μ Kstate f →
      WeightedSeedStateClass f T (5/4) Rw (Cweighted*G) →
      FirstOuterRayPacketCylinderWordClass ray c₀ Rw propagationBudget (C*(G+8*z)) →
      let Xflow (w : SpaceTime) := ray.maps w.1 w.2
      let Yflow (w : SpaceTime) := (ray.maps w.1).symm w.2
      let φ (w : SpaceTime) := innerSL ℝ n₀ (Yflow w)
      let normal (w : SpaceTime) := (velocityJacobian Yflow w).adjoint n₀
      let Pparent := Real.exp (Bparent*G)
      let P₀ := 4*max (Pparent^2) (Real.exp (E*z))
      ∀ {w R Peak freq Ξ ΞA Y : ℝ} {N : ℕ} {support : Set Space}
        {amp : Icc (0:ℝ) T → ℝ} {a : SpaceTime → Space} {Vleading : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c₀ N a Vleading →
      ∀ P : ClosedSoundProfilePrefix T w R N N Xflow normal support
        (fun w => (v₀ w,c₀ w)) φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0)),
      2 ≤ N → 1 ≤ freq → 0 ≤ Peak → (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
      1 ≤ Ξ → Peak ≤ Real.exp Ξ → P.CommonCostBound Ξ ΞA → ΞA ≤ Ξ →
      E*z ≤ Ξ → Angle.period ≤ Real.exp Ξ → Real.exp (276*(2*E+2)*z) ≤ Y →
      11*((20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖)*Ξ) ≤ Real.log freq →
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let U (w : SpaceTime) := (v₀ w,c₀ w)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
      ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ U) Ω →
      2 ≤ P₀ ∧ Pparent ≤ P₀ ∧ Pparent^2 ≤ P₀ ∧ P₀^276 ≤ Y ∧
        ∀ w ∈ Ω, ‖v w‖+1 ≤ P₀ ∧ ‖velocityJacobian v w‖+1 ≤ P₀ := by
  let D := 1+4*(1+Rm)*L
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB : 0 ≤ Bparent := by linarith only [hBparent,hState,hWeighted]
  obtain ⟨Efast,hFast,velocity⟩ := exists_first_packet_closed_velocity_low_parameter
    (mul_nonneg hFlow hD) (mul_nonneg hB hD)
  obtain ⟨Eslow,hSlow,slow⟩ := exists_first_packet_slow_amplitude_exponent hRm hL hC
  let E := Efast+Eslow+Bparent*D
  have dominates : 1 ≤ E ∧ Efast ≤ E ∧ Eslow ≤ E ∧ Bparent*D ≤ E := by
    dsimp only [E]
    exact ⟨by linarith only [hFast,hSlow,mul_nonneg hB hD],
      by linarith only [hSlow,mul_nonneg hB hD],
      by linarith only [hFast,mul_nonneg hB hD],by linarith only [hFast,hSlow]⟩
  refine ⟨E,dominates.1,?_⟩
  intro μ S ℓ X z Tseed Rw propagationBudget f hμ hμ₁ hℓ hℓ₁ hz hX hS
    T G K Ω v₀ c₀ ray hTheta hChild hWindow state weighted cylinder Xflow Yflow φ normal Pparent P₀
    w R Peak freq Ξ ΞA Y N support amp a Vleading profiles P
    hN hf hPeak hAmp hΞ hPeakΞ hCost hΞA hLowΞ hPeriodΞ hRadius hGate V U v hv hAgree
  have hG : 1 ≤ G := le_add_of_nonneg_right (mul_nonneg
    (by linarith only [hRm]) (Real.log_nonneg (Real.one_le_rpow (hX ▸ one_le_pow₀ hz) hL)))
  have hGScale : G ≤ D*z := first_packet_logarithmic_scale_le hRm hL hz hX
  have parent := first_packet_parent_low_parameter_of_seed_state
    hState hWeighted hG hμ₁ hWindow state weighted
  have hParentRaise : Real.exp ((1+Kstate+Cweighted)*G) ≤ Pparent :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hBparent (zero_le_one.trans hG))
  have hParentExp : Pparent ≤ Real.exp ((Bparent*D)*z) := Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left hGScale hB).trans_eq (mul_assoc _ _ _).symm)
  have logFlow : Real.log K ≤ (Cflow*D)*z := by
    rw [Real.log_exp]
    exact (mul_le_mul_of_nonneg_left hGScale hFlow).trans_eq (mul_assoc _ _ _).symm
  have amplitude := slow ray hμ.le hμ₁ hℓ hℓ₁ hz hX hChild cylinder profiles
  have openAmplitude : ∀ p ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space),
      ‖fderiv ℝ a p‖ ≤ Real.exp (Eslow*z) := by
    intro p hp
    have near : Ω ∈ 𝓝 p := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) (fun _ hs => ⟨⟨hs.1.1.le,hs.1.2.le⟩,hs.2⟩)
    rw [← fderivWithin_of_mem_nhds near]
    exact amplitude p ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2⟩
  have fastRadius : Real.exp (276*(2*Efast+2)*z) ≤ Y :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [dominates.2.1] : 276*(2*Efast+2) ≤ 276*(2*E+2))
      (zero_le_one.trans hz))).trans hRadius
  have low := velocity ray hμ hμ₁ hℓ hℓ₁ hz hX
    (Real.one_le_exp (mul_nonneg hFlow (zero_le_one.trans hG))) logFlow hTheta hS hChild
    (parent.1.trans hParentRaise) hParentExp profiles P hN hf hPeak hAmp hΞ hPeakΞ hCost hΞA
    ((mul_le_mul_of_nonneg_right dominates.2.1 (zero_le_one.trans hz)).trans hLowΞ) hPeriodΞ
    ⟨Real.exp_nonneg _,Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right dominates.2.2.1 (zero_le_one.trans hz)).trans hLowΞ)⟩ fastRadius
    (fun p hp => ⟨(parent.2.2 p hp).1.trans hParentRaise,(parent.2.2 p hp).2.trans hParentRaise⟩)
    openAmplitude hGate v hv hAgree
  have common := preparedPacket_trialParameter_of_parent_and_leading_caps
    (parent.1.trans hParentRaise) (zero_le_one.trans dominates.1) hz
    (hParentExp.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right dominates.2.2.2 (zero_le_one.trans hz)))) hRadius
  have raise : 4*max (Pparent^2) (Real.exp (Efast*z)) ≤ P₀ :=
    mul_le_mul_of_nonneg_left (max_le_max_left _ (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right dominates.2.1 (zero_le_one.trans hz)))) (by norm_num)
  exact ⟨common.1,common.2.1,common.2.2.1,common.2.2.2.1,
    fun p hp => ⟨(low.2.2.2.2 p hp).1.trans raise,(low.2.2.2.2 p hp).2.trans raise⟩⟩

end ChaplyginBlowup.Seed
