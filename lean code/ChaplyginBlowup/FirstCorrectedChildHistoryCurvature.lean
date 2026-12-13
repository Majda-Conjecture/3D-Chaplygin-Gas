import ChaplyginBlowup.ExactPacketSlowHistoryCurvature
import ChaplyginBlowup.FirstPacketHessianClockAtTolerance
import ChaplyginBlowup.FirstPacketParentBudgetForHistory
import ChaplyginBlowup.FirstPacketSpatialHessianOnActualParent
import ChaplyginBlowup.FirstPacketClosedSolutionOnExactFlow
import ChaplyginBlowup.FirstPacketExactOuterChildOnRay

/-! Positive curvature of the actual first child on the full seed clock
for the one-ended ray history problem. The tolerance is specified before
Mach and is checked on the same finite prefix and corrected field. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 31000000 in
theorem eventually_first_corrected_child_history_curvature
    {Rm L Cf Cw Ct Kstate Ch price budget : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) (hCt : 0 ≤ Ct)
    (hK : 0 < Kstate) (hCh : 0 ≤ Ch) (hbgt : 0 < budget) (bLin N : ℕ) (hN : 2 ≤ N) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let seedTime := 6*X^(-(498:ℝ))
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let G := 1+(1+Rm)*Real.log (X^L)
      let ℓ := Real.exp (-8*z)
      let K := Real.exp (Cf*G)
      let C := max Ch 96
      ∀ {old : ExactOuterLayer μ z 0} (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v))
        (hμ : 0 < μ) {Rseed R : ℝ} {hf : 1 ≤ outerLayerFrequency z 0} {hR : 1 ≤ R}
        {q b : ℕ} {hb : 6 ≤ b}
        {Rmean U Pparent P₀ Yquarter ε εsolver Csolver Bphys γ Cq Dq : ℝ}
        {child : ExactOuterLayer μ z 1},
        2 ≤ q → 1 ≤ Rseed → T < seedTime/μ → U ≤ price*z →
        ray.data.targetTime = outerSlowWidth z 0 → ray.data.Θ ≤ 4*X^2 →
        ray.data.σ = Real.sqrt ((X^2)⁻¹) → ray.data.hchild = outerShearSize z 1 →
        SeedMachStateBound (seedTime/μ) μ Kstate old.flow →
        SeedMachEnthalpyHessianBound (seedTime/μ) μ X Ch old.flow →
        FirstOuterSeedState true T (seedTime/μ) (X^L) Rseed G b old.flow (Cw*G) →
        FirstOuterRayVelocityNormalTimeClass ray (Ct*G) →
        IsFirstPacketExactOuterChild (old := old) ray hμ hf hR q bLin b hb N
          Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child →
        SlowPacketHistoryCurvature μ S seedTime
          ((C+2*C*(64*Real.exp 6+1)+3)*outerShearSize z 0*outerShearSize z 1) budget child.flow := by
  let η := min (1/16:ℝ) (budget/(72*Real.pi^2))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hbgt (by positivity))
  have hη₁ : η ≤ 1/16 := min_le_left _ _
  have hC : 0 ≤ max Ch 96 := hCh.trans (le_max_left _ _)
  obtain ⟨D,C₁,hD,_hC₁,inverse⟩ := exists_first_packet_parent_inverse_budget_on_seed_state bLin hRm hL hCw hCf hK
  have hessian := eventually_first_packet_spatial_hessian_on_actual_parent N hN (Cprofile := price)
    hRm hL hCf hCw hCt hD hCh hη
  have clock := eventually_first_packet_hessian_clock_at_tolerance (mul_pos hRm (zero_lt_one.trans_le hL)) hC hη hη₁
  filter_upwards [inverse,hessian,clock] with μ parents finite numeric
  intro X z seedTime S T G ℓ K C old ray hμ Rseed R hf hR q b hb Rmean U Pparent P₀ Yquarter ε εsolver
    Csolver Bphys γ Cq Dq child hq hRseed inside coefficient target theta sigma height state oldH weighted times selected
  obtain ⟨hX,hY,scale,mach,massGate,tailGate,numbers⟩ := numeric
  obtain ⟨time,oldBudget⟩ := numbers ray.time_pos.le inside.le
  have hz : 1 ≤ z := Real.one_le_rpow hX (by norm_num)
  have inverse := parents ray.time_pos inside.le state weighted
  obtain ⟨_t,_clock,_matrix,_cap,_normal,_amplitude,_coupling,_tilt,prepared⟩ := selected
  obtain ⟨_F,_F₁,_V,_V₁,_geometry,_hEnd,_a,_profiles,leading,hg,_hg₀,P,_parity,second,cost,
    atSum,_low,_graphs,_radial,phase⟩ := prepared
  have sharp := finite ray hRseed inside target theta sigma height oldH weighted times inverse
    leading P cost coefficient (fun t => ⟨mul_pos leading.1 (hg t).1,(hg t).2⟩) second
  obtain ⟨_fixedSpatial,exactFlow⟩ := atSum
  obtain ⟨_old,_phase,_normal,_levels,smooth,_remaining⟩ :=
    phase (freq := outerLayerFrequency z 0) (zero_lt_one.trans_le hf).ne'
  obtain ⟨correction,same,order⟩ := exactFlow.closed_newton_solution_on_field
  have physical := correction.exact_enthalpy_with_first_packet_tolerance hq order hμ hX (zero_le_one.trans hz)
    hC hη oldBudget smooth ⟨hY,scale,mach,time,massGate,tailGate,oldBudget.trans hη₁,sharp⟩
  rw [same] at physical
  have frame : z^4 = X := by
    change 1 ≤ X at hX
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hX)]
    norm_num
  have width : outerSlowWidth z 0 = X^(-(498:ℝ)) := by
    change ((z^4)^498)⁻¹ = _
    rw [frame,Real.rpow_neg (zero_le_one.trans hX),Real.rpow_ofNat]
  have six : seedTime ≤ 6*S := by
    change 6*X^(-(498:ℝ)) ≤ 6*(outerSlowWidth z 0+6*outerSlowWidth z 1)
    rw [← width]
    linarith only [outerSlowWidth_pos hz 1]
  have seed₀ : 0 ≤ seedTime := mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hX) _)
  have tolerance : (2*η)*(36*Real.pi^2) ≤ budget := calc
    _ = η*(72*Real.pi^2) := by ring
    _ ≤ _ := (le_div_iff₀ (by positivity : (0:ℝ) < 72*Real.pi^2)).mp (min_le_right _ _)
  let absolute := (C+2*C*(64*Real.exp 6+1)+3)*outerShearSize z 0*outerShearSize z 1
  have size : (max Ch 96+2*max Ch 96*(64*Real.exp 6+1)+3)*(μ^2*X^1000*Real.exp z) = μ^2*absolute := by
    change _ = μ^2*((C+2*C*(64*Real.exp 6+1)+3)*(z^4)^1000*Real.exp z)
    rw [frame]
    dsimp only [C]
    ring
  rw [size] at physical
  exact physical.slow_time_on_seed_clock hμ seed₀ six tolerance

end ChaplyginBlowup.Seed
