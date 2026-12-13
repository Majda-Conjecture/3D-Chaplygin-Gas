import ChaplyginBlowup.FirstPacketExactPhysicalCurvature
import ChaplyginBlowup.FirstPacketClosedSolutionOnExactFlow
import ChaplyginBlowup.FirstPacketExactOuterChildOnRay
import ChaplyginBlowup.FirstPacketHessianClockAtTolerance

/-! The first selected exact child has the manuscript curvature budget
at the same Mach number as its ray, finite sum and correction. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 13000 in
set_option maxHeartbeats 25000000 in
theorem eventually_first_corrected_child_physical_curvature_at_mach
    {D : ℝ} (hD : 0 < D) (Ch : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let z := X^(1/4:ℝ)
      let Tseed := 6*X^(-(498:ℝ))/μ
      let C := max Ch 96
      ∀ {S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)) (hμ : 0 < μ)
        {R : ℝ} {hf : 1 ≤ outerLayerFrequency z 0} {hR : 1 ≤ R}
        {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
        {Rmean U Pparent P₀ Yquarter ε εsolver Csolver Bphys γ Cq Dq : ℝ}
        {child : ExactOuterLayer μ z 1},
        2 ≤ q → S/μ ≤ Tseed →
        IsFirstPacketExactOuterChild (old := old) ray hμ hf hR q bLin b hb N
          Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child →
        ExactPhysicalPacketCurvature (S/μ)
          ((C+2*C*(64*Real.exp 6+1)+3)*(μ^2*outerShearSize z 0*outerShearSize z 1)) (1/8) child.flow := by
  have hC : 0 ≤ max Ch 96 := (by norm_num : (0:ℝ) ≤ 96).trans (le_max_right _ _)
  filter_upwards [eventually_first_packet_hessian_clock_at_tolerance hD hC (by norm_num : (0:ℝ) < 1/16) le_rfl] with μ clock
  intro X z Tseed C S ℓ K old ray hμ R hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter ε εsolver Csolver
    Bphys γ Cq Dq child hq window selected
  obtain ⟨hX,hY,scale,mach,massGate,tailGate,pay⟩ := clock
  change 1 ≤ X at hX
  obtain ⟨time,parent⟩ := pay ray.time_pos.le window
  have hz : 0 ≤ z := Real.rpow_nonneg (zero_le_one.trans hX) _
  obtain ⟨_target,_clock,_matrix,_cap,_normal,_amplitude,_coupling,_tilt,prepared⟩ := selected
  obtain ⟨_F,_F₁,_V,_V₁,_geometry,_hEnd,_a,_profiles,_leading,_hg,_hg₀,_P,_parity,_second,_cost,
    atSum,_low,_graphs,_radial,phase⟩ := prepared
  obtain ⟨spatial,exactFlow⟩ := atSum
  obtain ⟨_old,_phase,_normal,_levels,smooth,_remaining⟩ :=
    phase (freq := outerLayerFrequency z 0) (zero_lt_one.trans_le hf).ne'
  obtain ⟨correction,same,order⟩ := exactFlow.closed_newton_solution_on_field
  have paid := correction.exact_enthalpy_of_first_prepared_curvature hq order hμ hX hz hC smooth
    ⟨hY,scale,mach,time,massGate,tailGate,parent,spatial⟩
  rw [same] at paid
  have frame : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hX)]
    norm_num
  have shear : outerShearSize z 0 = X^1000 := by change (z^4)^1000 = _; rw [frame]
  simpa only [shear,show outerShearSize z 1 = Real.exp z from rfl] using exactFlow.physical_curvature_of_enthalpy paid

end ChaplyginBlowup.Seed
