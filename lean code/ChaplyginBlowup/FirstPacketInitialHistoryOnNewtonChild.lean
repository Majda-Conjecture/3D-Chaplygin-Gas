import ChaplyginBlowup.FirstPacketExactOuterChildOnRay
import ChaplyginBlowup.FirstPacketClosedSolutionOnExactFlow
import ChaplyginBlowup.FirstPacketLowAmplitudeAtScale
import ChaplyginBlowup.FirstPacketHistoryAtZero
import ChaplyginBlowup.OuterStageLogFrequency

/-! Fixed-order initial traces of the velocity and sound difference of the
selected first Newton solution and its physical seed. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace EulerPacketMovingFrame
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- The two initial traces of a specified pair of physical flows at the
order of the first Newton solve. -/
def FirstPacketInitialHistoryAtOrder (p : ℕ) (f : ℝ) (seed first : Flow) : Prop :=
  ∃ (V : List Space → Trace 0 (HilbertSpatialL2 Space)) (C : List Space → Trace 0 (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo p (fun l => V l t)) ∧
    (∀ t, HasSpatialWeakDerivativesTo p (fun l => C l t)) ∧
    (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => first.v t x-seed.v t x) ∧
    (∀ t, (C [] t : Space → ℝ) =ᵐ[volume] fun x => (first.ρ t x)⁻¹-(seed.ρ t x)⁻¹) ∧
    ‖spatialSobolevTraceSize V p+spatialSobolevTraceSize C p‖ ≤ f⁻¹

set_option maxRecDepth 15000 in
set_option maxHeartbeats 22000000 in
/-- The cutoff and the cost of the actual finite graph are fixed before
the Mach neighbourhood. The argument uses Lu's singleton history estimate. -/
theorem eventually_first_packet_initial_history_on_newton_child {D : ℝ} (hD : 0 < D)
    (p N : ℕ) (hp : 1 ≤ p) (price : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let f := outerLayerFrequency z 0
      ∀ {seed : ExactOuterLayer μ z 0} {first : ExactOuterLayer μ z 1}
        {K R Rmean U Pparent P₀ ε Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
        {bLin b : ℕ} {hb : 6 ≤ b} {hμ : 0 < μ} {hf : 1 ≤ f} {hR : 1 ≤ R}
        (ray : FirstOuterRayPhysicalFlow μ S (Real.exp (-8*z)) K (Function.uncurry seed.flow.v)),
        ray.data.Θ ≤ 4*X^2 → ray.data.σ = Real.sqrt ((X^2)⁻¹) →
        ray.data.hchild = outerShearSize z 1 → U ≤ price*z →
        IsFirstPacketExactOuterChild ray hμ hf hR p bLin b hb N Rmean U Pparent P₀
          (Real.exp (z^(3/2:ℝ)/4)) ε X Ch εsolver Csolver Bphys γ Cq Dq first →
        FirstPacketInitialHistoryAtOrder p f seed.flow first.flow := by
  let coeff := firstPacketHistoryCoefficient p N
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD))
  have orderGrow := (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp grow
  filter_upwards [grow.eventually (eventually_ge_atTop (16:ℝ)),
    orderGrow.eventually (eventually_ge_atTop (max (((p:ℝ)+1)^16) ((4*coeff)*price)))]
    with μ large enough
  intro X z S f seed first K R Rmean U Pparent P₀ ε Ch εsolver Csolver
    Bphys γ Cq Dq bLin b hb hμ hf hR ray theta sigma height profile cert
  have hz : 16 ≤ z := large
  have hz₁ : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 16).trans hz
  have order : ((p:ℝ)+1)^16 ≤ Real.sqrt (Real.sqrt z) := (le_max_left _ _).trans enough
  have selected : (4*coeff)*price ≤ Real.sqrt (Real.sqrt z) := (le_max_right _ _).trans enough
  have coeff₀ : 0 ≤ coeff := by unfold coeff firstPacketHistoryCoefficient; dsimp only; positivity
  have paid := outer_log_frequency_pays_scheduled_cost (z := z) 0 hz₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) coeff₀) profile le_rfl selected
  have historyPrice : coeff*U ≤ Real.log f/4 := by linarith only [paid]
  have frame : z^4 = X := by
    change (X^(1/4:ℝ))^4 = X
    have nonneg : 0 ≤ X := Real.rpow_nonneg hμ.le _
    rw [← Real.rpow_natCast,← Real.rpow_mul nonneg]
    norm_num
  obtain ⟨_,_,_,_,_,_,_,_,packet⟩ := cert
  obtain ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,leading,_,activation,P,_,_,common,actual,_,_,_,_⟩ := packet
  obtain ⟨correction,same,cutoff⟩ := actual.2.closed_newton_solution_on_field
  let φ₀ := innerSL ℝ n₀
  have unit : ‖φ₀‖ ≤ 1 := by
    rw [show ‖φ₀‖ = ‖n₀‖ from innerSL_apply_norm ℝ n₀,first_outer_phase_normal_eq_axis_two]
    simp [axis,PiLp.norm_single]
  have phase (y : Space) : φ₀ ((ray.maps 0).symm y) = φ₀ y :=
    congrArg φ₀ ((ray.initial ((ray.maps 0).symm y)).symm.trans ((ray.maps 0).apply_symm_apply y))
  have one : 1 ≤ U := (le_add_of_nonneg_right P.exponent_nonneg).trans common.1
  have radius : ray.data.δ ≤ 1 := ray.amplitude_radius.trans_le
    (Real.exp_le_one_iff.mpr (by linarith only [hz]))
  obtain ⟨V₀,C₀,weakV,weakC,repV,repC,bound⟩ := initial_history_of_first_packet_readouts
    (hT := ray.time_pos) geometry hR one hz leading.1 (ray.initial_phase_unit ray.data.center)
    radius (by simpa only [frame] using theta) (by simpa only [frame] using sigma) height hp order
    (show Dq+4 ≤ (N:ℝ) by linarith only [cutoff,Nat.cast_nonneg (α := ℝ) p]) φ₀ unit phase
    (by rw [show ray.data.amplitude*geometryActivationWeight geometry hμ.le hEnd
      (leftEndpoint ray.time_pos.le) = ray.data.amplitude*1 from congrArg (ray.data.amplitude * ·) activation,
      mul_one]) seed.flow P correction common historyPrice
  exact ⟨V₀,C₀,weakV p,weakC p,
    fun t => by simpa only [same] using repV t,
    fun t => by simpa only [same] using repC t,bound p le_rfl⟩

end ChaplyginBlowup.Seed
