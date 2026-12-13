import ChaplyginBlowup.OuterPositivePacketForwardGeometry
import ChaplyginBlowup.SecondPacketEarlySizeBudget
import ChaplyginBlowup.RayGeometryActivationNorm
import ChaplyginBlowup.PacketRelativeSizeOnFullWindow

/-! The old closed history and the initial part of the forward window
are exponentially small compared with their own target peak. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace EulerPacketMovingFrame
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray

def OuterPacketRelativeSize {Label : Type*} (D : PhysicalGeometryData Label) (xPrev P : ℝ) : Prop :=
  D.s₀⁻¹ ≤ 2*P ∧
  (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ Real.exp (-xPrev/32)*D.targetSize) ∧
  (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ Real.exp (-xPrev/32)*D.targetSize) ∧
  (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) ∧
  0 < D.amplitude ∧ Real.log D.amplitude ≤ -xPrev/32

set_option maxHeartbeats 10000000 in
theorem eventually_outer_material_packet_relative_size {Dmach Cnext : ℝ} (hMach : 0 < Dmach)
    (hNext : 0 ≤ Cnext) (CH : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/Dmach))^(1/4:ℝ)
      ∀ (j : ℕ) {next : ExactOuterLayer μ z (j+1)} {Φ : ℝ → Space ≃ₜ Space} {u : Space → ℝ → Space}
        {D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (j+1))))}
        {F F₁ Z Z₁ : ℝ → ℝ} {seedTime absolute U R Bflow : ℝ},
        IsOuterPacketForwardGeometry next Φ u D F F₁ Z Z₁ →
        OuterPacketPositiveRayHistory next seedTime absolute Φ →
        OuterParentOnNextWindow next U R Bflow Cnext Φ →
        let P := outerPacketHistoryLabelCost μ z Cnext CH (j+1)
        SlowRayLabelCoefficientBounds μ next.nextPacketStop P next.flow Φ →
        (∀ a t, t ∈ Icc 0 (μ*next.target) → ‖u a t‖ ≤ P^34) →
        OuterPacketRelativeSize D (outerFrameScale z (j+1)) P := by
  obtain ⟨C,hC,bound⟩ := exists_outer_history_label_log_bound hMach hNext CH
  obtain ⟨v₀,early⟩ := eventually_atTop.1 (eventually_second_packet_early_size_budget 1 C (zero_le_one.trans hC))
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hMach)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  filter_upwards [self_mem_nhdsWithin,fast.eventually (eventually_ge_atTop (max 1 v₀))] with μ positive threshold
  intro z j next Φ u D F F₁ Z Z₁ seedTime absolute U R Bflow geometry history window P coeff size
  have hμ : 0 < μ := positive
  have hz : 1 ≤ z := (le_max_left _ _).trans threshold
  let v := outerFastScale z j
  have seed : z ≤ v := initial_scale_le_outerFastScale hz j
  have hv : 0 ≤ v := zero_le_one.trans (hz.trans seed)
  obtain ⟨two,logP⟩ := bound hμ hz (log_mach_inverse_on_outer_initial_scale hMach hμ).le j
  have hp : 0 < P := (by norm_num : (0:ℝ) < 2).trans_le two
  have power : (outerFastScale z (j+2))^(7/16:ℝ) = v^(7/4:ℝ) := by
    change ((v^2)^2)^(7/16:ℝ) = _
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul hv]; norm_num
  have growth : P ≤ 1*Real.exp (C*v^(7/4:ℝ)) := by
    rw [one_mul,← Real.exp_log hp]
    exact Real.exp_le_exp.mpr (logP.trans_eq (congrArg (C*·) power))
  let L := μ*next.target
  let X := slowParticleMap μ Φ
  let n := EulerPacketCrossProduct.cross next.normal next.amplitudeDirection
  let m₀ := particleFlowActivationCovector X (L,0) n
  let s₀ := ‖(velocityJacobian X (L,0)).adjoint n‖⁻¹
  have last : L ≤ μ*next.nextPacketStop := mul_le_mul_of_nonneg_left
    (window.advance.le.trans window.target_before_stop.le) hμ.le
  have atL : L ∈ Icc 0 (μ*next.nextPacketStop) := ⟨(mul_pos hμ window.target_pos).le,last⟩
  obtain ⟨_,full,_,normN,normM,read,hn,_⟩ := history
  change ‖n‖ = 1 at normN
  change ‖m₀‖ = 1 at normM
  change transportedPhaseCovector X m₀ (L,0) = s₀ • n at read
  have sPos : 0 < s₀ := by
    have nz := ((full.2.2 (0:Space) L atL).2.2.2.2.2 m₀ hn).2.1
    change transportedPhaseCovector X m₀ (L,0) ≠ 0 at nz
    rw [read] at nz
    exact lt_of_le_of_ne (inv_nonneg.mpr (norm_nonneg _)) (fun e => nz (by rw [← e,zero_smul]))
  have inv : s₀⁻¹ ≤ P := by
    have b := (velocityJacobian X (L,0)).adjoint.le_opNorm n
    rw [adjoint.norm_map,normN,mul_one] at b
    dsimp only [s₀]; rw [inv_inv]
    exact b.trans ((coeff L atL).1 0).1
  have near := D.activation_ray_norm_le_twice_scale D.center
  rw [geometry.ray,geometry.activation] at near
  change ‖transportedPhaseCovector X m₀ (L,(D.center:Space))‖ ≤ 2*D.s₀ at near
  rw [geometry.center,read,norm_smul,Real.norm_of_nonneg sPos.le,normN,mul_one] at near
  have inverse : D.s₀⁻¹ ≤ 2*P := calc
    _ = 2*(2*D.s₀)⁻¹ := by rw [mul_inv_rev]; ring
    _ ≤ 2*s₀⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ sPos near) zero_le_two
    _ ≤ _ := mul_le_mul_of_nonneg_left inv zero_le_two
  have prev (a : Metric.closedBall (0:Space) (Real.exp (-8*outerFastScale z (j+1)))) (τ : ℝ)
      (ht : τ ∈ Icc 0 D.t₀) : ‖D.r a τ‖*‖D.w a τ‖ ≤ (2*P^36)*D.s₀ := by
    rw [geometry.activation] at ht
    have cap := (inverseFlowJacobian X (τ,a)).adjoint.le_opNorm m₀
    rw [adjoint.norm_map,normM,mul_one] at cap
    have rayCap : ‖D.r a τ‖ ≤ P := by
      rw [geometry.ray]
      exact cap.trans ((coeff τ ⟨ht.1,ht.2.trans last⟩).1 a).2.1
    rw [geometry.amplitude]
    calc
      _ ≤ P*P^34 := mul_le_mul rayCap (size a τ ht) (norm_nonneg _) hp.le
      _ = (P^35*D.s₀⁻¹)*D.s₀ := by rw [mul_assoc,inv_mul_cancel₀ D.ray_scale_pos.ne',mul_one,pow_succ]; ring
      _ ≤ (P^35*(2*P))*D.s₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inverse (by positivity)) D.ray_scale_pos.le
      _ = _ := by rw [pow_succ P 35]; ring
  have slope := (Real.sqrt_pos.mp (geometry.angle ▸ D.sigma_pos))
  have sq : D.σ^2 = next.tilt := by rw [geometry.angle,Real.sq_sqrt slope.le]
  have rate := second_packet_tilt_growth_rate D.sigma_pos sq (z := v) next.tiltRange.2
  obtain ⟨past,short⟩ := early v (((le_max_right _ _).trans threshold).trans seed)
    hp.le D.Theta_pos.le geometry.horizon growth rate
  have one : Real.exp (-(v^4)/32) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hv 4)) (by norm_num))
  have geom := geometry.comparison
  have global := geom.full_size_le_of_history (by positivity : 0 ≤ 2*P^36) prev (past.trans one) (short.trans one)
  have product : 0 < D.δ*D.hchild := by rw [geometry.cutoff,geometry.height]; exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have αpos := pos_of_mul_pos_left (geom.amplitude_normalization ▸ product) geom.target_positive.le
  have peak : D.δ*D.hchild ≤ 1 := by
    rw [geometry.cutoff,geometry.height]
    change Real.exp (-8*v^2)*Real.exp (v^2) ≤ 1
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg v])
  have p36 : P ≤ P^36 := by simpa only [pow_one] using pow_le_pow_right₀ (one_le_two.trans two) (by decide : 1 ≤ 36)
  have pre : 4*D.Θ*D.δ*D.hchild/D.s₀ ≤ 4*D.Θ*(2*P^36) := calc
    _ = (4*D.Θ)*(D.δ*D.hchild)*D.s₀⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ (4*D.Θ)*1*(2*P) := mul_le_mul (mul_le_mul_of_nonneg_left peak (by positivity [D.Theta_pos]))
      inverse (inv_nonneg.mpr D.ray_scale_pos.le) (by positivity [D.Theta_pos])
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p36 zero_le_two) (by positivity [D.Theta_pos])
  have αsmall := geom.amplitude_exponential.trans
    ((mul_le_mul_of_nonneg_right pre (Real.exp_nonneg _)).trans past)
  refine ⟨inverse,?_,fun a τ ht => (div_le_iff₀ geom.target_positive).mp ((geom.early_size a τ ht).trans short),
    global,αpos,(Real.log_le_log αpos αsmall).trans_eq (Real.log_exp _)⟩
  intro a τ ht
  let g := 1/(4*D.σ)
  have hex : Real.exp (-g)*Real.exp g = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ ≤ (2*P^36)*D.s₀ := prev a τ ht
    _ = ((2*P^36)*Real.exp (-g))*(D.s₀*Real.exp g) := by
      rw [show ((2*P^36)*Real.exp (-g))*(D.s₀*Real.exp g) = ((2*P^36)*D.s₀)*(Real.exp (-g)*Real.exp g) by ring,hex,mul_one]
    _ ≤ ((2*P^36)*Real.exp (-g))*(4*D.Θ*D.targetSize) := mul_le_mul_of_nonneg_left geom.target_growth (by positivity)
    _ = (4*D.Θ*(2*P^36)*Real.exp (-g))*D.targetSize := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right past geom.target_positive.le

end ChaplyginBlowup.Seed
