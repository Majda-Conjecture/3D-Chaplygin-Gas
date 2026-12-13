import ChaplyginBlowup.FirstChildSecondPacketAtSpatialCenter
import ChaplyginBlowup.TransverseClosedHistoryHessian
import ChaplyginBlowup.SeedEulerEffectiveCurvature
import Mathlib.Analysis.Real.Pi.Bounds

/-! The physical positive history uses the same density, old activation,
and transverse frames as the selected second packet. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

set_option maxRecDepth 12500 in
set_option maxHeartbeats 16000000 in
/-- Read the physical curvature and the frame equation on the original
positive history. The signed curvature has the same dimensionless budget
before and after changing from slow to physical time. -/
theorem CenteredPacketProfileParticles.physical_history_curvature
    {μ z U R Bflow Cnext seedTime absolute budget : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ)
    (clock : μ * child.target ≤ seedTime) (small : budget ≤ 1) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let s : I := ⟨child.target,window.1.le,window.2.1.le.trans window.2.2.2.2.1.le⟩
    let X (p : SpaceTime) := Φ p.1 p.2
    let v := Function.uncurry child.flow.v
    ∀ (Q₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space)
      (Q Q₁ : Space → Trace T (EuclideanSpace ℝ (Fin 2) →L[ℝ] Space)),
    (∀ a (t : I), Q a t = (velocityJacobian X (t,a)).comp Q₀) →
    (∀ a (t : I), Q₁ a t = (velocityJacobian v (flowLift X (t,a))).comp (Q a t)) →
    ∃ C : ℝ, 0 ≤ C ∧ C * (s:ℝ)^2 ≤ 1 ∧ 0 < 1 - C * ((s:ℝ)/Real.pi)^2 ∧
    ∃ H : Space → Trace T (Space →L[ℝ] Space), ContDiff ℝ ∞ H ∧
      (∀ a (t : I), H a t =
        fderiv ℝ (gradient (fun x : Space => (1-((child.flow.ρ t x)⁻¹)^2)/2)) (Φ t a)) ∧
      (∀ a (t : I), t ≤ s → (H a t).adjoint = H a t ∧ ‖H a t‖ ≤ μ^2 * absolute ∧
        ∀ e : Space, ⟪H a t e,e⟫_ℝ ≤ C * ‖e‖^2) ∧
      ∀ a t, t ∈ Ioo 0 (s:ℝ) →
        HasDerivAt (traceExtension (s.property.1.trans s.property.2) (Q₁ a))
          (-((traceExtension (s.property.1.trans s.property.2) (H a) t).comp
            (traceExtension (s.property.1.trans s.property.2) (Q a) t))) t := by
  intro T I s X v Q₀ Q Q₁ hQ hQ₁
  let c (p : SpaceTime) := (child.flow.ρ p.1 p.2)⁻¹
  obtain ⟨_,_,_,_,regular,hX,_,_,_,_,action,_⟩ := center.ray
  have hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have smooth := window.2.2.2.2.2.2.2.1
  have solves := window.2.2.2.2.2.2.1
  have hMom (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (s:ℝ)) (x : Space) :
      momentumResidual (fun p => (c p)⁻¹) v (t,x) = 0 := by
    simp only [c,inv_inv]
    exact solves.momentum_residual_zero ⟨ht.1,ht.2.trans_le s.property.2⟩ x
  obtain ⟨H,hH,read,rate⟩ := exists_transverseClosedHistoryHessian_of_momentum hT regular s
    hX smooth.fst smooth.snd hMom Q₀ Q Q₁ hQ hQ₁
  have physical (a : Space) (t : I) : H a t =
      fderiv ℝ (gradient (fun x : Space => (1-((child.flow.ρ t x)⁻¹)^2)/2)) (Φ t a) := by
    rw [read]
    unfold velocityJacobian flowLift gradient
    simp only [chaplyginEnthalpy,inv_inv]
  obtain ⟨hL,K,hK,paid,upper⟩ := action
  let C := μ^2*K
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) hK
  have cost : C * (s:ℝ)^2 ≤ 1 := calc
    _ = (μ*child.target)^2*K := by change (μ^2*K)*child.target^2 = _; ring
    _ ≤ seedTime^2*K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le clock 2) hK
    _ ≤ 1 := paid.trans small
  have gap : 0 < 1-C*((s:ℝ)/Real.pi)^2 := by
    rw [div_pow,← mul_div_assoc,sub_pos]
    have hπ : (1:ℝ) < Real.pi := (by norm_num : (1:ℝ) < 3).trans Real.pi_gt_three
    have hPiSq : (1:ℝ) < Real.pi^2 := by
      simpa only [one_pow] using (pow_lt_pow_left₀ hπ zero_le_one (by decide : (2:ℕ) ≠ 0))
    apply (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    simpa only [one_mul] using cost.trans_lt hPiSq
  refine ⟨C,hC,cost,gap,H,hH,physical,?_,rate⟩
  intro a t ht
  have htime : μ*(t:ℝ)/μ = t := by field_simp [hμ.ne']
  let τ := μ*(t:ℝ)
  have hτ : τ ∈ Icc 0 (μ*child.target) :=
    ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left ht hμ.le⟩
  let A := slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) a)
  obtain ⟨_,bound,_⟩ := upper a
  have hBound := bound τ hτ
  change A.adjoint = A ∧ ‖A‖ ≤ absolute ∧ ∀ e : Space, ⟪A e,e⟫_ℝ ≤ K*‖e‖^2 at hBound
  have scaled : H a t = μ^2 • A := by
    rw [show A = slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) a) from rfl,
      slowPressureSpatialHessian_eq_scaled,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hμ.ne'),one_smul]
    change H a t = fderiv ℝ (gradient (fun x : Space => (1-((child.flow.ρ (μ*(t:ℝ)/μ) x)⁻¹)^2)/2))
      (Φ (μ*(t:ℝ)/μ) a)
    rw [htime,physical]
  rw [scaled]
  refine ⟨by rw [map_smul,hBound.1],?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (sq_nonneg μ)]
    exact mul_le_mul_of_nonneg_left hBound.2.1 (sq_nonneg μ)
  · intro e
    rw [smul_apply,real_inner_smul_left,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBound.2.2 e) (sq_nonneg μ)

abbrev FirstChildSecondCenterData.physical_history_curvature
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ) :=
  @CenteredPacketProfileParticles.physical_history_curvature μ z U R Bflow Cnext seedTime absolute budget child Φ hμ window center.profile_particles

end ChaplyginBlowup.Seed
