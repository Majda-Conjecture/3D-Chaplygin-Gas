import ChaplyginBlowup.ExactPacketSlowHistoryCurvature
import ChaplyginBlowup.ExactPacketSlowHessianRegularity
import ChaplyginBlowup.RayHistoryH1UpperCurvature
import ChaplyginBlowup.ClosedSlabFlowEvolution

/-! The positive history in Lemma 6.1 along the actual particle maps.
The coefficient is the Hessian of the slow pressure formed from the
same physical density, evaluated at the slow-time particle position. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

/-- The same upper curvature works for every label and every Sobolev
competitor whose left trace vanishes. -/
def SlowParticleHistoryAction (μ activation seedTime absolute budget : ℝ) (f : Flow)
    (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  ∃ h : 0 < activation, ∃ K : ℝ, 0 ≤ K ∧ seedTime^2*K ≤ budget ∧
    ∀ a : Space,
      let H (τ : ℝ) := slowPressureSpatialHessian μ f (τ,Φ (τ/μ) a)
      ∃ hH : ContinuousOn H (Icc 0 activation),
        (∀ τ ∈ Icc 0 activation, (H τ).adjoint = H τ ∧ ‖H τ‖ ≤ absolute ∧
          ∀ e : Space, ⟪H τ e,e⟫_ℝ ≤ K*‖e‖^2) ∧
        ∀ w : H1 (E := Space) activation, trace h w (leftEndpoint h.le) = 0 →
          (1/2:ℝ)*‖(w : Graph activation Space).snd‖^2 ≤ historyForm h hH w w ∧
          (1/2:ℝ)*(∫ τ in 0..activation, ‖(w : Graph activation Space).snd τ‖^2) ≤
            ∫ τ in 0..activation, ‖(w : Graph activation Space).snd τ‖^2 -
              ⟪H τ (traceExtension h.le (trace h w) τ),traceExtension h.le (trace h w) τ⟫_ℝ

theorem SlowPacketHistoryCurvature.particle_action
    {μ S seedTime absolute budget absPhys budgetPhys T t₀ : ℝ} {f : Flow}
    (curvature : SlowPacketHistoryCurvature μ S seedTime absolute budget f)
    (physical : ExactPhysicalPacketCurvature (S/μ) absPhys budgetPhys f)
    (hμ : 0 < μ) (ht₀ : 0 < t₀) (historyWindow : t₀ ≤ T) (window : T ≤ S/μ)
    (seed : S ≤ seedTime) (small : budget ≤ 1)
    {Φ : ℝ → Space ≃ₜ Space}
    (regular : ClosedSlabFlowRegularity T (fun w => Φ w.1 w.2) (Function.uncurry f.v)) :
    SlowParticleHistoryAction μ (μ*t₀) seedTime absolute budget f Φ := by
  let length := μ*t₀
  have positive : 0 < length := mul_pos hμ ht₀
  have old : length ≤ S := by
    change μ*t₀ ≤ S
    rw [mul_comm]
    exact (le_div_iff₀ hμ).mp (historyWindow.trans window)
  obtain ⟨K,hK,paid,spatial⟩ := curvature
  have cost : K*length^2 ≤ 1 := calc
    _ = length^2*K := mul_comm _ _
    _ ≤ seedTime^2*K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ positive.le (old.trans seed) 2) hK
    _ ≤ _ := paid.trans small
  obtain ⟨smooth,symmetry⟩ := physical.slow_hessian_regular hμ (positive.trans_le old) le_rfl
  refine ⟨positive,K,hK,paid,?_⟩
  intro a H
  let I := Icc (0:ℝ) length
  have map : MapsTo (fun τ : ℝ => (τ/μ,a)) I (Icc (0:ℝ) T ×ˢ (univ : Set Space)) := by
    intro τ hτ
    exact ⟨⟨div_nonneg hτ.1 hμ.le,(div_le_iff₀ hμ).mpr (hτ.2.trans
      ((mul_le_mul_of_nonneg_left historyWindow hμ.le).trans_eq (mul_comm μ T)))⟩,mem_univ a⟩
  have path : ContinuousOn (fun τ : ℝ => Φ (τ/μ) a) I :=
    regular.continuous_position.comp ((continuous_id.div_const μ).prodMk continuous_const).continuousOn map
  have inside : MapsTo (fun τ : ℝ => (τ,Φ (τ/μ) a)) I (Icc (0:ℝ) S ×ˢ (univ : Set Space)) :=
    fun τ hτ => ⟨⟨hτ.1,hτ.2.trans old⟩,mem_univ _⟩
  have continuousH : ContinuousOn H I := smooth.continuousOn.comp (continuous_id.continuousOn.prodMk path) inside
  have bound (τ : ℝ) (ht : τ ∈ I) : (H τ).adjoint = H τ ∧ ‖H τ‖ ≤ absolute ∧
      ∀ e : Space, ⟪H τ e,e⟫_ℝ ≤ K*‖e‖^2 :=
    ⟨symmetry _ (inside ht),spatial ⟨τ,(inside ht).1⟩ (Φ (τ/μ) a)⟩
  refine ⟨continuousH,bound,?_⟩
  intro w left
  have form := historyForm_coercive_of_upper_curvature positive hK cost continuousH
    (fun τ ht => (bound τ ht).2.2) w left
  refine ⟨form,?_⟩
  rwa [← timeL2_norm_sq positive.le,← historyForm_self_eq_integral positive continuousH]

end ChaplyginBlowup.Seed
