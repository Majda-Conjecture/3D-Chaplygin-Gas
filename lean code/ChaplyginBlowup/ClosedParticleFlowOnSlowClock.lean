import ChaplyginBlowup.ClosedSlabFlowPhysicalTime
import ChaplyginBlowup.ClosedSlabFlowOnShorterWindow

/-! Reparametrize a given physical flow on a shorter slow cylinder.
Its spatial Jacobian differentiates the original particle maps in the label. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Acoustic

theorem ClosedSlabFlowRegularity.to_slow_time {μ T S : ℝ} (hμ : 0 < μ) (window : S/μ ≤ T)
    {X v : SpaceTime → Space} (regular : ClosedSlabFlowRegularity T X v) :
    ClosedSlabFlowRegularity S (fun w => X (w.1/μ,w.2)) (fun w => μ⁻¹ • v (w.1/μ,w.2)) := by
  let u (w : SpaceTime) := μ⁻¹ • v (w.1/μ,w.2)
  have undo : (fun w : SpaceTime => (μ⁻¹)⁻¹ • u (w.1/μ⁻¹,w.2)) = v := by
    funext w
    simp only [u,inv_inv,div_inv_eq_mul,mul_div_cancel_right₀ _ hμ.ne',smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  have back : ClosedSlabFlowRegularity (S/μ) X (fun w => (μ⁻¹)⁻¹ • u (w.1/μ⁻¹,w.2)) := by
    rw [undo]
    exact regular.on_shorter_window window
  obtain ⟨result,_jac⟩ := ClosedSlabFlowRegularity.to_physical_time (v := u) (inv_pos.mpr hμ) back
  have clock : S/μ/μ⁻¹ = S := by field_simp
  have same : (fun w : SpaceTime => X (μ⁻¹*w.1,w.2)) = fun w => X (w.1/μ,w.2) :=
    funext fun w => by rw [div_eq_inv_mul]
  rwa [clock,same] at result

end ChaplyginBlowup.Acoustic
