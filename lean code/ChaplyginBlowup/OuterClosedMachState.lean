import ChaplyginBlowup.Endpoint

/-! The quantitative state estimates pass to the unique continuous velocity
and density extensions of the same solution in the uniform C₀ norm. -/

noncomputable section
open Set
open scoped ZeroAtInfty
namespace ChaplyginBlowup.Acoustic

theorem exists_closed_mach_state {w : Flow} {T speed sound : ℝ}
    (hw : SolvesOn w T) (hEnd : EndpointState w T)
    (hLeft : ∀ t ∈ Ico 0 T, ∀ x, ‖w.v t x‖ ≤ speed ∧ ‖(w.ρ t x)⁻¹-1‖ ≤ sound) :
    ∃ (V : C(Icc (0:ℝ) T,C₀(Space,Space))) (R : C(Icc (0:ℝ) T,C₀(Space,ℝ))),
      (∀ t : Icc (0:ℝ) T, (t:ℝ) < T → ∀ x, V t x = w.v t x ∧ R t x = w.ρ t x-1) ∧
      ∀ t x, ‖V t x‖ ≤ speed ∧ ‖R t x‖ ≤ (3/2)*sound := by
  obtain ⟨V,R,hRep,hRange⟩ := hEnd
  refine ⟨V,R,hRep,?_⟩
  intro t x
  have hv := (EndpointState.continuous_evaluation x).comp V.continuous
  have hr := (EndpointState.continuous_evaluation x).comp R.continuous
  let bounds : Set (Icc (0:ℝ) T) := {s | ‖V s x‖ ≤ speed ∧ ‖R s x‖ ≤ (3/2)*sound}
  have hClosed : IsClosed bounds := (isClosed_le hv.norm continuous_const).inter
    (isClosed_le hr.norm continuous_const)
  apply closure_minimal (t := bounds) ?_ hClosed (EndpointState.dense_before_end hw.positiveTime t)
  intro s hs
  obtain ⟨hV,hR⟩ := hRep s hs x
  obtain ⟨hSpeed,hSound⟩ := hLeft s ⟨s.property.1,hs⟩ x
  have hρ := hw.positiveRho s ⟨s.property.1,hs⟩ x
  have hUp := (hRange s x).2.2
  rw [hR,sub_add_cancel] at hUp
  have hId : w.ρ s x-1 = -(w.ρ s x*((w.ρ s x)⁻¹-1)) := by
    rw [mul_sub,mul_inv_cancel₀ hρ.ne',mul_one]
    ring
  change ‖V s x‖ ≤ speed ∧ ‖R s x‖ ≤ (3/2)*sound
  rw [hV,hR,hId,norm_neg,norm_mul,Real.norm_of_nonneg hρ.le]
  exact ⟨hSpeed,mul_le_mul hUp hSound (norm_nonneg _) (by norm_num)⟩

end ChaplyginBlowup.Acoustic
