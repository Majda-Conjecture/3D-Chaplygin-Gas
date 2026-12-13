import ChaplyginBlowup.ClosedPhaseCoefficientAgreement

/-! Closed agreement preserves the same mixed derivative arrays,
without increasing their grades, constants or spatial weights. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Ray

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem profileSlabTimeSlice_eq_of_closed_eqOn {T : ℝ} {u v : ℝ × D → E}
    (same : EqOn u v (Icc (0:ℝ) T ×ˢ (univ : Set D))) (k : ℕ) (t : Icc (0:ℝ) T) :
    profileSlabTimeSlice T u k t = profileSlabTimeSlice T v k t := by
  exact funext fun x => iteratedDerivWithin_congr
    (fun s hs => same (show (s,x) ∈ Icc (0:ℝ) T ×ˢ (univ : Set D) from ⟨hs,mem_univ _⟩)) t.property

end ChaplyginBlowup.Ray
