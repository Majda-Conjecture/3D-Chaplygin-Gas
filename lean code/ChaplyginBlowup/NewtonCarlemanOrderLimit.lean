import ChaplyginBlowup.NewtonCarlemanLimit
import ChaplyginBlowup.NewtonCarlemanOrderNorm

/-! Take the Newton sum at every finite derivative order using the actual
lifts supplied by its finite Carleman gauges. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)]
    [∀ m, NormedSpace ℝ (H m)] [∀ m, CompleteSpace (H m)]

set_option maxHeartbeats 3000000 in
theorem carlemanOrderNorm_le_of_hasSum
    (restrict : ∀ m, H m →L[ℝ] E) (hinj : ∀ m, Function.Injective (restrict m))
    {A radius freq : ℝ} (hA : 0 ≤ A) (hSmall : Real.exp (-A) ≤ 1/2) (hf : 0 < freq)
    {h : ℕ → E} {limit : E} (hsum : HasSum h limit)
    (hB : ∀ n, carlemanOrderNorm radius freq restrict (h n) ≤
      ENNReal.ofReal (Real.exp (-((2:ℝ)^n*A)))) :
    ∃ W : ∀ m, H m, (∀ m, restrict m (W m) = limit) ∧
      carlemanOrderNorm radius freq restrict limit ≤ ENNReal.ofReal (2*Real.exp (-A)) := by
  have hFin (n : ℕ) : carlemanOrderNorm radius freq restrict (h n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB n)
  choose lift hLift using fun n => exists_orderReadouts_of_carlemanOrderNorm_ne_top hf restrict (h n) (hFin n)
  have hLiftNorm (n : ℕ) : carlemanNorm radius freq (fun m => ENNReal.ofReal ‖lift n m‖) ≤
      ENNReal.ofReal (Real.exp (-((2:ℝ)^n*A))) := by
    rw [← carlemanOrderNorm_eq_of_readouts radius freq restrict hinj (h n) (lift n) (hLift n)]
    exact hB n
  obtain ⟨W,hW,hNorm⟩ := carleman_bound_of_hasSum_of_lifts H restrict hA hSmall hf hsum lift hLift hLiftNorm
  exact ⟨W,hW,(carlemanOrderNorm_eq_of_readouts radius freq restrict hinj limit W hW).trans_le hNorm⟩

end ChaplyginBlowup.Newton
