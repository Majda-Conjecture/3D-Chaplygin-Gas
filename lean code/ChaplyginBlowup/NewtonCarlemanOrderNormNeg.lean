import ChaplyginBlowup.NewtonCarlemanOrderNorm

/-! The sign of a residual does not affect its Carleman order norm. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℝ (H m)]

theorem carlemanOrderNorm_neg (radius freq : ℝ)
    (L : ∀ m, H m →L[ℝ] E) (x : E) :
    carlemanOrderNorm radius freq L (-x) = carlemanOrderNorm radius freq L x := by
  apply congrArg (carlemanNorm radius freq)
  funext m
  unfold orderReadoutNorm
  apply le_antisymm
  · refine le_iInf fun y => ?_
    have hy : L m (-y.val) = -x := ((L m).map_neg y.val).trans (congrArg Neg.neg y.property)
    simpa only [norm_neg] using
      (iInf_le (fun z : {z : H m // L m z = -x} => ENNReal.ofReal ‖z.val‖) ⟨-y.val,hy⟩)
  · refine le_iInf fun y => ?_
    have hy : L m (-y.val) = x :=
      ((L m).map_neg y.val).trans ((congrArg Neg.neg y.property).trans (neg_neg x))
    simpa only [norm_neg] using
      (iInf_le (fun z : {z : H m // L m z = x} => ENNReal.ofReal ‖z.val‖) ⟨-y.val,hy⟩)

end ChaplyginBlowup.Newton
