import ChaplyginBlowup.NewtonCarlemanControl

/-! The Carleman gauge on the complete base space reads higher norms
through actual order restrictions. A finite gauge supplies every lift. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℝ (H m)]

/-- Read the norm of a higher-order representative through its restriction. -/
def orderReadoutNorm (restrict : ∀ m, H m →L[ℝ] E) (x : E) (m : ℕ) : ℝ≥0∞ :=
  ⨅ y : {y : H m // restrict m y = x}, ENNReal.ofReal ‖y.val‖

def carlemanOrderNorm (A freq : ℝ) (restrict : ∀ m, H m →L[ℝ] E) (x : E) : ℝ≥0∞ :=
  carlemanNorm A freq (orderReadoutNorm restrict x)

theorem orderReadoutNorm_eq_of_restrict (restrict : ∀ m, H m →L[ℝ] E)
    (hinj : ∀ m, Function.Injective (restrict m))
    (x : E) (m : ℕ) (y : H m) (hy : restrict m y = x) :
    orderReadoutNorm restrict x m = ENNReal.ofReal ‖y‖ := by
  unfold orderReadoutNorm
  apply le_antisymm
  · exact iInf_le (fun z : {z : H m // restrict m z = x} => ENNReal.ofReal ‖z.val‖) ⟨y,hy⟩
  · apply le_iInf
    intro z
    have hz : z.val = y := hinj m (z.property.trans hy.symm)
    rw [hz]

theorem exists_orderReadouts_of_carlemanOrderNorm_ne_top
    {A freq : ℝ} (hf : 0 < freq) (restrict : ∀ m, H m →L[ℝ] E) (x : E)
    (h : carlemanOrderNorm A freq restrict x ≠ ⊤) :
    ∃ U : ∀ m, H m, ∀ m, restrict m (U m) = x := by
  classical
  have hExists (m : ℕ) : ∃ y : H m, restrict m y = x := by
    by_contra he
    have hTop : orderReadoutNorm restrict x m = ⊤ := by
      apply top_unique
      unfold orderReadoutNorm
      apply le_iInf
      intro y
      exact False.elim (he ⟨y.val,y.property⟩)
    have hFin := le_carlemanNorm_mul_weight (A := A) hf (orderReadoutNorm restrict x) m
    change orderReadoutNorm restrict x m ≤
      carlemanOrderNorm A freq restrict x*ENNReal.ofReal (DerivativeWeight.weight m A freq) at hFin
    rw [hTop] at hFin
    exact (ENNReal.mul_ne_top h ENNReal.ofReal_ne_top) (top_unique hFin)
  choose U hU using hExists
  exact ⟨U,hU⟩

theorem carlemanOrderNorm_eq_of_readouts (A freq : ℝ) (restrict : ∀ m, H m →L[ℝ] E)
    (hinj : ∀ m, Function.Injective (restrict m)) (x : E)
    (U : ∀ m, H m) (hU : ∀ m, restrict m (U m) = x) :
    carlemanOrderNorm A freq restrict x = carlemanNorm A freq (fun m => ENNReal.ofReal ‖U m‖) :=
  congrArg (carlemanNorm A freq) (funext fun m => orderReadoutNorm_eq_of_restrict restrict hinj x m (U m) (hU m))

theorem ofReal_norm_le_carlemanOrderNorm (A freq : ℝ) (restrict : ∀ m, H m →L[ℝ] E)
    (h₀ : ∀ v, ‖restrict 0 v‖ ≤ ‖v‖) (x : E) :
    ENNReal.ofReal ‖x‖ ≤ carlemanOrderNorm A freq restrict x := by
  refine le_trans ?_ (le_carlemanNorm_order_zero A freq (orderReadoutNorm restrict x))
  unfold orderReadoutNorm
  apply le_iInf
  intro y
  have hx : ‖x‖ = ‖restrict 0 y.val‖ := congrArg norm y.property.symm
  exact ENNReal.ofReal_le_ofReal (hx.le.trans (h₀ y.val))

set_option maxHeartbeats 3200000 in
theorem carlemanOrderNorm_add_le {freq A : ℝ} (hf : 0 < freq)
    (restrict : ∀ m, H m →L[ℝ] E) (hinj : ∀ m, Function.Injective (restrict m)) (x y : E) :
    carlemanOrderNorm A freq restrict (x+y) ≤
      carlemanOrderNorm A freq restrict x+carlemanOrderNorm A freq restrict y := by
  by_cases hx : carlemanOrderNorm A freq restrict x = ⊤
  · simp [hx]
  by_cases hy : carlemanOrderNorm A freq restrict y = ⊤
  · simp [hy]
  obtain ⟨U,hU⟩ := exists_orderReadouts_of_carlemanOrderNorm_ne_top hf restrict x hx
  obtain ⟨V,hV⟩ := exists_orderReadouts_of_carlemanOrderNorm_ne_top hf restrict y hy
  have hUV (m : ℕ) : restrict m (U m+V m) = x+y := by rw [map_add,hU,hV]
  rw [carlemanOrderNorm_eq_of_readouts A freq restrict hinj _ _ hUV,
    carlemanOrderNorm_eq_of_readouts A freq restrict hinj x U hU,
    carlemanOrderNorm_eq_of_readouts A freq restrict hinj y V hV]
  apply carlemanNorm_add_le
  intro m
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)

end ChaplyginBlowup.Newton
