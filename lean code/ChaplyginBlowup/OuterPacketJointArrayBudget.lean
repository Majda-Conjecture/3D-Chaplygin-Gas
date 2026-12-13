import ChaplyginBlowup.OuterStageBudgetFromFrozenScales

/-! The derivative schedule pays the joint packet cost from the parent and
label array budgets in the fixed Mach iteration. -/

noncomputable section

namespace ChaplyginBlowup.Seed

/-- Read the two inputs for the joint frequency threshold directly from the
scheduled order and the common normalized array bound. The constant is fixed
before the seed scale and the layer index. -/
theorem outer_packet_joint_budget_of_scheduled_order {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) {z : ℝ} (hz : 1 ≤ z) (n q : ℕ)
    {L Lpacket Lhist Ξ : ℝ} (hΞ : 0 ≤ Ξ)
    (hOrd : (q : ℝ) ≤ L) (hPacket : Lpacket/4 ≤ L) (hHist : Lhist ≤ L)
    (hSchedule : L ≤ Real.sqrt (Real.sqrt (outerFastScale z n))) :
    let y := (outerFastScale z n)^2
    Ξ ≤ M * (1+2*y^(7/16 : ℝ)+C*Real.log (z^4)+16*y^(1/2 : ℝ)) →
    (q : ℝ) ≤ y^(1/8 : ℝ) ∧
      max (Lpacket/4) Lhist * Ξ ≤ (M*(19+4*C))*y^(5/8 : ℝ) := by
  intro y hArray
  let u := outerFastScale z n
  have hScale (j : ℕ) : 1 ≤ outerFastScale z j := by
    induction j with
    | zero => exact hz
    | succ j ih => exact one_le_pow₀ ih
  have hu : 0 ≤ u := zero_le_one.trans (hScale n)
  have hOne : 1 ≤ y := one_le_pow₀ (hScale n)
  have hRoot : Real.sqrt (Real.sqrt u) = y^(1/8 : ℝ) := by
    change Real.sqrt (Real.sqrt u) = (u^2)^(1/8 : ℝ)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu,
      ← Real.rpow_mul hu]
    norm_num
  have hLimit : L ≤ y^(1/8 : ℝ) := hSchedule.trans_eq hRoot
  refine ⟨hOrd.trans hLimit, ?_⟩
  have hBase := outer_seed_and_parent_array_cost hz hC n
  have hBound : Ξ ≤ (M*(19+4*C))*y^(1/2 : ℝ) :=
    hArray.trans ((mul_le_mul_of_nonneg_left hBase hM).trans_eq (by ring))
  calc
    _ ≤ y^(1/8 : ℝ) * ((M*(19+4*C))*y^(1/2 : ℝ)) :=
      mul_le_mul ((max_le hPacket hHist).trans hLimit) hBound hΞ (Real.rpow_nonneg (zero_le_one.trans hOne) _)
    _ = (M*(19+4*C))*(y^(1/8 : ℝ)*y^(1/2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hOne)]; norm_num

end ChaplyginBlowup.Seed
