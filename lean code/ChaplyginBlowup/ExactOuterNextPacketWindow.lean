import ChaplyginBlowup.OuterExactLayerHistory

/-! A single exact layer determines the physical interval of the next
packet from its own frame. The dyadic width threshold works at every
index, before any later solution or frame has been constructed. -/

noncomputable section
namespace ChaplyginBlowup.Acoustic

/-- The next physical target from the measured frame of this layer. -/
def ExactOuterLayer.nextPacketTarget {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z n) : ℝ :=
  parent.target+(outerFrameScale z (n+1)/Real.sqrt (parent.tilt*parent.coupling*outerShearSize z n))/μ

/-- Physical right endpoint for the profile construction on this parent. -/
def ExactOuterLayer.nextPacketStop {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z n) : ℝ :=
  parent.nextPacketTarget+6*outerSlowWidth z (n+1)/μ

theorem exists_exact_outer_next_packet_window_threshold :
    ∃ Z : ℝ, 2 ≤ Z ∧ ∀ {μ z : ℝ}, 0 < μ → Z ≤ z → ∀ {n : ℕ} (parent : ExactOuterLayer μ z n),
      parent.target < parent.nextPacketTarget ∧
      outerSlowWidth z n/(2*μ) ≤ parent.nextPacketTarget-parent.target ∧
      parent.nextPacketTarget-parent.target ≤ 2*outerSlowWidth z n/μ ∧
      parent.nextPacketTarget < parent.nextPacketStop ∧
      parent.nextPacketStop < parent.target+6*outerSlowWidth z n/μ := by
  obtain ⟨Z,hZ,half⟩ := exists_outerSlowWidth_dyadic_threshold
  refine ⟨Z,hZ,?_⟩
  intro μ z hμ hz n parent
  have hz₁ : 1 ≤ z := one_le_two.trans (hZ.trans hz)
  have hz₀ : 0 < z := zero_lt_one.trans_le hz₁
  have fast (j : ℕ) : 0 < outerFastScale z j := by
    induction j with
    | zero => exact hz₀
    | succ j hj => exact pow_pos hj 2
  have frame (j : ℕ) : 0 < outerFrameScale z j := by
    cases j with
    | zero => exact pow_pos hz₀ 4
    | succ j => exact pow_pos (fast j) 4
  have shear : 0 < outerShearSize z n := by
    cases n with
    | zero => exact pow_pos (pow_pos hz₀ 4) 1000
    | succ j => exact Real.exp_pos _
  have bounds := outer_target_delay_bounds (frame n) (frame (n+1)) shear parent.couplingRange parent.tiltRange
  dsimp only at bounds
  rw [← outerSlowWidth_eq hz₁ n] at bounds
  let d := outerSlowWidth z n
  let δ := (outerFrameScale z (n+1)/Real.sqrt (parent.tilt*parent.coupling*outerShearSize z n))/μ
  have small : d/(2*μ) ≤ δ := (show d/(2*μ) = (d/2)/μ by ring).le.trans
    (div_le_div_of_nonneg_right bounds.1 hμ.le)
  have large : δ ≤ 2*d/μ := div_le_div_of_nonneg_right bounds.2 hμ.le
  have dPos : 0 < d/μ := div_pos (outerSlowWidth_pos hz₁ n) hμ
  have positive : 0 < δ := (div_pos (outerSlowWidth_pos hz₁ n) (mul_pos (by norm_num) hμ)).trans_le small
  have endPositive : 0 < 6*outerSlowWidth z (n+1)/μ :=
    div_pos (mul_pos (by norm_num) (outerSlowWidth_pos hz₁ (n+1))) hμ
  have nextWidth : 6*outerSlowWidth z (n+1)/μ ≤ 3*d/μ :=
    div_le_div_of_nonneg_right (by linarith only [show outerSlowWidth z (n+1) ≤ d/2 from half z hz n]) hμ.le
  change parent.target < parent.target+δ ∧ d/(2*μ) ≤ parent.target+δ-parent.target ∧
    parent.target+δ-parent.target ≤ 2*d/μ ∧ parent.target+δ < parent.target+δ+6*outerSlowWidth z (n+1)/μ ∧
    parent.target+δ+6*outerSlowWidth z (n+1)/μ < parent.target+6*d/μ
  refine ⟨lt_add_of_pos_right _ positive,by linarith only [small],by linarith only [large],
    lt_add_of_pos_right _ endPositive,?_⟩
  calc
    _ ≤ parent.target+2*d/μ+3*d/μ := add_le_add (add_le_add le_rfl large) nextWidth
    _ = parent.target+5*(d/μ) := by ring
    _ < parent.target+6*(d/μ) := by linarith only [dPos]
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
