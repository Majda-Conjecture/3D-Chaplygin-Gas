import ChaplyginBlowup.SecondPacketExactHessianIncrement
import ChaplyginBlowup.OuterCorrectedSlowVelocityGradient

/-! The positive pressure increment is read on the corrected physical solution.
The first two signed charges accumulate on the original seed clock. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Layer-independent prefactor after the initial parent. -/
def outerPositivePacketHessianCost : ℝ := outerPacketHessianCostForGradient outerPacketVelocityGradientCost

/-- The upper signed charge of the packet issued by the indicated parent. -/
def outerPositivePacketHessianCharge : ℝ → ℝ → ℕ → ℝ :=
  outerPacketSignedHessianCostForGradient outerPacketVelocityGradientCost

theorem outerPositivePacketHessianCharge_nonneg (μ z : ℝ) (n : ℕ) :
    0 ≤ outerPositivePacketHessianCharge μ z n :=
  outerPacketSignedHessianCostForGradient_nonneg outerPacketVelocityGradientCost_pos.le μ z n

/-- The actual enthalpy of the corrected child, compared with its physical parent
at every point of the same closed cylinder. -/
def PositivePacketHessianIncrement {μ z : ℝ} {j : ℕ} (parent : ExactOuterLayer μ z j) (child : Flow) : Prop :=
  PhysicalPacketHessianIncrement parent.nextPacketStop
    (μ^2*(outerPositivePacketHessianCost*outerShearSize z j*outerShearSize z (j+1)))
    (μ^2*outerPositivePacketHessianCharge μ z j) parent.flow child

/-- Preserve both actual increments and their sharp time cost before reusing the
unit upper bound needed to form the next ray. -/
structure ThirdPacketSeedClockCurvature {μ z : ℝ} (seedTime CH : ℝ)
    (second : ExactOuterLayer μ z 2) (third : Flow) : Prop where
  increment : PositivePacketHessianIncrement second third
  history_at_charge : SlowPacketHistoryCurvature μ (μ*second.nextPacketStop) seedTime
    ((CH+outerPacketHessianCost)*outerShearSize z 1*outerShearSize z 2+
      outerPositivePacketHessianCost*outerShearSize z 2*outerShearSize z 3)
    (1/2+seedTime^2*(outerPacketSignedHessianCost μ z 1+outerPositivePacketHessianCharge μ z 2)) third
  history : SlowPacketHistoryCurvature μ (μ*second.nextPacketStop) seedTime
    ((CH+outerPacketHessianCost)*outerShearSize z 1*outerShearSize z 2+
      outerPositivePacketHessianCost*outerShearSize z 2*outerShearSize z 3) 1 third

theorem SecondPacketSeedClockCurvature.on_successor
    {μ z seedTime CH : ℝ} {first : ExactOuterLayer μ z 1} {second : ExactOuterLayer μ z 2} {third : Flow}
    (old : SecondPacketSeedClockCurvature seedTime CH first second) (inc : PositivePacketHessianIncrement second third)
    (hμ : 0 < μ) (nested : second.nextPacketStop ≤ first.nextPacketStop) (time : seedTime ∈ Icc 0 1)
    (series : Summable (outerPositivePacketHessianCharge μ z))
    (small : (∑' j,outerPositivePacketHessianCharge μ z j) ≤ 1/2) :
    ThirdPacketSeedClockCurvature seedTime CH second third := by
  have bound : 64*Real.exp 6+3 ≤ outerPacketVelocityGradientCost := by
    unfold outerPacketVelocityGradientCost
    linarith only [Real.exp_pos 6]
  have oldLe : outerPacketSignedHessianCost μ z 1 ≤ outerPositivePacketHessianCharge μ z 1 := by
    unfold outerPacketSignedHessianCost outerPacketHessianCost outerPositivePacketHessianCharge
      outerPacketSignedHessianCostForGradient outerPacketHessianCostForGradient
    gcongr
  have pair := series.sum_le_tsum ({1,2} : Finset ℕ) (fun j _ => outerPositivePacketHessianCharge_nonneg μ z j)
  have terms : outerPositivePacketHessianCharge μ z 1+outerPositivePacketHessianCharge μ z 2 ≤ 1/2 := by
    simpa using pair.trans small
  have paid := (add_le_add oldLe (le_rfl : outerPositivePacketHessianCharge μ z 2 ≤ _)).trans terms
  have non := outerPositivePacketHessianCharge_nonneg μ z 2
  have htime : seedTime^2 ≤ 1 := (pow_le_pow_left₀ time.1 time.2 2).trans_eq (one_pow 2)
  have scaled := (mul_le_of_le_one_left (add_nonneg (outerPacketSignedHessianCost_nonneg μ z 1) non) htime).trans paid
  have joint := old.history_at_charge.add_physical_increment inc hμ (mul_le_mul_of_nonneg_left nested hμ.le) non
  have sharp := joint.mono_bounds le_rfl
    (show 1/2+seedTime^2*outerPacketSignedHessianCost μ z 1+seedTime^2*outerPositivePacketHessianCharge μ z 2 ≤
        1/2+seedTime^2*(outerPacketSignedHessianCost μ z 1+outerPositivePacketHessianCharge μ z 2) by rw [mul_add,add_assoc])
  exact ⟨inc,sharp,sharp.mono_bounds le_rfl (by linarith only [scaled])⟩

end ChaplyginBlowup.Seed
