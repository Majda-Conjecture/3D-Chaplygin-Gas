import ChaplyginBlowup.FirstPacketScheduledChildDerivativeClass
import ChaplyginBlowup.SeedFlowClassRestrictTime
import ChaplyginBlowup.SeedFlowWeightedClassAtNewRadius

/-! The previous exact particle maps on the shorter packet interval, at
any new admissible radius. The logarithmic payment includes the radius
change for weighted spatial integrability and for pointwise bounds. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxHeartbeats 7000000 in
theorem FirstOuterScheduledPhysicalJets.flow_on_next_window
    {T U R Rold y : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (hT : 0 < T) (hTU : T ≤ U) (hR : 1 ≤ R) (hOld : 1 ≤ Rold) (hy : 0 ≤ y)
    (jets : FirstOuterScheduledPhysicalJets U Rold y f Φ) :
    let slab := Icc (0:ℝ) U ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let e := y^(7/8:ℝ)
    ClosedSlabFlowRegularity U X (Function.uncurry f.v) →
    ContDiffOn ℝ ∞ X slab → ContDiffOn ℝ ∞ Y slab →
    ∃ H : ℝ, 1 ≤ H ∧ Real.log H+2*e ≤ (13/2)*e ∧
      SeedFlowSpatialTimeJets T (5/4) R (2*e) 1 H Φ := by
  intro slab X Y e regular smoothX smoothY
  let A := 2*e
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (Real.rpow_nonneg hy _)
  let ν := densityMeasure fun x => conjugatingWeight (5/4) Rold x^2
  have asJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space → E}
      (levels : ∀ m : ℕ, let J := iteratedFDeriv ℝ m F
        let b := (m.factorial:ℝ)^2*Real.exp (A*(1+(m:ℝ)^16))
        MemLp J 2 ν ∧ lpNorm J 2 ν ≤ b ∧ ∀ x, conjugatingWeight (5/4) Rold x*‖J x‖ ≤ b) :
      WeightedSpatialJets (5/4) Rold A 1 (Real.exp A) F := by
    intro m
    have bound : (m.factorial:ℝ)^2*Real.exp (A*(1+(m:ℝ)^16)) = Real.exp A*weight m A 1 := by
      simp only [weight,one_pow,one_mul,mul_add,mul_one,Real.exp_add]
      ring
    simpa only [← bound] using levels m
  have long : SeedFlowSpatialTimeJets U (5/4) Rold A 1 (Real.exp A) Φ := by
    intro i t
    exact ⟨asJets (fun m => (jets.2 i t m).2.1),asJets (fun m => (jets.2 i t m).2.2.1),
      asJets (fun m => (jets.2 i t m).2.2.2.1),asJets (fun m => (jets.2 i t m).2.2.2.2)⟩
  have short := SeedFlowSpatialTimeJets.restrict_time hT hTU regular smoothX smoothY long
  let H := (max 1 (Rold/R))^(5/4:ℝ)*Real.exp A
  have hExp := Real.one_le_exp hA
  have hFactor : 1 ≤ (max 1 (Rold/R))^(5/4:ℝ) := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  refine ⟨H,one_le_mul_of_one_le_of_one_le hFactor hExp,?_,short.change_radius (by norm_num)
    (zero_lt_one.trans_le hR) (zero_lt_one.trans_le hOld)⟩
  have size : Real.log H ≤ (5/4)*Real.log Rold+A := by
    simpa only [H,Real.log_exp] using logarithmic_cost_of_new_radius (a := 5/4) (by norm_num) hR hOld hExp
  linarith only [size,show Real.log Rold ≤ 2*e from jets.1,show A = 2*e from rfl]

end ChaplyginBlowup.Seed
