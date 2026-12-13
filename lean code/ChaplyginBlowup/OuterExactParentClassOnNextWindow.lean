import ChaplyginBlowup.OuterScheduledFlowOnNextWindow
import ChaplyginBlowup.ExactSoundParentBudgetAtNewRadius

/-! Section 6.5 uses the previous exact parent at a shorter physical
time and at the radius of the next packet. Its equation supplies the
third state time grade. The same four flow fields use two time grades. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

/-- One set of spatial derivative constants for the physical state in the
next profile construction and for the four fields of its parent flow. -/
def NextPacketParentDerivativeClass (T R yNext C : ℝ) (f : Flow) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ C*yNext^(7/16:ℝ) ∧
    SeedFlowSpatialTimeJets T (5/4) R A r H Φ ∧
    ∀ (t : Icc (0:ℝ) T) j, j ≤ 3 → WeightedSpatialJets (5/4) R A r H
      (fun x => iteratedDerivWithin j (fun s => flowSoundField f (s,x)) (Icc 0 T) (t:ℝ))

set_option maxHeartbeats 9000000 in
theorem exists_exact_parent_class_on_next_packet_window :
    ∃ C : ℝ, 0 < C ∧ ∀ {U Rold y B : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space},
      1 ≤ y → 1 ≤ Rold → 0 ≤ B → SolvesOn f U →
      WeightedSeedStateClass f U (5/4) Rold (B*(1+y^(3/4:ℝ))) →
      let slab := Icc (0:ℝ) U ×ˢ (univ : Set Space)
      let W (z : SpaceTime) := (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹)
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      ContDiffOn ℝ ∞ W slab → ClosedSlabFlowRegularity U X (Function.uncurry f.v) →
      ContDiffOn ℝ ∞ X slab → ContDiffOn ℝ ∞ Y slab → FirstOuterScheduledPhysicalJets U Rold y f Φ →
      ∀ {T R : ℝ}, 0 < T → T ≤ U → 1 ≤ R →
        SolvesOn f T ∧ ContDiffOn ℝ ∞ W (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ∧
        NextPacketParentDerivativeClass T R (y^2) (C*(1+B)) f Φ := by
  obtain ⟨c,hc,stateBudget⟩ := exists_exact_parent_time_budget_on_packet
  refine ⟨2*c+9,by positivity,?_⟩
  intro U Rold y B f Φ hy hOld hB sol state slab W X Y smooth regular smoothX smoothY jets T R hT hTU hR
  let e := y^(7/8:ℝ)
  have he : 1 ≤ e := Real.one_le_rpow hy (by norm_num)
  have he₀ : 0 ≤ e := zero_le_one.trans he
  have hA : 0 ≤ 2*e := by positivity
  have small : y^(3/4:ℝ) ≤ e := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have hLow : 0 ≤ B*(1+y^(3/4:ℝ)) := mul_nonneg hB
    (add_nonneg zero_le_one (Real.rpow_nonneg (zero_le_one.trans hy) _))
  obtain ⟨shortSol,shortSmooth,Hs,rs,As,hHs,hrs,hAs,costS,stateJets⟩ :=
    stateBudget (f := f) hT hTU (by norm_num) hLow hR hOld sol state smooth
  obtain ⟨Hf,hHf,costF,flowJets⟩ := jets.flow_on_next_window hT hTU hR hOld (zero_le_one.trans hy)
    regular smoothX smoothY
  have nextScale : (y^2)^(7/16:ℝ) = e := by
    dsimp only [e]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hy)]
    norm_num
  have lowPay : c*(1+B*(1+y^(3/4:ℝ))) ≤ (2*c)*(1+B)*e := by
    have hScale : 1+y^(3/4:ℝ) ≤ 2*e := by linarith only [small,he]
    calc
      _ ≤ c*((1+B)*(2*e)) := mul_le_mul_of_nonneg_left (by
        linarith only [he,mul_le_mul_of_nonneg_left hScale hB]) hc.le
      _ = _ := by ring
  have cost : Real.log (Hs*Hf)+Real.log rs+(As+2*e) ≤ (2*c+9)*(1+B)*(y^2)^(7/16:ℝ) := by
    rw [Real.log_mul (zero_lt_one.trans_le hHs).ne' (zero_lt_one.trans_le hHf).ne',nextScale]
    linarith only [costS,show Real.log Hf+2*e ≤ (13/2)*e from costF,lowPay,
      show Real.log Rold ≤ 2*e from jets.1,mul_nonneg hB he₀]
  have flowUp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space → E}
      (data : WeightedSpatialJets (5/4) R (2*e) 1 Hf F) :
      WeightedSpatialJets (5/4) R (As+2*e) rs (Hs*Hf) F :=
    data.mono (le_add_of_nonneg_left hAs) zero_le_one hrs (zero_le_one.trans hHf)
      (le_mul_of_one_le_left (zero_le_one.trans hHf) hHs)
  refine ⟨shortSol,shortSmooth,Hs*Hf,rs,As+2*e,one_le_mul_of_one_le_of_one_le hHs hHf,hrs,
    add_nonneg hAs hA,cost,?_,?_⟩
  · intro i t
    obtain ⟨x,z,F,G⟩ := flowJets i t
    exact ⟨flowUp x,flowUp z,flowUp F,flowUp G⟩
  · intro t j hj
    exact (stateJets t j hj).mono (le_add_of_nonneg_right hA) (zero_le_one.trans hrs) le_rfl
      (zero_le_one.trans hHs) (le_mul_of_one_le_right (zero_le_one.trans hHs) hHf)

end ChaplyginBlowup.Seed
