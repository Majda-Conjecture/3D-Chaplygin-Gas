import ChaplyginBlowup.OuterPhysicalFirstJetOfMixedProfile
import ChaplyginBlowup.SeedPhysicalProfileGrades

/-! Read the state and its genuine first derivative on the closed cylinder.
The scalar component has the sharper quadratic pointwise bound at both
time endpoints. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem CompletedProfileMixedGrades.closed_first_jet {T X μ : ℝ} {b q : ℕ} {U : SoundProfile}
    (grades : CompletedProfileMixedGrades T X μ b q U) (hT : 0 < T) (hx : 2 ≤ X)
    (hm : 0 ≤ μ) (hu : μ ≤ 1) (hb : 1 ≤ b) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ U Ω → ∀ e ∈ Ω,
      (‖U e‖ ≤ μ*X^(q*2+3) ∧ ‖fderivWithin ℝ U Ω e‖ ≤ μ*X^(q*2+3)) ∧
      (‖(U e).snd‖ ≤ μ^2*X^(q*2+3) ∧
        ‖fderivWithin ℝ (fun y => (U y).snd) Ω e‖ ≤ μ^2*X^(q*2+3)) := by
  intro Ω reg e he
  have x₁ := one_le_two.trans hx
  have x₀ := zero_le_one.trans x₁
  have weak : μ^2 ≤ μ := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hu hm
  have liftJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : SpaceTime × ℝ → E) {ε : ℝ} (ε₀ : 0 ≤ ε) (sm : ContDiffOn ℝ ∞ F Ω)
      (jets : ∀ (t : Icc (0:ℝ) T) (i j : ℕ) (l : List (Fin 3)), i+j+l.length ≤ 1 → ∀ y,
        ‖profileMixedJet T F t i j l y‖ ≤ ε*(X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)) :
      ‖F e‖ ≤ ε*X^(q*2+3) ∧ ‖fderivWithin ℝ F Ω e‖ ≤ ε*X^(q*2+3) := by
    obtain ⟨value,grad⟩ := physical_first_jet_of_mixed_profile x₁ ε₀ q (sm.differentiableOn (by simp)) jets e he
    have five := (by norm_num : (5:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
    refine ⟨value.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x₁ (by omega : q ≤ q*2+3)) ε₀),grad.trans ?_⟩
    calc
      _ ≤ X^3*(ε*X^(q*2)) := mul_le_mul_of_nonneg_right five (mul_nonneg ε₀ (pow_nonneg x₀ _))
      _ = _ := by rw [pow_add]; ring
  have v := liftJet (fun y => (U y).fst) hm reg.fst (by
    intro t i j l word y
    have bound := (grades t i (show i ≤ b by omega) j l).1.1 y
    apply bound.trans (mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg x₀ _) (sq_nonneg _)))
    by_cases zero : i=0 <;> simp [zero,weak])
  have c := liftJet (fun y => (U y).snd) (sq_nonneg μ) reg.snd (by
    intro t i j l word y
    exact (grades t i (by omega) j l).2.1 y)
  have up := mul_le_mul_of_nonneg_right weak (pow_nonneg x₀ (q*2+3))
  refine ⟨⟨max_le v.1 (c.1.trans up),?_⟩,c⟩
  have diff := reg.differentiableOn (by simp)
  have unique : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have eq := (((diff.fst e he).hasFDerivWithinAt).prodMk (diff.snd e he).hasFDerivWithinAt).fderivWithin (unique e he)
  change fderivWithin ℝ U Ω e = _ at eq
  rw [eq,ContinuousLinearMap.opNorm_prod]
  exact max_le v.2 (c.2.trans up)

end ChaplyginBlowup.Seed
