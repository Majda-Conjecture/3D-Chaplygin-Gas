import ChaplyginBlowup.ExactSoundPhysicalThirdTimeJets
import ChaplyginBlowup.SeedPhysicalStateDerivativeClass

/-! Read the third closed-time grade of the same exact parent, with its
fixed shift paid by the parent's logarithmic derivative budget. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 7500000 in
theorem WeightedSeedStateClass.exists_physical_time_jets_through_three :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a R B : ℝ} {f : Flow},
    0 ≤ a → 0 ≤ B → SolvesOn f T → WeightedSeedStateClass f T a R B →
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : Space × ℝ := (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹)
    ContDiffOn ℝ ∞ W S →
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ C*(1+B) ∧
      ∀ (t : I) j, j ≤ 3 → WeightedSpatialJets a R A r H
        (fun x => iteratedDerivWithin j (fun s => flowSoundField f (s,x)) I (t:ℝ)) := by
  obtain ⟨K,hK,step⟩ := exists_weighted_third_time_jets_of_exact_sound
  let D := K*(2:ℝ)^16
  let J := Real.log 72+Real.log (1+‖soundRest‖)
  let C := J+D+5
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hJ : 0 ≤ J := add_nonneg (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _)))
  have hC : 0 < C := by dsimp only [C]; linarith only [hD,hJ]
  refine ⟨C,hC,?_⟩
  intro T a R B f ha hB solution state I S W smooth
  obtain ⟨H,r,A,hH,hr,hA,budget,known⟩ := state.physical_state_time_jets solution.positiveTime smooth
  have sZ : ContDiffOn ℝ ∞ (flowSoundField f) S :=
    energyPairMap.contDiff.comp_contDiffOn ((smooth.snd.sub contDiffOn_const).prodMk smooth.fst)
  let M := 72*(H+‖soundRest‖)*(H*r*Real.exp (K*(1+A)*(2:ℝ)^16))
  let A' := A+(1+A)
  have hH₀ := zero_lt_one.trans_le hH
  have hr₀ := zero_lt_one.trans_le hr
  have hSum : 1 ≤ H+‖soundRest‖ := hH.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hSum₀ := zero_lt_one.trans_le hSum
  have he : 1 ≤ Real.exp (K*(1+A)*(2:ℝ)^16) := Real.one_le_exp (by positivity)
  have hHM : H ≤ M := by
    have p : 1 ≤ 72*(H+‖soundRest‖) :=
      one_le_mul_of_one_le_of_one_le (by norm_num) hSum
    have q : 1 ≤ r*Real.exp (K*(1+A)*(2:ℝ)^16) := one_le_mul_of_one_le_of_one_le hr he
    calc
      H ≤ (72*(H+‖soundRest‖)*(r*Real.exp (K*(1+A)*(2:ℝ)^16)))*H :=
        le_mul_of_one_le_left hH₀.le (one_le_mul_of_one_le_of_one_le p q)
      _ = M := by dsimp only [M]; ring
  have hAlift : A ≤ A' := le_add_of_nonneg_right (by positivity)
  have hA' : 0 ≤ A' := hA.trans hAlift
  have hSumUpper : H+‖soundRest‖ ≤ (1+‖soundRest‖)*H := by
    nlinarith only [mul_nonneg (norm_nonneg soundRest) (sub_nonneg.mpr hH)]
  have hLogSum : Real.log (H+‖soundRest‖) ≤ Real.log (1+‖soundRest‖)+Real.log H := by
    rw [← Real.log_mul (show 1+‖soundRest‖ ≠ 0 by positivity) hH₀.ne']
    exact Real.log_le_log hSum₀ hSumUpper
  have hLog : Real.log M ≤ J+2*Real.log H+Real.log r+D*(1+A) := by
    have d : (72:ℝ) ≠ 0 := by norm_num
    have e : Real.exp (K*(1+A)*(2:ℝ)^16) ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [M,J,D]
    rw [Real.log_mul (mul_ne_zero d hSum₀.ne') (mul_ne_zero (mul_ne_zero hH₀.ne' hr₀.ne') e),
      Real.log_mul d hSum₀.ne',Real.log_mul (mul_ne_zero hH₀.ne' hr₀.ne') e,
      Real.log_mul hH₀.ne' hr₀.ne',Real.log_exp]
    nlinarith only [hLogSum]
  have hAb : A ≤ B := by
    linarith only [budget, Real.log_nonneg hH, Real.log_nonneg hr]
  have hBudget : Real.log M+Real.log r+A' ≤ C*(1+B) := by
    dsimp only [C,A']
    nlinarith only [hLog,budget,mul_nonneg hD (sub_nonneg.mpr hAb),mul_nonneg hJ hB,hB]
  refine ⟨M,r,A',hH.trans hHM,hr,hA',hBudget,?_⟩
  intro t j hj
  rcases lt_or_eq_of_le hj with hj | rfl
  · exact (known ⟨j,hj⟩ t).mono hAlift hr₀.le le_rfl hH₀.le hHM
  · exact step ha hH hA hr solution sZ known t

end ChaplyginBlowup.Seed
