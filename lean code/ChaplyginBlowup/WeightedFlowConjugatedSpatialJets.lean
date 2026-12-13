import ChaplyginBlowup.ConjugatingOrderedWordL2
import ChaplyginBlowup.OrderedWordJetFDerivBound
import ChaplyginBlowup.ManuscriptFlowOrderEnvelope
import ChaplyginBlowup.DerivativeWeightOrderEnvelope

/-! Put the physical weight inside the spatial derivatives as in the
Sobolev norm of the complete-flow class. The weight is the same one
used for the weighted derivatives of the actual unweighted field. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

/-- Read the actual coordinate array of a spatial derivative in an arbitrary measure. -/
theorem lpNorm_orderedWordJet_le_frechet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Space → E} (hu : ContDiff ℝ ∞ u) (μ : Measure Space) (m : ℕ)
    (hL : MemLp (iteratedFDeriv ℝ m u) 2 μ) :
    MemLp (fun x => orderedWordJet axis u x m) 2 μ ∧
      lpNorm (fun x => orderedWordJet axis u x m) 2 μ ≤ (2:ℝ)^m*lpNorm (iteratedFDeriv ℝ m u) 2 μ := by
  let F := iteratedFDeriv ℝ m u
  let U (x : Space) := orderedWordJet axis u x m
  have hU : Continuous U := by simpa only [one_smul] using continuous_orderedWordJet_smul axis 1 hu m
  have hS : Real.sqrt (Fintype.card (Fin 3)) ≤ 2 := by
    rw [Fintype.card_fin]
    exact (Real.sqrt_le_sqrt (show (3:ℝ)≤4 by norm_num)).trans_eq (by norm_num)
  have hDom (x : Space) : ‖U x‖ ≤ (((2:ℝ)^m) • fun x => ‖F x‖) x := by
    have hAxes (i : Fin 3) : ‖axis i‖ ≤ 1 := by simp [axis,PiLp.norm_single]
    have h := norm_orderedWordJet_le_of_iteratedFDerivWithin isOpen_univ (mem_univ x) axis zero_le_one hAxes u hu.contDiffOn m
    rw [iteratedFDerivWithin_univ,mul_one] at h
    exact h.trans (by
      rw [Pi.smul_apply,smul_eq_mul,mul_comm ((2:ℝ)^m)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hS m) (norm_nonneg _))
  have hB : MemLp (((2:ℝ)^m) • fun x => ‖F x‖) 2 μ := hL.norm.const_smul ((2:ℝ)^m)
  refine ⟨hB.mono' hU.aestronglyMeasurable (Eventually.of_forall hDom),(lpNorm_mono_real hB hDom).trans_eq ?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m),lpNorm_norm hL.1]

set_option maxHeartbeats 10500000 in
theorem weightedFlow_conjugated_spatialJets_orderEnvelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Space → E} (hu : ContDiff ℝ ∞ u)
    {a R C G : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hC : 1 ≤ C) (hG : 1 ≤ G) :
    let χ := conjugatingWeight a R
    let μ := densityMeasure fun x => (χ x)^2
    (∀ m : ℕ, MemLp (iteratedFDeriv ℝ m u) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m u) 2 μ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    ∀ m : ℕ, let W (x : Space) := orderedWordJet axis (fun y => χ y • u y) x m
      MemLp W 2 volume ∧ lpNorm W 2 volume ≤ Real.exp (((2:ℝ)^16+6)*C*G*((m:ℝ)+1)^16) := by
  intro χ μ hL m W
  let g := C*G
  let H := Real.exp g
  let A := (2:ℝ)^16*g
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le hC hG
  have hA₃₃ : 33 ≤ A := by dsimp only [A]; norm_num; linarith only [hg]
  have hA : 0 ≤ A := (by norm_num : (0:ℝ)≤33).trans hA₃₃
  have hH : 1 ≤ H := Real.one_le_exp (zero_le_one.trans hg)
  have hJet (j : ℕ) (_ : j ≤ m) :
      MemLp (fun x => orderedWordJet axis u x j) 2 μ ∧
      lpNorm (fun x => orderedWordJet axis u x j) 2 μ ≤ H*weight (j+0+0) A 2 := by
    obtain ⟨hm,hn⟩ := lpNorm_orderedWordJet_le_frechet hu μ j (hL j).1
    have hj := (hL j).2.trans (manuscriptFlow_orderEnvelope_le_weight (zero_le_one.trans hC) hG j)
    refine ⟨hm,hn.trans ((mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq ?_)⟩
    simp only [Nat.add_zero,weight,one_pow,one_mul]
    ring
  obtain ⟨hMem,hNorm⟩ := memLp_and_lpNorm_conjugated_orderedWordJet_le_totalWeight ha hR hA
    (by norm_num : (1:ℝ)≤2) (zero_le_one.trans hH) hu m 0 0 hJet
  have hNorm' : lpNorm W 2 volume ≤ (3*H)*weight m A 2 := by
    simpa only [max_eq_left hA₃₃,Nat.add_zero] using hNorm
  have hCost : Real.log (3*H)+Real.log 2+A+2 ≤ ((2:ℝ)^16+6)*g := by
    have h₃ : Real.log 3 ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp only [H,A]
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
    norm_num
    linarith only [hg,h₂,h₃]
  have hH' : 1 ≤ 3*H := one_le_mul_of_one_le_of_one_le (by norm_num) hH
  refine ⟨hMem,hNorm'.trans ((scaledWeight_le_orderEnvelope hH' one_le_two hA m).trans (Real.exp_le_exp.mpr ?_))⟩
  exact (mul_le_mul_of_nonneg_right hCost (by positivity)).trans_eq (by dsimp only [g]; ring)

end ChaplyginBlowup.Acoustic
