import ChaplyginBlowup.OrderedWordClmProduct
import ChaplyginBlowup.DerivativeWeightProduct
import ChaplyginBlowup.TransverseMeasuredLeibniz

/-! The ordered-array product estimate in the two physical label norms.
All derivatives of the force are kept in their original measured space. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.DerivativeWeight

variable {D E F ι V : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace V]

set_option maxHeartbeats 10500000 in
theorem memLp_and_lpNorm_smul_orderedWordJet_clm_apply_le_weight
    {ν : Measure V} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {O : Set D} (hO : IsOpen O) (label : V → D) (hLabel : ∀ z, label z ∈ O)
    (d : ι → D) (A : D → E →L[ℝ] F) (u : D → E) (q : ℝ)
    (hA : ContDiffOn ℝ ∞ A O) (hu : ContDiffOn ℝ ∞ u O)
    {a C H R S : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hH : 0 ≤ H) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hA₀ : ∀ z, ‖A (label z)‖ ≤ C)
    (hAJet : ∀ j > 0, ∀ z, ‖orderedWordJet d A (label z) j‖ ≤ C*weight j a R) :
    let U (j : ℕ) (z : V) := q • orderedWordJet d u (label z) j
    let F (j : ℕ) (z : V) := q • orderedWordJet d (fun y => A y (u y)) (label z) j
    (∀ j, MemLp (U j) p ν ∧ lpNorm (U j) p ν ≤ H*weight j a S) →
    ∀ m, AEStronglyMeasurable (F m) ν →
      MemLp (F m) p ν ∧ lpNorm (F m) p ν ≤ 3*C*H*weight m a (max R S) := by
  intro U F hU m hF
  let b (j : ℕ) := C*weight j a R
  let G : V → ℝ := C • (fun z => ‖U m z‖)
  have hb (j : ℕ) : 0 ≤ b j := by dsimp only [b,weight]; positivity
  have hG : MemLp G p ν := (hU m).1.norm.const_smul C
  have hD : ∀ z, ‖‖F m z‖‖ ≤ ‖G z‖ + ∑ j ∈ range m,
      ((m.choose (j+1):ℝ)*b (j+1))*‖U (m-(j+1)) z‖ := by
    intro z
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hGz : ‖G z‖ = C*‖U m z‖ := by
      change ‖C*‖U m z‖‖ = _
      exact Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))
    rw [hGz]
    refine (norm_smul_orderedWordJet_clm_apply_le hO (hLabel z) d A u hA hu q m).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_right (hA₀ z) (norm_nonneg _)) ?_
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hAJet _ (Nat.succ_pos j) z) (Nat.cast_nonneg _)) (norm_nonneg _)
  obtain ⟨hMem,hBound⟩ := Ray.memLp_and_lpNorm_le_of_orderedLeibniz hp m (fun z => ‖F m z‖) G U b
    hF.norm hG (fun j _ => (hU j).1) hb hD
  refine ⟨(memLp_norm_iff hF).mp hMem,?_⟩
  rw [lpNorm_norm hF] at hBound
  have hGNorm : lpNorm G p ν = C*lpNorm (U m) p ν := by
    rw [show G = C • (fun z => ‖U m z‖) by rfl,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hC,
      lpNorm_norm (hU m).1.aestronglyMeasurable]
  rw [hGNorm] at hBound
  let term (j : ℕ) := (m.choose j:ℝ)*b j*(H*weight (m-j) a S)
  have hTerms : lpNorm (F m) p ν ≤ ∑ j ∈ range (m+1), term j := by
    rw [sum_range_succ']
    have hZero : term 0 = C*(H*weight m a S) := by simp [term,b,weight]
    rw [hZero,add_comm]
    refine hBound.trans (add_le_add (mul_le_mul_of_nonneg_left (hU m).2 hC) ?_)
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (hU _).2 (mul_nonneg (Nat.cast_nonneg _) (hb _))
  let W := C*H*weight m a (max R S)
  have hW : 0 ≤ W := by dsimp only [W,weight]; positivity
  refine hTerms.trans ?_
  calc
    _ ≤ ∑ j ∈ range (m+1), W*((m.choose j:ℝ)⁻¹) := by
      apply sum_le_sum
      intro j hj
      have hjm := Nat.lt_succ_iff.mp (mem_range.mp hj)
      calc
        term j = (C*H)*((m.choose j:ℝ)*weight j a R*weight (m-j) a S) := by
          dsimp only [term,b]; ring
        _ ≤ (C*H)*(((m.choose j:ℝ)⁻¹)*weight m a (max R S)) := mul_le_mul_of_nonneg_left
          (choose_mul_weights_le hjm ha hR hS (le_max_left _ _) (le_max_right _ _)) (mul_nonneg hC hH)
        _ = _ := by dsimp only [W]; ring
    _ = W*(∑ j ∈ range (m+1), (m.choose j:ℝ)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ W*3 := mul_le_mul_of_nonneg_left (sum_inv_choose_le_three m) hW
    _ = _ := by dsimp only [W]; ring

end ChaplyginBlowup.DerivativeWeight
