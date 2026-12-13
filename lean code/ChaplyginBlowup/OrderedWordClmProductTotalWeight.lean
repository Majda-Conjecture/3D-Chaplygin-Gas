import ChaplyginBlowup.OrderedWordClmProductWeight
import ChaplyginBlowup.DerivativeWeightMixedLeibniz

/-! A single time split of the actual product uses its spatial Leibniz
sum with the total time-space grade and prescribed derivative shifts. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.DerivativeWeight

variable {D E F ι X : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace X]

set_option maxHeartbeats 14500000 in
theorem memLp_and_lpNorm_orderedWordJet_clm_timeSplit_le_totalWeight
    {ν : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {O : Set D} (hO : IsOpen O) (label : X → D) (hLabel : ∀ x, label x ∈ O)
    (d : ι → D) (A : D → E →L[ℝ] F) (u : D → E) (q : ℝ)
    (hA : ContDiffOn ℝ ∞ A O) (hu : ContDiffOn ℝ ∞ u O)
    (m k j oA oU : ℕ) (hj : j ≤ k) {a r C H : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hA₀ : ∀ x, ‖A (label x)‖ ≤ C*weight (j+oA) a r)
    (hAJet : ∀ i > 0, i ≤ m → ∀ x, ‖orderedWordJet d A (label x) i‖ ≤ C*weight (i+j+oA) a r) :
    let U (i : ℕ) (x : X) := q • orderedWordJet d u (label x) i
    let F (x : X) := q • orderedWordJet d (fun y => A y (u y)) (label x) m
    (∀ i ≤ m, MemLp (U i) p ν ∧ lpNorm (U i) p ν ≤ H*weight (i+(k-j)+oU) a r) →
    AEStronglyMeasurable F ν →
    MemLp ((k.choose j:ℝ) • F) p ν ∧
      lpNorm ((k.choose j:ℝ) • F) p ν ≤ 3*C*H*weight (m+k+oA+oU) a r := by
  intro U F hU hF
  let b (i : ℕ) := C*weight (i+j+oA) a r
  let G : X → ℝ := b 0 • fun x => ‖U m x‖
  have hb (i : ℕ) : 0 ≤ b i := by dsimp only [b,weight]; positivity
  have hG : MemLp G p ν := (hU m le_rfl).1.norm.const_smul (b 0)
  have hPoint (x : X) : ‖‖F x‖‖ ≤ ‖G x‖+∑ i ∈ range m,
      ((m.choose (i+1):ℝ)*b (i+1))*‖U (m-(i+1)) x‖ := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hGx : ‖G x‖ = b 0*‖U m x‖ := Real.norm_of_nonneg (mul_nonneg (hb 0) (norm_nonneg _))
    rw [hGx]
    refine (norm_smul_orderedWordJet_clm_apply_le hO (hLabel x) d A u hA hu q m).trans ?_
    have hHead : ‖A (label x)‖ ≤ b 0 := by simpa only [b,zero_add] using hA₀ x
    refine add_le_add (mul_le_mul_of_nonneg_right hHead (norm_nonneg _)) ?_
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hAJet (i+1) (Nat.succ_pos i) (Nat.succ_le_of_lt (mem_range.mp hi)) x)
        (Nat.cast_nonneg _)) (norm_nonneg _)
  obtain ⟨hMem,hBound⟩ := Ray.memLp_and_lpNorm_le_of_orderedLeibniz hp m (fun x => ‖F x‖) G U b
    hF.norm hG (fun i hi => (hU i hi.le).1) hb hPoint
  have hMemF : MemLp F p ν := (memLp_norm_iff hF).mp hMem
  rw [lpNorm_norm hF] at hBound
  have hGNorm : lpNorm G p ν = b 0*lpNorm (U m) p ν := by
    rw [show G = b 0 • (fun x => ‖U m x‖) by rfl,lpNorm_const_smul,coe_nnnorm,
      Real.norm_of_nonneg (hb 0),lpNorm_norm (hU m le_rfl).1.aestronglyMeasurable]
  rw [hGNorm] at hBound
  let term (i : ℕ) := (m.choose i:ℝ)*b i*(H*weight (m-i+(k-j)+oU) a r)
  have hTerms : lpNorm F p ν ≤ ∑ i ∈ range (m+1), term i := by
    rw [sum_range_succ']
    have hZero : term 0 = b 0*(H*weight (m+(k-j)+oU) a r) := by simp [term]
    rw [hZero,add_comm]
    refine hBound.trans (add_le_add (mul_le_mul_of_nonneg_left (hU m le_rfl).2 (hb 0)) ?_)
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hU _ (Nat.sub_le _ _)).2
      (mul_nonneg (Nat.cast_nonneg _) (hb _))
  have hz : 0 ≤ (k.choose j:ℝ) := Nat.cast_nonneg _
  refine ⟨hMemF.const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hz]
  refine (mul_le_mul_of_nonneg_left hTerms hz).trans ?_
  have hFactor : (k.choose j:ℝ)*(∑ i ∈ range (m+1), term i) = C*H*
      (∑ i ∈ range (m+1), (k.choose j:ℝ)*(m.choose i:ℝ)*weight (i+j+oA) a r*
        weight (m-i+(k-j)+oU) a r) := by
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [term,b]
    ring
  rw [hFactor]
  exact (mul_le_mul_of_nonneg_left (sum_mixedLeibniz_split_weights_le ha hr m k j oA oU hj)
    (mul_nonneg hC hH)).trans_eq (by ring)

end ChaplyginBlowup.DerivativeWeight
