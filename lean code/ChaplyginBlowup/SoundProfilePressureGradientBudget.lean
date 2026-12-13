import ChaplyginBlowup.SoundProfileSpatialGradientMixed

/-! The true pressure term of the transverse source is the spatial
gradient of the product with the old sound speed. The one extra spatial
order is paid before division by the amplitude at the slice time. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

theorem profile_spatialGradient_scaledMixedArray_le {T : ℝ} (hT : 0 < T)
    (u : ℝ × (Space × ℝ) → ℝ) (hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (k m : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) (ν : Measure (Space × ℝ)) (p : ℝ≥0∞) :
    let g (z : ℝ × (Space × ℝ)) := gradient (fun x => u (z.1,(x,z.2.2))) z.2.1
    let A := profileSlabTimeWordJet transverseLabelAngleAxis q g k t m
    let B := profileSlabTimeWordJet transverseLabelAngleAxis q u k t (m+1)
    MemLp B p ν → MemLp A p ν ∧ lpNorm A p ν ≤ lpNorm B p ν := by
  intro g A B hB
  by_cases hq : q = 0
  · have hA₀ : A = 0 := by funext x; simp [A,hq]
    rw [hA₀]
    exact ⟨MemLp.zero, by rw [lpNorm_zero]; exact lpNorm_nonneg⟩
  let A₀ (x : Space × ℝ) := orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T g k t) x m
  let B₀ (x : Space × ℝ) := orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T u k t) x (m+1)
  have hReadA : A = q • A₀ := rfl
  have hReadB : B = q • B₀ := rfl
  have hB₀ : MemLp B₀ p ν := by
    have h := hB.const_smul q⁻¹
    rw [hReadB,smul_smul,inv_mul_cancel₀ hq,one_smul] at h
    exact h
  have h₀ : MemLp A₀ p ν ∧ lpNorm A₀ p ν ≤ lpNorm B₀ p ν :=
    (profile_spatialGradient_mixedArray_bounds hT u hu k m t).2 ν p hB₀
  rw [hReadA,hReadB]
  refine ⟨h₀.1.const_smul q,?_⟩
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm]
  exact mul_le_mul_of_nonneg_left h₀.2 (norm_nonneg _)

set_option maxHeartbeats 6600000 in
theorem profile_pressureGradient_mixedWord_le_totalWeight {T : ℝ} (hT : 0 < T)
    {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : SpaceTime → ℝ) (σ : SpaceTime × ℝ → ℝ) (t : Icc (0:ℝ) T) (m k oc os : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let c' (z : ℝ × (Space × ℝ)) := c (z.1,z.2.1)
    let σ' (z : ℝ × (Space × ℝ)) := σ ((z.1,z.2.1),z.2.2)
    let u (z : ℝ × (Space × ℝ)) := c' z*σ' z
    let g (z : ℝ × (Space × ℝ)) := gradient (fun x => u (z.1,(x,z.2.2))) z.2.1
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ σ Ω →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ l ≤ m+1, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T c' j t) x l‖ ≤ C j*weight (l+j+oc) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q σ' j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H j*weight (l+j+os) a r) →
    let J := profileSlabTimeWordJet d q g k t m
    MemLp J p ν ∧ lpNorm J p ν ≤
      (∑ j ∈ range (k+1), 3*C j*H (k-j))*weight (m+1+k+oc+os) a r := by
  intro S Ω d c' σ' u g hc hσ hC hH hCjet hσjet J
  let S' := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
  let L (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  have hL : ContDiff ℝ ∞ L := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hc' : ContDiffOn ℝ ∞ c' S' := hc.comp hL.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hσ' : ContDiffOn ℝ ∞ σ' S' := hσ.comp (hL.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
    (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact (B x).opNorm_le_bound (norm_nonneg _) fun y => by
      change ‖x • y‖ ≤ ‖x‖*‖y‖
      rw [norm_smul]
  have hU := memLp_and_lpNorm_profileSlabTimeWordJet_bilinear_le_totalWeight hT hp d B c' σ'
    t (m+1) k oc os q ha hr C H hc' hσ' hC hH hCjet hσjet
  have hGrad := profile_spatialGradient_scaledMixedArray_le hT u (hc'.mul hσ') k m t q ν p hU.1
  refine ⟨hGrad.1,hGrad.2.trans (hU.2.trans ?_)⟩
  apply mul_le_mul_of_nonneg_right _ (by unfold weight; positivity)
  apply sum_le_sum
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (hC j hjk) hB) (by norm_num)) (hH _ (Nat.sub_le _ _))

end ChaplyginBlowup.Acoustic
