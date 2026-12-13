import ChaplyginBlowup.WeightedSpatialWordPointwise
import ChaplyginBlowup.OrderedWordJetFDerivBound
import ChaplyginBlowup.CoordinateJetNorm

/-! Put the same weighted flow derivatives in the coordinate form used
by the spatial Sobolev embedding, with its fixed two-order loss. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight Ray

set_option maxHeartbeats 9500000 in
theorem exists_weightedSpatialWord_pointwise_le_of_frechetL2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∃ Cemb : ℝ, 0 < Cemb ∧
    ∀ {a R A r C : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hA : 0 ≤ A)
      (hr : 1 ≤ r) (hC : 0 ≤ C) {u : Space → E} (hu : ContDiff ℝ ∞ u) (w : List (Fin 3)),
      let χ := conjugatingWeight a R
      let μ := densityMeasure (fun x : Space => (χ x)^2)
      (∀ j ≤ w.length+2, let U := iteratedFDeriv ℝ j u
        MemLp U 2 μ ∧ lpNorm U 2 μ ≤ C*weight j A r) →
      ∀ x, χ x*‖orderedDerivative (w.map axis) u x‖ ≤ Cemb*C*weight (w.length+2) (max A 33) (2*r) := by
  obtain ⟨B,hB,embed⟩ := exists_weightedSpatialWord_pointwise_le_of_orderedWordL2 (E := E)
  refine ⟨B,hB,?_⟩
  intro a R A r C ha hR hA hr hC u hu w χ μ hL2
  have hr₂ : 1 ≤ 2*r := by linarith only [hr]
  apply embed ha hR hA hr₂ hC hu w
  intro j hj
  let F := iteratedFDeriv ℝ j u
  let J (x : Space) := orderedWordJet axis u x j
  have hJ : Continuous J := by
    simpa only [one_smul] using continuous_orderedWordJet_smul axis 1 hu j
  have eSqrt : Real.sqrt (Fintype.card (Fin 3)) ≤ 2 := by
    rw [Fintype.card_fin]
    exact (Real.sqrt_le_sqrt (show (3:ℝ) ≤ 4 by norm_num)).trans_eq (by norm_num)
  have hPoint (x : Space) : ‖J x‖ ≤ (2:ℝ)^j • ‖F x‖ := by
    have hAxes (i : Fin 3) : ‖axis i‖ ≤ 1 := by simp [axis,PiLp.norm_single]
    have h := norm_orderedWordJet_le_of_iteratedFDerivWithin isOpen_univ (mem_univ x) axis zero_le_one hAxes u hu.contDiffOn j
    rw [iteratedFDerivWithin_univ,mul_one] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) eSqrt j) (norm_nonneg _)).trans_eq (by
      rw [smul_eq_mul,mul_comm]))
  obtain ⟨hMem,hNorm⟩ := hL2 j hj
  have hM : MemLp (fun x => (2:ℝ)^j • ‖F x‖) 2 μ := by
    change MemLp (((2:ℝ)^j) • fun x => ‖F x‖) 2 μ
    exact hMem.norm.const_smul ((2:ℝ)^j)
  refine ⟨hM.mono' hJ.aestronglyMeasurable (Eventually.of_forall hPoint),?_⟩
  have hSize := lpNorm_mono_real hM hPoint
  change lpNorm J 2 μ ≤ lpNorm (((2:ℝ)^j) • fun x => ‖F x‖) 2 μ at hSize
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j),
    lpNorm_norm hMem.aestronglyMeasurable] at hSize
  exact hSize.trans ((mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by unfold weight; rw [mul_pow]; ring))

set_option maxHeartbeats 8000000 in
theorem exists_weightedSpatialFDeriv_pointwise_le_of_frechetL2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∃ Cemb : ℝ, 0 < Cemb ∧
    ∀ {a R A r C : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hA : 0 ≤ A)
      (hr : 1 ≤ r) (hC : 0 ≤ C) {u : Space → E} (hu : ContDiff ℝ ∞ u) (m : ℕ),
      let χ := conjugatingWeight a R
      let μ := densityMeasure (fun x : Space => (χ x)^2)
      (∀ j ≤ m+2, let U := iteratedFDeriv ℝ j u
        MemLp U 2 μ ∧ lpNorm U 2 μ ≤ C*weight j A r) →
      ∀ x, χ x*‖iteratedFDeriv ℝ m u x‖ ≤ Cemb*C*weight (m+2) (max A 33) (6*r) := by
  obtain ⟨B,hB,embed⟩ := exists_weightedSpatialWord_pointwise_le_of_frechetL2 (E := E)
  refine ⟨B,hB,?_⟩
  intro a R A r C ha hR hA hr hC u hu m χ μ hL2 x
  let M := B*C*weight (m+2) (max A 33) (2*r)
  have hM : 0 ≤ M := by dsimp only [M]; unfold weight; positivity
  have hAxis (w : Fin m → Fin 3) : χ x*‖Sobolev.coordinateJet u (List.ofFn w) x‖ ≤ M := by
    have h := embed ha hR hA hr hC hu (List.ofFn w)
    simpa only [Sobolev.coordinateJet,List.length_ofFn,M] using h (by simpa only [List.length_ofFn] using hL2) x
  calc
    _ ≤ χ x*∑ w : Fin m → Fin 3, ‖Sobolev.coordinateJet u (List.ofFn w) x‖ :=
      mul_le_mul_of_nonneg_left (Sobolev.norm_iteratedFDeriv_le_sum_coordinateJets hu m x) (conjugatingWeight_pos a R x).le
    _ ≤ ∑ _w : Fin m → Fin 3, M := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ => hAxis w
    _ = (3:ℝ)^m*M := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ (3:ℝ)^(m+2)*M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) hM
    _ = _ := by
      dsimp only [M]
      unfold weight
      rw [show (6*r)^(m+2) = (3:ℝ)^(m+2)*(2*r)^(m+2) by rw [← mul_pow]; congr 1; ring]
      ring

end ChaplyginBlowup.Acoustic
