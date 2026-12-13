import ChaplyginBlowup.FlowPiolaPhysicalL2Geometry
import ChaplyginBlowup.FiniteCompleteFlowPhysicalComposition

/-! Qualitative bounded Jacobian words for the finite-order chain rule. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap Finset
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

theorem bounded_jacobian_slabWords_of_finite_flow_jets
    {T : ℝ} {O : Set SpaceTime} (hO : IsOpen O)
    {Y : SpaceTime → Space} (hY : ContDiffOn ℝ ∞ Y O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {n : ℕ} (hn : 1 ≤ n) {L : ℝ}
    (hJets : ∀ (t : Icc (0:ℝ) T) k, 1 ≤ k → k ≤ n → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y : Space => Y (t,y)) x‖ ≤ L^k) :
    BoundedOperatorSpatialWords (n-1) (Icc 0 T ×ˢ (univ : Set Space))
      (velocityJacobian Y) := by
  intro l hl
  refine ⟨L^(l.length+1)*(∏ i : Fin l.length, ‖l.get i‖),?_⟩
  rintro ⟨t,x⟩ hz
  let D (y : Space) := Y (t,y)
  have hPt (y : Space) : (t,y) ∈ O := hSlab ⟨hz.1,mem_univ y⟩
  have hD : ContDiff ℝ ∞ D :=
    contDiffOn_univ.mp (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => hPt y))
  have hF : ContDiff ℝ ∞ (fderiv ℝ D) := hD.fderiv_right (by simp)
  rw [orderedDerivative_eq_at_spatial_slice hO (velocityJacobian_contDiffOn hO hY) hPt]
  change ‖orderedDerivative l (fderiv ℝ D) x‖ ≤ _
  have heq := iteratedFDeriv_apply_directionWord l.length l.get hF x
  rw [List.ofFn_get] at heq
  rw [← heq]
  calc
    _ ≤ ‖iteratedFDeriv ℝ l.length (fderiv ℝ D) x‖*(∏ i : Fin l.length, ‖l.get i‖) :=
      (iteratedFDeriv ℝ l.length (fderiv ℝ D) x).le_opNorm l.get
    _ ≤ _ := by
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_right (hJets ⟨t,hz.1⟩ (l.length+1) (by omega) (by omega) x)
        (Finset.prod_nonneg (fun i _ => norm_nonneg (l.get i)))

set_option maxHeartbeats 900000 in
theorem exists_finite_coordinate_jacobian_slab_bounds {T : ℝ} {O : Set SpaceTime} (hO : IsOpen O)
    {Y : SpaceTime → Space} (hY : ContDiffOn ℝ ∞ Y O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {n : ℕ} (hWords : BoundedOperatorSpatialWords (n-1) (Icc 0 T ×ˢ (univ : Set Space)) (velocityJacobian Y)) :
    let A (e : Space) (i : Fin 3) (z : SpaceTime) :=
      ((velocityJacobian Y z) e i) • ContinuousLinearMap.id ℝ Space
    let D (e : Space) (i : Fin 3) (l : List Space) := orderedDerivative (spacetimeSpatialWord l) (A e i)
    (∀ e i (l : List Space), l.length ≤ n-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime), ‖D e i l z‖ ≤ M) ∧
      ∀ e i (l : List Space), l.length < n-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
        ‖(fderiv ℝ (D e i l) z).comp (inr ℝ ℝ Space)‖ ≤ M := by
  intro A D
  have hi : (slabInterior T : Set SpaceTime) ⊆ Icc 0 T ×ˢ (univ : Set Space) :=
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hJ := velocityJacobian_contDiffOn hO hY
  have bound (u : Space) (i : Fin 3) (l : List Space) (hl : l.length ≤ n-1) :
      ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime), ‖D u i l z‖ ≤ M := by
    let L : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) := ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space u)).smulRight
      (ContinuousLinearMap.id ℝ Space)
    obtain ⟨B,hB⟩ := hWords l hl
    refine ⟨⟨‖L‖*max B 0,mul_nonneg (norm_nonneg L) (le_max_right B 0)⟩,fun z hz => ?_⟩
    change ‖orderedDerivative (spacetimeSpatialWord l) (L ∘ velocityJacobian Y) z‖ ≤ _
    rw [orderedDerivative_map hO _ L hJ (hSlab (hi hz))]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hB z (hi hz)).trans (le_max_left _ _)) (norm_nonneg _))
  refine ⟨bound,?_⟩
  intro u i l hl
  choose M hM using fun k : Fin 3 => bound u i (axis k::l) (by simp only [List.length_cons]; omega)
  refine ⟨∑ k, M k,fun z hz => ?_⟩
  apply (opNorm_le_sum_axis _).trans
  rw [NNReal.coe_sum]
  apply Finset.sum_le_sum
  intro k _
  change ‖D u i (axis k::l) z‖ ≤ M k
  exact hM k z hz

end ChaplyginBlowup.Acoustic
