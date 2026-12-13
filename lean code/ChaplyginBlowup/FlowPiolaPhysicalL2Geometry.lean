import ChaplyginBlowup.PiolaCoefficientPerturbationJets
import ChaplyginBlowup.NormalisedMaterialEquation
import ChaplyginBlowup.PiolaSpaceSliceDerivative
import ChaplyginBlowup.SpatialCoefficientSupBound
import ChaplyginBlowup.SpatialCoefficientTraceContinuity
import ChaplyginBlowup.PiolaLabelNormBounds

/-! Coefficients of the spatial change of variables on the original
time slab. All bounds refer to derivatives of the given flow. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational

set_option maxHeartbeats 8000000 in
theorem boundedFlowMultiplier_of_sliceSobolev {T : ℝ} (hT : 0 < T)
    {O : Set SpaceTime} (hO : IsOpen O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {M : SpaceTime → Space →L[ℝ] Space} (hM : ContDiffOn ℝ ∞ M O)
    (hAll : ∀ n : ℕ, ∃ A : ℝ, ∀ t : Icc (0:ℝ) T,
      CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) n A) :
    ∀ n, BoundedOperatorSpatialWords n (Icc 0 T ×ˢ (univ : Set Space)) M := by
  let I := Icc (0:ℝ) T
  let F (t : I) (x : Space) := M (t,x)
  choose A hA using hAll
  obtain ⟨C,_,hSup⟩ := exists_hilbertOperator_fixedDerivative_cap (EuclideanSpace.basisFun (Fin 3) ℝ)
  let _ : Nonempty I := ⟨leftEndpoint hT.le⟩
  have hF (t : I) : ContDiff ℝ ∞ (F t) :=
    contDiffOn_univ.mp (hM.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  have hA₀ (n : ℕ) : 0 ≤ A n := lpNorm_nonneg.trans ((hA n (leftEndpoint hT.le)) [] (by simp)).2
  have hId (l : List (Fin 3)) (x : Space) :
      ‖orderedDerivative (l.map axis) (fun _ : Space => (1 : Space →L[ℝ] Space)) x‖ ≤ 1 := by
    by_cases hl : l = []
    · subst l
      change ‖ContinuousLinearMap.id ℝ Space‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    · rw [orderedDerivative_const_nonempty (1 : Space →L[ℝ] Space) _ (fun h => hl (List.map_eq_nil_iff.mp h))]
      simp
  have hCap (l : List (Fin 3)) (t : I) (x : Space) :
      ‖orderedDerivative (l.map axis) (F t) x‖ ≤ 1+C*A (l.length+2) :=
    hSup (hA₀ (l.length+2)) (F t) (fun _ => 1) (hF t) contDiff_const (hA (l.length+2) t)
      (fun j _ => hId j) l le_rfl x
  obtain ⟨s,hs,_⟩ := exists_uniformSpatialDerivativeCaps_of_coordinateCap hF (fun n => 1+C*A (n+2)) hCap
  intro n l _
  refine ⟨s l,fun z hz => ?_⟩
  let t : I := ⟨z.1,hz.1⟩
  have hSlice := orderedDerivative_eq_at_spatial_slice hO hM
    (fun x => hSlab ⟨t.property,mem_univ x⟩) l z.2
  exact (congrArg norm hSlice).le.trans (hs t l z.2)

theorem slabMultiplier_memLp_of_boundedFlowWords {T : ℝ}
    {O : Set SpaceTime} (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {A : SpaceTime → Space →L[ℝ] Space} (hA : ContDiffOn ℝ ∞ A O)
    (hWords : BoundedOperatorSpatialWords 0 (Icc 0 T ×ˢ (univ : Set Space)) A) :
    MemLp A ⊤ (labelSlabMeasure T) := by
  let S := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hi : S ⊆ Icc 0 T ×ˢ (univ : Set Space) := fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  obtain ⟨B,hB⟩ := hWords [] (Nat.zero_le _)
  rw [show labelSlabMeasure T = slabVolume T from (slabVolume_eq_prod T).symm]
  apply memLp_top_of_bound ((hA.continuousOn.mono (hi.trans hSlab)).aemeasurable hSm).aestronglyMeasurable B
  exact (ae_restrict_mem hSm).mono fun z hz => hB z (hi hz)

set_option maxHeartbeats 900000 in
theorem exists_coordinate_jacobian_slab_bounds {T : ℝ} {O : Set SpaceTime} (hO : IsOpen O)
    {Y : SpaceTime → Space} (hY : ContDiffOn ℝ ∞ Y O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hWords : ∀ n, BoundedOperatorSpatialWords n (Icc 0 T ×ˢ (univ : Set Space)) (velocityJacobian Y)) :
    let A (e : Space) (i : Fin 3) (z : SpaceTime) :=
      ((velocityJacobian Y z) e i) • ContinuousLinearMap.id ℝ Space
    let D (e : Space) (i : Fin 3) (l : List Space) := orderedDerivative (spacetimeSpatialWord l) (A e i)
    (∀ e i l, ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime), ‖D e i l z‖ ≤ M) ∧
      ∀ e i l, ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
        ‖(fderiv ℝ (D e i l) z).comp (inr ℝ ℝ Space)‖ ≤ M := by
  intro A D
  have hi : (slabInterior T : Set SpaceTime) ⊆ Icc 0 T ×ˢ (univ : Set Space) :=
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hJ := velocityJacobian_contDiffOn hO hY
  have bound (u : Space) (i : Fin 3) (l : List Space) :
      ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime), ‖D u i l z‖ ≤ M := by
    let L : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) := ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space u)).smulRight
      (ContinuousLinearMap.id ℝ Space)
    obtain ⟨B,hB⟩ := hWords l.length l le_rfl
    refine ⟨⟨‖L‖*max B 0,mul_nonneg (norm_nonneg L) (le_max_right B 0)⟩,fun z hz => ?_⟩
    change ‖orderedDerivative (spacetimeSpatialWord l) (L ∘ velocityJacobian Y) z‖ ≤ _
    rw [orderedDerivative_map hO _ L hJ (hSlab (hi hz))]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hB z (hi hz)).trans (le_max_left _ _)) (norm_nonneg _))
  refine ⟨bound,?_⟩
  intro u i l
  choose M hM using fun k : Fin 3 => bound u i (axis k::l)
  refine ⟨∑ k, M k,fun z hz => ?_⟩
  apply (opNorm_le_sum_axis _).trans
  rw [NNReal.coe_sum]
  apply Finset.sum_le_sum
  intro k _
  change ‖D u i (axis k::l) z‖ ≤ M k
  exact hM k z hz

end ChaplyginBlowup.Acoustic
