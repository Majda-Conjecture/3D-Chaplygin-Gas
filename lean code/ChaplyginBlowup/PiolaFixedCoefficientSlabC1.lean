import ChaplyginBlowup.FinitePiolaCoefficientSpatialSlices
import ChaplyginBlowup.SpatialCoefficientSupBound

/-! A common fixed-order multiplier bound for the actual matrices on the
label and physical slabs. The far-field constant is kept in the value
coefficient, and only its perturbation enters the (L^2) hypotheses. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5500000 in
theorem exists_piolaFixedCoefficientSlab_of_spatialSlices :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} {b : ℕ}, 1 ≤ b →
    ∀ {F : SpaceTime → Space →L[ℝ] Space} (c : Space →L[ℝ] Space) {N : ℝ}, 0 ≤ N →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => F (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) F) (slabInterior T)) →
    (∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (fun x => spatialOperatorEntries (F (t,x)-c)) (b+2) N) →
    ∃ A : List Space → SpaceTime → Space →L[ℝ] Space,
      FinitePiolaSpatialCoefficients T (b+2) A ∧
      (∀ l, EqOn (A l) (orderedDerivative (spacetimeSpatialWord l) F) (slabInterior T)) ∧
      ∀ I : List (Fin 3), I.length ≤ b → ∀ᵐ z ∂labelSlabMeasure T,
        ‖A (I.map axis) z‖ ≤ ‖c‖+C*N := by
  obtain ⟨C,hC,hEstimate⟩ := exists_hilbertOperator_fixedDerivative_cap (EuclideanSpace.basisFun (Fin 3) ℝ)
  refine ⟨C,hC,?_⟩
  intro T b hb F c N hN hSmooth hWords hData
  obtain ⟨A,hEq,hA⟩ :=
    exists_finitePiolaSpatialCoefficients_of_spatialSlices (by omega : 3 ≤ b+2) hSmooth hWords c hN hData
  refine ⟨A,hA,hEq,?_⟩
  intro I hI
  have hMeasured : MeasurableSet {z | ‖A (I.map axis) z‖ ≤ ‖c‖+C*N} :=
    measurableSet_le (hA.measurable (I.map axis)).measurable.norm measurable_const
  exact (Measure.ae_prod_iff_ae_ae hMeasured).mpr (by
    filter_upwards [hData,ae_timeInterior T] with t hData ht
    apply Eventually.of_forall
    intro x
    have hConst (L : List (Fin 3)) (_ : L.length ≤ b) (x : Space) :
        ‖orderedDerivative (L.map axis) (fun _ : Space => c) x‖ ≤ ‖c‖ := by
      cases L with
      | nil => exact le_rfl
      | cons k L =>
        rw [orderedDerivative_const_nonempty _ _ (by simp)]
        simp
    have hBound := hEstimate hN (fun x => F (t,x)) (fun _ => c)
      (hSmooth t ht) contDiff_const hData hConst I hI x
    have hSlice := congrFun (orderedSpatialWord_slice_of_C1 isOpen_Ioo hWords (I.map axis) t ht) x
    change ‖A (I.map axis) (t,x)‖ ≤ _
    rw [hEq (I.map axis) ⟨ht,mem_univ x⟩,hSlice]
    exact hBound)

end ChaplyginBlowup.Acoustic
