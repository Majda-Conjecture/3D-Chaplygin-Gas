import ChaplyginBlowup.FinitePiolaCoefficientSpatialSlices
import ChaplyginBlowup.SlabOrderedSpatialCoefficients
import ChaplyginBlowup.PiolaCoefficientPerturbationSpatialSlices
import ChaplyginBlowup.PiolaKineticTimeBounds
import ChaplyginBlowup.PiolaSourceCoefficientJets
import ChaplyginBlowup.PiolaSourceMatrixBounds
import ChaplyginBlowup.SpatialCoefficientSupBound

/-! Form the spatial multipliers of the fixed Jacobi sources from the
actual smooth coefficient and its perturbation from a constant. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 19000000 in
theorem exists_finite_piolaSourceSlabMultiplier_data_of_spatialSlices :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T N M₀ M₁ : ℝ} {b m : ℕ}, 4 ≤ b → b ≤ m → 0 ≤ N → 0 ≤ M₁ →
    let I := Icc (0:ℝ) T
    let S : Set SpaceTime := slabInterior T
    ∀ (F : SpaceTime → Space →L[ℝ] Space) (F₀ : Space →L[ℝ] Space),
    (∀ t : I, ContDiff ℝ ∞ (fun x => F (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) F) S) → ‖F₀‖ ≤ 1 →
    let q (t : ℝ) (x : Space) := spatialOperatorEntries (F (t,x)-F₀)
    (∀ t : I, CoordinateL2Bound (q t) (b+2) N) →
    (∀ t : I, CoordinateL2Bound (q t) b M₀) → (∀ t : I, CoordinateL2Bound (q t) m M₁) →
    ∃ (A A' : List Space → SpaceTime → Space →L[ℝ] Space)
      (hA : FinitePiolaSpatialCoefficients T m A)
      (hAb : ∀ l : List Space, l.length ≤ b → MemLp (A l) ∞ (labelSlabMeasure T)),
      EqOn (A []) F S ∧
      (∀ l : List (Fin 3), l.length ≤ b → ‖piolaSlabMultiplierTo b hAb (l.map axis)‖ ≤ 1+C*N) ∧
      ∀ᵐ t ∂timeMeasure T,
        let f (l : List Space) (x : Space) := spatialOperatorEntries (A' l (t,x))
        (∀ l ≠ [], ∀ x, A' l (t,x) = A l (t,x)) ∧
        (∀ l, ContDiff ℝ ∞ (f l)) ∧ (∀ l u x, fderiv ℝ (f l) x u = f (u::l) x) ∧
        (∀ l : List Space, l.length ≤ m → MemLp (f l) 2 (volume : Measure Space)) ∧
        (∀ l : List (Fin 3), l.length ≤ b → lpNorm (f (l.map axis)) 2 volume ≤ M₀) ∧
        ∀ l : List (Fin 3), l.length ≤ m → lpNorm (f (l.map axis)) 2 volume ≤ M₁ := by
  obtain ⟨C,hC,hSup⟩ := exists_hilbertOperator_fixedDerivative_cap (EuclideanSpace.basisFun (Fin 3) ℝ)
  refine ⟨C,hC,?_⟩
  intro T N M₀ M₁ b m hb hbm hN hM₁ I S F F₀ hSlices hF hF₀ q hLowSup hLow hHigh
  have hClosed : S ⊆ I ×ˢ (univ : Set Space) := fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hOpenSlab : IsOpen S := (slabInterior T).isOpen
  have hSlices' (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (fun x => F (t,x)) :=
    hSlices ⟨t,Ioo_subset_Icc_self ht⟩
  have hLowAE : ∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (q t) (b+2) N :=
    (ae_timeInterior T).mono fun t ht => hLowSup ⟨t,Ioo_subset_Icc_self ht⟩
  have hHighAE : ∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (q t) m M₁ :=
    (ae_timeInterior T).mono fun t ht => hHigh ⟨t,Ioo_subset_Icc_self ht⟩
  have witness := exists_finitePiolaSpatialCoefficients_of_spatialSlices
    (show 3 ≤ m by omega) hSlices' hF F₀ hM₁ hHighAE
  obtain ⟨A,hAform,hA⟩ := witness
  have hAb := boundedPiolaSpatialCoefficients_of_spatialSlices (show 1 ≤ b by omega)
    hSlices' hF F₀ hN hLowAE A hAform
  have hStatic (l : List (Fin 3)) (_ : l.length ≤ b) (x : Space) :
      ‖orderedDerivative (l.map axis) (fun _ : Space => F₀) x‖ ≤ 1 := by
    by_cases hl : l = []
    · simpa only [hl,List.map_nil,orderedDerivative] using hF₀
    · rw [orderedDerivative_const_nonempty F₀ (l.map axis) (fun h => hl (List.map_eq_nil_iff.mp h))]
      simp
  have hAE : ∀ᵐ z ∂labelSlabMeasure T, z ∈ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hOpenSlab.measurableSet).2
      ((ae_timeInterior T).mono fun t ht => Eventually.of_forall fun x => ⟨ht,mem_univ x⟩)
  have hCap (l : List (Fin 3)) (hl : l.length ≤ b) : ‖piolaSlabMultiplierTo b hAb (l.map axis)‖ ≤ 1+C*N := by
    have hlm : (l.map axis).length ≤ b := by simpa only [List.length_map] using hl
    have hB : 0 ≤ 1+C*N := add_nonneg zero_le_one (mul_nonneg hC.le hN)
    have hPoint : ∀ᵐ z ∂labelSlabMeasure T, ‖A (l.map axis) z‖ ≤ 1+C*N := by
      filter_upwards [hAE] with z hz
      let t : I := ⟨z.1,(hClosed hz).1⟩
      have hSmooth : ContDiff ℝ ∞ (fun x : Space => F (t,x)) := hSlices t
      have hSlice := congrFun (orderedSpatialWord_slice_of_C1 isOpen_Ioo hF (l.map axis) z.1 hz.1) z.2
      exact (congrArg norm ((hAform _ hz).trans hSlice)).le.trans
        (hSup hN (fun x => F (t,x)) (fun _ => F₀) hSmooth contDiff_const (hLowSup t) hStatic l hl z.2)
    rw [piolaSlabMultiplierTo,dif_pos hlm]
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro u
    obtain ⟨u,rfl⟩ := (spaceFirstSlabEquiv T).surjective u
    simp only [spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
    exact (boundedL2Multiplier (hAb _ hlm)).le_of_opNorm_le
      (boundedL2Multiplier_norm_le (hAb _ hlm) hB hPoint) u
  have hBudget : ∀ᵐ t ∂timeMeasure T,
      CoordinateL2Bound (q t) m M₁ ∧
      ∀ l : List (Fin 3), l.length ≤ b → lpNorm (orderedDerivative (l.map axis) (q t)) 2 volume ≤ M₀ := by
    filter_upwards [ae_timeInterior T] with t ht
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    exact ⟨hHigh s,fun l hl => (hLow s l hl).2⟩
  obtain ⟨A',hA'⟩ := exists_piolaCoefficientPerturbation_jets_of_spatialSlices F₀ hSlices' hF A hAform hBudget
  exact ⟨A,A',hA,hAb,hAform [],hCap,hA'⟩

end ChaplyginBlowup.Acoustic
