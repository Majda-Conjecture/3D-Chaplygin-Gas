import ChaplyginBlowup.WeakFlowCompositionFixedOrder
import ChaplyginBlowup.SlabFinitePullbackSpatialJetsC1
import ChaplyginBlowup.FiniteFlowJacobianSlabWordsC1
import ChaplyginBlowup.SpatialCoefficientSupBound
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.ClosedSpatialJetComposition
import ChaplyginBlowup.SpatialFlowMassProjection

/-! The fixed Sobolev estimate on either of the actual particle maps.
The coefficient estimates are the same for the forward and inverse
flow, with the Jacobian perturbation and measure bound of that map. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5000000 in
theorem exists_fixedFlow_spatial_derivativeCap (b a : ℕ) :
    ∃ e : ℕ, ∀ {P A : ℝ}, 2 ≤ P → 0 ≤ A → A ≤ P^a →
    ∀ (Y : Space → Space), ContDiff ℝ ∞ Y →
    CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ Y x-1)) (b+2) A →
    ∀ j, 1 ≤ j → j ≤ b+1 → ∀ x, ‖iteratedFDeriv ℝ j Y x‖ ≤ (P^e)^j := by
  obtain ⟨C,hC,hCap⟩ := exists_hilbertOperator_fixedDerivative_cap (EuclideanSpace.basisFun (Fin 3) ℝ)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (1+C) (by norm_num : (1:ℝ)<2)
  refine ⟨r+a+2*b,?_⟩
  intro P A hP hA hAP Y hY hCoord j hj hjb x
  have hStatic (I : List (Fin 3)) (_ : I.length ≤ b) (x : Space) :
      ‖orderedDerivative (I.map axis) (fun _ : Space => (1 : Space →L[ℝ] Space)) x‖ ≤ 1 := by
    cases I with
    | nil => simp [orderedDerivative]
    | cons k l =>
      rw [orderedDerivative_const_nonempty _ _ (by simp)]
      simp
  have hD := hCap (b := b) hA (fderiv ℝ Y) (fun _ => 1)
    (hY.fderiv_right (by simp)) contDiff_const hCoord hStatic
  have hLen : j-1 ≤ b := by omega
  have hSize : ‖iteratedFDeriv ℝ j Y x‖ ≤ (3:ℝ)^(j-1)*(1+C*A) := by
    have hJ : j-1+1 = j := Nat.sub_add_cancel hj
    rw [← hJ,← norm_iteratedFDeriv_fderiv]
    apply (norm_iteratedFDeriv_le_sum_coordinateWord (j-1) (hY.fderiv_right (by simp)) x).trans
    rw [hJ]
    calc
      _ ≤ ∑ _w : Fin (j-1) → Fin 3, (1+C*A) := by
        apply sum_le_sum
        intro w _
        exact hD (List.ofFn w) (by simpa only [List.length_ofFn] using hLen) x
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat]
  have hP₁ := one_le_two.trans hP
  have hCD : 1+C*A ≤ P^(r+a) := calc
    _ ≤ (1+C)*P^a := by
      rw [add_mul,one_mul]
      exact add_le_add (one_le_pow₀ hP₁) (mul_le_mul_of_nonneg_left hAP hC.le)
    _ ≤ P^r*P^a := mul_le_mul_of_nonneg_right
      (hr.le.trans (pow_le_pow_left₀ zero_le_two hP _)) (by positivity)
    _ = _ := (pow_add P r a).symm
  have h3 : (3:ℝ)^(j-1) ≤ P^(2*b) := calc
    _ ≤ (P^2)^(j-1) := pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP _)) _
    _ = P^(2*(j-1)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left _ hLen)
  calc
    _ ≤ (3:ℝ)^(j-1)*(1+C*A) := hSize
    _ ≤ P^(2*b)*P^(r+a) := mul_le_mul h3 hCD (by positivity) (by positivity)
    _ = P^(r+a+2*b) := by rw [← pow_add,add_comm (2*b)]
    _ ≤ _ := by
      simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ hP₁) hj

set_option maxHeartbeats 8500000 in
theorem exists_finite_slabPullback_fixedSobolev_of_C1 {T : ℝ} (m : ℕ) (hm : 1 ≤ m)
    (X : ℝ → Space ≃ₜ Space)
    (hXm : Measurable (fun z : SpaceTime => X z.1 z.2))
    (hX : ∀ k, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (X z.1 : Space → Space) z.2) (slabInterior T))
    {d J L : ℝ} (hd : 0 < d) (hJ : 0 ≤ J)
    (hGeom : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (X t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (X t : Space → Space) x).det) ∧
      (volume : Measure Space).map (X t) ≤ ENNReal.ofReal J • volume ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (X t : Space → Space) x‖ ≤ L^i)
    (hInv : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ ((X t).symm : Space → Space) ∧
      ∀ a, 0 < (fderiv ℝ ((X t).symm : Space → Space) a).det) :
    let C := ((m.factorial:ℝ)*(max 1 L)^m)*J^(1/2:ℝ)*((m+1:ℝ)*(3:ℝ)^m)
    ∀ (U : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m U →
    ∃ V : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂timeMeasure T, let S := slabSpatialSlices T
        (S.symm (V []) t : Space → Space) =ᵐ[volume] (S.symm (U []) t : Space → Space) ∘ X t) ∧
      labelTimeSobolevNorm V m ≤ (2:ℝ)^m*C*(3:ℝ)^(m+1)*labelTimeSobolevNorm U m := by
  intro C U hU
  let Y (z : SpaceTime) := X z.1 z.2
  have hS (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (X t : Space → Space) := (hGeom t ht).1
  have hC1 : ContDiffOn ℝ 1 Y (slabInterior T) :=
    contDiffOn_one_of_spatialJet_zero (f := Y) (S := slabInterior T) (hX 0)
  have hDiff (z : SpaceTime) (hz : z ∈ (slabInterior T : Set SpaceTime)) :
      DifferentiableAt ℝ Y z :=
    (hC1.contDiffAt ((slabInterior T).isOpen.mem_nhds hz)).differentiableAt one_ne_zero
  obtain ⟨hWords,hCap,hSlope⟩ := finite_coordinate_jacobian_slab_bounds_of_sliceJets (X := Y)
    hm hS hX (fun t ht => (hGeom t ht).2.2.2)
  obtain ⟨R,_,hR,hPull⟩ := exists_finite_slabPullback_spatialJets_of_C1 m X hDiff hXm hS hd
    (fun t ht x => ((hGeom t ht).2.1 x).trans_eq
      (spatial_fderiv_det_eq_piola ((hS t ht).differentiable (by simp) x))) hInv hWords hCap hSlope
  obtain ⟨V,hV₀,hV⟩ := hPull U hU
  have hRep : ∀ᵐ t ∂timeMeasure T, let S := slabSpatialSlices T
      (S.symm (V []) t : Space → Space) =ᵐ[volume] (S.symm (U []) t : Space → Space) ∘ X t := by
    dsimp only
    rw [hV₀,(slabSpatialSlices T).symm_apply_apply]
    exact hR _
  exact ⟨V,hV,hRep,
    fixedFlowComposition_labelTimeSobolevNorm m X hd hJ ((ae_timeInterior T).mono hGeom) U V hU hV hRep⟩

end ChaplyginBlowup.Acoustic
