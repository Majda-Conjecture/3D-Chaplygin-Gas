import ChaplyginBlowup.SpatialWeakPullback
import ChaplyginBlowup.SlabSpatialWeakDerivative
import ChaplyginBlowup.SlabJointCoefficientDifference
import ChaplyginBlowup.SlabVolumePullback
import ChaplyginBlowup.PhysicalMassProjection

/-! The weak derivative in the label coordinates belongs to the same
joint pulled-back field used for the time slices. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 12500000 in
theorem exists_slabTimeSlicePullback {T : ℝ}
    (X : ℝ → Space ≃ₜ Space)
    {O : Set SpaceTime} (hO : IsOpen O)
    (hX : ContDiffOn ℝ ∞ (fun z : SpaceTime => X z.1 z.2) O)
    (hXm : Measurable (fun z : SpaceTime => X z.1 z.2))
    (hS : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O)
    {m : ℝ} (hm : 0 < m)
    (hLow : ∀ t ∈ Ioo 0 T, ∀ x, m ≤ (Piola.jacobian (X t : Space → Space) x).det) :
    ∃ P : SlabEndomorphism T, ‖P‖ ≤ Real.sqrt (m⁻¹) ∧
      ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        P u t x = u t (X t x) := by
  have h := exists_slabVolumePullbackL2 (K := Space) hO hX hXm hS
    (fun t _ => (X t).bijective) hm (fun z hz => hLow z.1 hz.1 z.2)
  rw [slabVolume_eq_prod T] at h
  obtain ⟨P,hP,hRep⟩ := h
  let S := slabL2Slices T
  let A : SlabEndomorphism T := S.toLinearIsometry.toContinuousLinearMap.comp
    (P.comp S.symm.toLinearIsometry.toContinuousLinearMap)
  have hQ (t : ℝ) (ht : t ∈ Ioo 0 T) :
      Measure.QuasiMeasurePreserving (X t : Space → Space) volume volume := by
    let J (x : Space) := (fderiv ℝ (X t : Space → Space) x).det
    have hXt : ContDiff ℝ ∞ (X t : Space → Space) :=
      hX.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => hS ⟨ht,mem_univ x⟩)
    have hDet (x : Space) : 0 < J x := by
      have he : (Piola.jacobian (X t : Space → Space) x).det = J x := by
        rw [Piola.jacobian_eq_matrix ((hXt.differentiable (by simp)) x),LinearMap.det_toMatrix] <;> rfl
      rw [← he]
      exact hm.trans_le (hLow t ht x)
    have hJ : Continuous J :=
      ContinuousLinearMap.continuous_det.comp (hXt.continuous_fderiv (by simp))
    have hOne : massMeasure (fun _ : Space => (1:ℝ)) = (volume : Measure Space) := by
      change (volume : Measure Space).withDensity (fun _ => ENNReal.ofReal 1) = volume
      simp only [ENNReal.ofReal_one]
      exact withDensity_one (μ := (volume : Measure Space))
    have hPres : MeasurePreserving (X t : Space → Space) (massMeasure J) volume := by
      simpa only [one_mul,hOne,J] using measurePreserving_spatial_mass (X := X t) hXt
        (ρ := fun _ => (1:ℝ)) measurable_const (fun _ => zero_le_one) (fun x => (hDet x).le)
    have hAc : (volume : Measure Space) ≪ massMeasure J := withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp_aemeasurable hJ.aemeasurable)
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hDet x)).ne')
    refine ⟨hPres.measurable,Measure.AbsolutelyContinuous.mk ?_⟩
    intro s hs hn
    rw [Measure.map_apply hPres.measurable hs]
    apply hAc
    rw [← Measure.map_apply hPres.measurable hs,hPres.map_eq,hn]
  have hA : ‖A‖ ≤ Real.sqrt (m⁻¹) := by
    apply opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    change ‖S (P (S.symm u))‖ ≤ _
    rw [S.norm_map]
    simpa only [S.symm.norm_map] using P.le_of_opNorm_le hP (S.symm u)
  refine ⟨A,hA,?_⟩
  intro u
  let f := S.symm u
  let f' := P f
  have hU : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), u t x = f (t,x) := by
    have hs := slabL2Slices_ae f
    rw [show slabL2Slices T f = u from S.apply_symm_apply u] at hs
    exact hs
  have hF : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), f' (t,x) = f (t,X t x) :=
    Measure.ae_ae_of_ae_prod (hRep f)
  filter_upwards [ae_timeInterior T,slabL2Slices_ae f',hF,hU] with t ht hf hEq hUt
  have hC := (hQ t ht).ae hUt
  filter_upwards [hf,hEq,hC] with x hx hxf hxu
  change A u t x = f' (t,x) at hx
  change u t (X t x) = f (t,X t x) at hxu
  exact hx.trans (hxf.trans hxu.symm)

set_option maxHeartbeats 15900000 in
theorem exists_slabSpatialWeakDerivative_pullback {T : ℝ}
    (X : ℝ → Space ≃ₜ Space) (P : SlabEndomorphism T)
    (hP : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      P u t x = u t (X t x))
    (hX : ∀ᵐ t ∂timeMeasure T,
      ContDiff ℝ ∞ (X t : Space → Space) ∧ ContDiff ℝ ∞ ((X t).symm : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ ((X t).symm : Space → Space) x).det)
    (e : Space) (u : TimeL2 T SpatialL2) (d : Fin 3 → TimeL2 T SpatialL2)
    (hd : ∀ i, ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative (axis i) (u t) (d i t)) :
    let A (i : Fin 3) (z : SpaceTime) :=
      ((fderiv ℝ (X z.1 : Space → Space) z.2) e i) • ContinuousLinearMap.id ℝ Space
    ∀ (hA : ∀ i, MemLp (A i) ⊤ (labelSlabMeasure T)),
    ∀ {M : ℝ}, 0 ≤ M → (∀ i, ∀ᵐ z ∂labelSlabMeasure T, ‖A i z‖ ≤ M) →
    ∃ w : TimeL2 T SpatialL2,
      IsSpatialWeakDerivative e (slabSpatialSlices T (P u)) (slabSpatialSlices T w) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        w t x = ∑ i : Fin 3, ((fderiv ℝ (X t : Space → Space) x) e i) • d i t (X t x)) ∧
      slabSpatialSlices T w =
        ∑ i : Fin 3, spaceFirstSlabMultiplier (hA i) (slabSpatialSlices T (P (d i))) ∧
      ‖w‖ ≤ (M*‖P‖)*(∑ i : Fin 3, ‖d i‖) := by
  intro A hA M hM hBd
  let Q := slabL2Slices T
  let G (i : Fin 3) := Q.symm (P (d i))
  let V (i : Fin 3) := boundedL2Multiplier (hA i) (G i)
  let U (i : Fin 3) := Q (V i)
  have hU (i : Fin 3) : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      U i t x = ((fderiv ℝ (X t : Space → Space) x) e i) • d i t (X t x) := by
    have hG := slabL2Slices_ae (G i)
    have hG' : Q (G i) = P (d i) := Q.apply_symm_apply _
    rw [hG'] at hG
    filter_upwards [slabL2Slices_ae (V i),Measure.ae_ae_of_ae_prod (boundedL2Multiplier_ae (hA i) (G i)),
      hG,hP (d i)] with t ht hV hG hP'
    filter_upwards [ht,hV,hG,hP'] with x ht hV hG hPx
    change U i t x = _ at ht
    change V i (t,x) = A i (t,x) (G i (t,x)) at hV
    rw [ht,hV,← hG,hPx]
    simp only [A,smul_apply,id_apply]
  let w : TimeL2 T SpatialL2 := ∑ i, U i
  have hW : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      w t x = ∑ i : Fin 3, ((fderiv ℝ (X t : Space → Space) x) e i) • d i t (X t x) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ U,ae_all_iff.mpr hU] with t hsum hall
    have hsum' := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 => U i t)
    filter_upwards [hsum',ae_all_iff.mpr hall] with x hx he
    rw [show w t = ∑ i, U i t from hsum]
    change (∑ i, U i t) x = _
    rw [show (∑ i, U i t) x = ∑ i, U i t x from hx]
    exact Finset.sum_congr rfl fun i _ => he i
  have hWeak : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (P u t) (w t) := by
    filter_upwards [hX,ae_all_iff.mpr hd,hP u,hW] with t ht hg hPt hWt
    exact isSpatialWeakDerivative_pullback (X t) ht.1 ht.2.1 ht.2.2 e (u t) (fun i => d i t)
      hg (P u t) (w t) hPt hWt
  have hFirst (i : Fin 3) : spaceFirstSlabEquiv T (G i) = slabSpatialSlices T (P (d i)) :=
    congrArg (slabSpatialSlices T) (Q.apply_symm_apply _)
  have hS : slabSpatialSlices T w =
      ∑ i : Fin 3, spaceFirstSlabMultiplier (hA i) (slabSpatialSlices T (P (d i))) := by
    rw [show w = ∑ i, U i from rfl,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hFirst i,spaceFirstSlabMultiplier_apply] <;> rfl
  refine ⟨w,isSpatialWeakDerivative_slabSpatialSlices hWeak,hW,hS,?_⟩
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  change ‖Q (boundedL2Multiplier (hA i) (Q.symm (P (d i))))‖ ≤ _
  rw [Q.norm_map]
  calc
    _ ≤ M*‖Q.symm (P (d i))‖ :=
      (boundedL2Multiplier (hA i)).le_of_opNorm_le
        (boundedL2Multiplier_norm_le (hA i) hM (hBd i)) _
    _ ≤ M*(‖P‖*‖d i‖) := by
      rw [Q.symm.norm_map]
      exact mul_le_mul_of_nonneg_left (P.le_opNorm (d i)) hM
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
