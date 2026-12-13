import ChaplyginBlowup.SlabSpatialWeakPullback
import ChaplyginBlowup.SlabVolumePullbackC1

/-! Preserve the actual spatial slices when pulling back a time L² field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 12500000 in
theorem exists_slabTimeSlicePullback_of_spatialSlices {T : ℝ}
    (X : ℝ → Space ≃ₜ Space)
    (hX : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), DifferentiableAt ℝ (fun z : SpaceTime => X z.1 z.2) z)
    (hXm : Measurable (fun z : SpaceTime => X z.1 z.2))
    (hXs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (X t : Space → Space))
    {m : ℝ} (hm : 0 < m)
    (hLow : ∀ t ∈ Ioo 0 T, ∀ x, m ≤ (Piola.jacobian (X t : Space → Space) x).det) :
    ∃ P : SlabEndomorphism T, ‖P‖ ≤ Real.sqrt (m⁻¹) ∧
      ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        P u t x = u t (X t x) := by
  have h := exists_slabVolumePullbackL2_of_differentiable (K := Space) hX hXm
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
      hXs t ht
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


end ChaplyginBlowup.Acoustic
