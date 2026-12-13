import ChaplyginBlowup.WeakCanonicalPotential
import ChaplyginBlowup.AcousticWeakSpatialBalance
import ChaplyginBlowup.SpatialWeakCoordinateWords

/-! The spatial derivative of the actual homogeneous potential is the
canonical potential of the differentiated gradient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

open Acoustic TimeSobolev

set_option maxHeartbeats 9800000 in
theorem potentialOf_directionalGradient_eq {q : SpatialL2}
    (hq : q ∈ gradientSpace (volume : Measure Space)) {e : Space}
    {Q : Fin 3 → SpatialL2} {d : SpatialL2}
    (hQ : ∀ i, IsSpatialWeakDerivative (axis i) q (Q i))
    (hd : IsSpatialWeakDerivative e q d) :
    ∃ g : gradientSpace (volume : Measure Space), g.val = d ∧
      (potentialOf g : Space → ℝ) =ᵐ[volume] fun x => ⟪q x,e⟫ := by
  let μ := (volume : Measure Space)
  let M : Space →L[ℝ] ℝ := (innerSL ℝ (E := Space)).flip e
  let L := M.compLpL 2 μ
  have hd' : d = ∑ j : Fin 3, e j • Q j :=
    hd.unique (spatialWeakDerivative_of_axis_family Q hQ e)
  have hM : M = ∑ j : Fin 3, e j • (EuclideanSpace.proj j : Space →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro w
    change ⟪w,e⟫ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp [smul_eq_mul]
  have hComp (w : SpatialL2) : L w = ∑ j : Fin 3, e j • spatialComponent j w := by
    have h := congrArg (fun A : Space →L[ℝ] ℝ => A.compLpL 2 μ w) hM
    change L w = _ at h ⊢
    calc
      L w = (∑ j : Fin 3, e j • (EuclideanSpace.proj j : Space →L[ℝ] ℝ)).compLpL 2 μ w := h
      _ = _ := by
        apply Lp.ext
        filter_upwards [(∑ j : Fin 3, e j • (EuclideanSpace.proj j : Space →L[ℝ] ℝ)).coeFn_compLpL w,
          Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 => e j • spatialComponent j w),
          ae_all_iff.mpr (fun j : Fin 3 => Lp.coeFn_smul (e j) (spatialComponent j w)),
          ae_all_iff.mpr (fun j : Fin 3 => spatialComponent_ae j w)] with x h₁ h₂ h₃ h₄
        rw [h₁,show (∑ j : Fin 3, e j • spatialComponent j w) x = _ from h₂,sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [show (e j • spatialComponent j w) x = e j • spatialComponent j w x from h₃ j,h₄]
        rfl
  have hCross (i : Fin 3) : L (Q i) = spatialComponent i d := by
    rw [hComp,hd']
    change (∑ j : Fin 3, e j • spatialComponent j (Q i)) =
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).compLpL 2 μ) (∑ j : Fin 3, e j • Q j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    exact congrArg (fun z : HilbertSpatialL2 ℝ => e j • z)
      (gradientSpace_weakDerivative_coordinates_eq hq hQ j i)
  have hL (i : Fin 3) : IsSpatialWeakDerivative (axis i) (L q) (spatialComponent i d) := by
    rw [← hCross]
    exact (hQ i).compLpL M
  obtain ⟨g,hg,hΦ⟩ := canonicalPotential_of_spatialWeakDerivatives (L q) (fun i => spatialComponent i d) hL
  refine ⟨g,Lp.ext ?_,hΦ.trans (M.coeFn_compLpL q)⟩
  filter_upwards [hg,ae_all_iff.mpr (fun i : Fin 3 => spatialComponent_ae i d)] with x hx he
  apply PiLp.ext
  intro i
  rw [hx,PiLp.toLp_apply,he]

end ChaplyginBlowup.Helmholtz

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 10800000 in
theorem Variables.Sobolev.potential_derivative_of_gradient_slices {T : ℝ} {e : Space}
    {U V : Variables ℝ} (hU : U.Sobolev (timeMeasure T)) (hV : V.Sobolev (timeMeasure T))
    (hUq : MemLp U.q 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hVq : MemLp V.q 2 ((timeMeasure T).prod (volume : Measure Space)))
    (q d : ℝ → SpatialL2) (Q : ℝ → Fin 3 → SpatialL2)
    (hRep : ∀ᵐ t ∂timeMeasure T, (q t : Space → Space) =ᵐ[volume] fun x => U.q (t,x))
    (hRep' : ∀ᵐ t ∂timeMeasure T, (d t : Space → Space) =ᵐ[volume] fun x => V.q (t,x))
    (hDer : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (q t) (d t) ∧
      ∀ i, IsSpatialWeakDerivative (axis i) (q t) (Q t i)) :
    IsSlabWeakSpatialDerivative (Ioo 0 T) e U.potential V.potential := by
  let O : Set SpaceTime := Prod.fst ⁻¹' Ioo (0:ℝ) T
  let H (z : SpaceTime) := ⟪U.q z,e⟫
  have hH : AEStronglyMeasurable H ((timeMeasure T).prod (volume : Measure Space)) :=
    ((innerSL ℝ (E := Space)).flip e).continuous.comp_aestronglyMeasurable hU.q_meas
  have he : V.potential =ᵐ[(timeMeasure T).prod (volume : Measure Space)] H := by
    apply ae_eq_of_timeSlices hV.potential_meas hH
    filter_upwards [hU.slices,hV.slices,hRep,hRep',hDer] with t hu hv hq hd hD
    obtain ⟨g,hg,_⟩ := hu
    obtain ⟨r,hr,hΦ⟩ := hv
    have hQ₀ : q t = g.val := Lp.ext (hq.trans hg)
    have hD₀ : d t = r.val := Lp.ext (hd.trans hr)
    obtain ⟨k,hk,hP⟩ := potentialOf_directionalGradient_eq (hQ₀.symm ▸ g.property) hD.2 hD.1
    have hk' : k = r := Subtype.ext (hk.trans hD₀)
    rw [hk'] at hP
    filter_upwards [hΦ,hP,hq] with x hx he hqx
    rw [hx,he]
    exact congrArg (fun v : Space => ⟪v,e⟫) hqx
  have hμ : (volume : Measure SpaceTime).restrict O ≤
      (timeMeasure T).prod (volume : Measure Space) := by
    rw [timeSlab_prod_eq_restrict]
    exact Measure.restrict_mono (preimage_mono Ioo_subset_Ioc_self) le_rfl
  have hO : MeasurableSet O := measurable_fst measurableSet_Ioo
  have hEq : ∀ᵐ z ∂(volume : Measure SpaceTime), z ∈ O → V.potential z = H z :=
    (ae_restrict_iff' hO).mp (ae_mono hμ he)
  have h := hU.potential_isSlabWeakSpatialDerivative hUq e
  refine ⟨h.value_local,locallyIntegrableOn_of_locallyIntegrable_restrict
    ((hV.potential_locallyIntegrable hVq).mono_measure hμ),?_⟩
  intro φ hφ hK hSup
  rw [← h.test_eq φ hφ hK hSup]
  apply integral_congr_ae
  filter_upwards [hEq] with z hz
  by_cases hzO : z ∈ O
  · exact congrArg (· * φ z) (hz hzO)
  · have hz' : z ∉ tsupport φ := fun h => hzO (hSup h)
    rw [image_eq_zero_of_notMem_tsupport hz',mul_zero,mul_zero]

end ChaplyginBlowup.Acoustic
