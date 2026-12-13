import ChaplyginBlowup.AcousticJacobiPhysicalSourceRegularity
import ChaplyginBlowup.CoherentSpatialTraceJets

/-! The spatial jets of the original real Jacobi source are bounded by
the actual complex coordinate jets in the material decomposition. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12500000 in
theorem exists_originalJacobiSource_spatialJets_bound {T C : ℝ} {ρ : SpaceTime → ℝ}
    (hC : 0 ≤ C) (hLower : slabVolume T ≤ ENNReal.ofReal C • slabMassMeasure T ρ)
    (n : ℕ) (G : MassSlabL2 T ρ)
    (Z : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2)
    (hZ : ∀ i, HasTimeL2SpatialWeakDerivativesTo n (Z i))
    (S : Fin 3 → SpaceTime → ℂ)
    (hS : ∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => S i (t,x)) =ᵐ[volume] Z i [] t)
    (hReal : ∀ i, ∀ᵐ z ∂slabVolume T, (S i z).re = G z i) :
    let M (i : Fin 3) := (spatialAxisInsert i).comp (Complex.reCLM.compLpL 2 (volume : Measure Space))
    ∃ V : List Space → HilbertSpatialL2 (TimeL2 T Space),
      HasSpatialWeakDerivativesTo n V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (slabSpatialSlices T).symm (V []) t x = G (t,x)) ∧
      ∀ l : List Space, l.length ≤ n → ‖V l‖ ≤ ∑ i, ‖M i‖*‖Z i l‖ := by
  intro M
  obtain ⟨V,hV,hRep⟩ := exists_jacobiPhysicalSource_spatialJets hC hLower n G Z hZ S hS hReal
  let W (i : Fin 3) (l : List Space) := (M i).compLpL 2 (timeMeasure T) (Z i l)
  have hW (i : Fin 3) : HasTimeL2SpatialWeakDerivativesTo n (W i) := by
    apply (hZ i).map
    intro e u v h
    exact (h.compLpL Complex.reCLM).compLpL ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i))
  let U (l : List Space) := ∑ i,W i l
  let D (l : List Space) := slabSpatialSlices T (U l)
  have hU : HasTimeL2SpatialWeakDerivativesTo n U :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ W (fun i _ => hW i)
  have hD : HasSpatialWeakDerivativesTo n D :=
    fun l e hl => isSpatialWeakDerivative_slabSpatialSlices (hU l e hl)
  have hR (i : Fin 3) : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      W i [] t x = G (t,x) i • axis i := by
    have hReal' : ∀ᵐ z ∂((timeMeasure T).prod (volume : Measure Space)), (S i z).re = G z i :=
      slabVolume_eq_prod T ▸ hReal i
    filter_upwards [(M i).coeFn_compLpL (Z i []),hS i,Measure.ae_ae_of_ae_prod hReal']
      with t hM hs hreal
    change W i [] t = M i (Z i [] t) at hM
    rw [hM]
    let P := Complex.reCLM.compLpL 2 (volume : Measure Space)
    change ∀ᵐ x ∂(volume : Measure Space),
      spatialAxisInsert i (P (Z i [] t)) x = G (t,x) i • axis i
    filter_upwards [spatialAxisInsert_ae i (P (Z i [] t)),Complex.reCLM.coeFn_compLpL (Z i [] t),
      hs,hreal] with x h₁ h₂ h₃ h₄
    rw [h₁,show P (Z i [] t) x = (Z i [] t x).re from h₂,← h₃,h₄]
  have hBase : D [] = V [] := by
    apply (slabSpatialSlices T).symm.injective
    rw [show (slabSpatialSlices T).symm (D []) = U [] from (slabSpatialSlices T).symm_apply_apply _]
    apply Lp.ext
    filter_upwards [hRep,Lp.coeFn_fun_finsetSum Finset.univ (fun i => W i []),ae_all_iff.mpr hR]
      with t h₁ h₂ h₃
    change U [] t = ∑ i,W i [] t at h₂
    rw [h₂]
    apply Lp.ext
    filter_upwards [h₁,Lp.coeFn_fun_finsetSum Finset.univ (fun i => W i [] t),
      ae_all_iff.mpr h₃] with x hx he hi
    rw [show (∑ i,W i [] t) x = ∑ i,W i [] t x from he,hx]
    simp only [hi]
    simpa only [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (G (t,x))
  refine ⟨V,hV,hRep,?_⟩
  intro l hl
  rw [← hD.eq_of_base hV hBase l hl hl,show ‖D l‖ = ‖U l‖ from (slabSpatialSlices T).norm_map _]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((M i).compLpL 2 (timeMeasure T)).le_of_opNorm_le ((M i).norm_compLpL_le) _

end ChaplyginBlowup.Acoustic

