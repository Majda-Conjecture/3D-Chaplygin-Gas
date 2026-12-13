import ChaplyginBlowup.AcousticJacobiRegularTimeJets
import ChaplyginBlowup.AcousticVectorMaterialTest
import ChaplyginBlowup.SlabSpatialWeakDerivative

/-! The finite Sobolev family of the regular source belongs to the
original real mass-slab field used by the material decomposition. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 10000000 in
theorem exists_jacobiPhysicalValue_traceJets {T : ℝ} (hT : 0 < T) {ρ : SpaceTime → ℝ}
    (n : ℕ) (G : MassSlabL2 T ρ)
    (U : Fin 3 → List Space → Trace T ScalarL2)
    (hU : ∀ i t, HasSpatialWeakDerivativesTo n (fun l => U i l t))
    (h₀ : ∀ i, U i [] (leftEndpoint hT.le) = 0)
    (hRep : ∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (U i []) t x = G (t,x) i) :
    ∃ V : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      V [] (leftEndpoint hT.le) = 0 ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le (V []) t x = G (t,x) := by
  let W (i : Fin 3) (l : List Space) : Trace T SpatialL2 :=
    (spatialAxisInsert i).compLeftContinuous ℝ (Icc (0:ℝ) T) (U i l)
  let V (l : List Space) : Trace T SpatialL2 :=
    ⟨fun t => ∑ i,W i l t,continuous_finsetSum _ (fun i _ => (W i l).continuous)⟩
  have hW (i : Fin 3) (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo n (fun l => W i l t) :=
    fun l e hl => (hU i t l e hl).compLpL ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i))
  refine ⟨V,?_,?_,?_⟩
  · intro t l e hl φ
    change ⟪∑ i,W i (e::l) t,spatialTestL2 φ⟫ =
      -⟪∑ i,W i l t,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫
    rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hW i t l e hl φ
  · change (∑ i,spatialAxisInsert i (U i [] (leftEndpoint hT.le))) = 0
    simp only [h₀,map_zero,Finset.sum_const_zero]
  · filter_upwards [ae_all_iff.mpr hRep] with t ht
    let s := projIcc 0 T hT.le t
    have hWv (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space), W i [] s x = G (t,x) i • axis i := by
      filter_upwards [spatialAxisInsert_ae i (U i [] s),ht i] with x h₁ h₂
      change spatialAxisInsert i (U i [] s) x = _
      rw [h₁,show U i [] s x = G (t,x) i from h₂]
    change ∀ᵐ x ∂(volume : Measure Space), (∑ i,W i [] s) x = G (t,x)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => W i [] s),ae_all_iff.mpr hWv] with x hx hs
    rw [show (∑ i,W i [] s) x = ∑ i,W i [] s x from hx]
    simp only [hs]
    simpa only [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (G (t,x))

set_option maxHeartbeats 12000000 in
theorem exists_jacobiPhysicalSource_spatialJets {T C : ℝ} {ρ : SpaceTime → ℝ}
    (hC : 0 ≤ C) (hLower : slabVolume T ≤ ENNReal.ofReal C • slabMassMeasure T ρ)
    (n : ℕ) (G : MassSlabL2 T ρ)
    (Z : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2)
    (hZ : ∀ i, HasTimeL2SpatialWeakDerivativesTo n (Z i))
    (S : Fin 3 → SpaceTime → ℂ)
    (hS : ∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => S i (t,x)) =ᵐ[volume] Z i [] t)
    (hReal : ∀ i, ∀ᵐ z ∂slabVolume T, (S i z).re = G z i) :
    ∃ V : List Space → HilbertSpatialL2 (TimeL2 T Space),
      HasSpatialWeakDerivativesTo n V ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (slabSpatialSlices T).symm (V []) t x = G (t,x) := by
  let τ := timeMeasure T
  let μ := τ.prod (volume : Measure Space)
  have hμ : μ = slabVolume T := (slabVolume_eq_prod T).symm
  have hMeasure : μ ≤ ENNReal.ofReal C • slabMassMeasure T ρ := hμ.symm ▸ hLower
  obtain ⟨L,_,hL⟩ := exists_L2_measureComparison (E := Space) hC hMeasure
  let g := slabL2Slices T (L G)
  have hg : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), g t x = G (t,x) := by
    filter_upwards [slabL2Slices_ae (L G),Measure.ae_ae_of_ae_prod (hL G)] with t h₁ h₂
    exact Filter.EventuallyEq.trans h₁ h₂
  obtain ⟨W,hW,hWD⟩ := Sobolev.exists_realJacobiVector_timeJets n Z hZ
  have hRep (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (Z i [] t x).re = G (t,x) i := by
    have h₀ : ∀ᵐ z ∂μ, (S i z).re = G z i := hμ.symm ▸ hReal i
    filter_upwards [hS i,Measure.ae_ae_of_ae_prod h₀] with t hs h₀
    filter_upwards [hs,h₀] with x hs hx
    rw [← hs]
    exact hx
  have hSum : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), W [] t x = G (t,x) := by
    filter_upwards [hW,ae_all_iff.mpr hRep] with t hwt ht
    filter_upwards [hwt,ae_all_iff.mpr ht] with x hx hxi
    rw [hx]
    simp only [hxi]
    simpa only [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (G (t,x))
  have hBase : W [] = g := by
    apply Lp.ext
    filter_upwards [hSum,hg] with t h₁ h₂
    exact Lp.ext (Filter.EventuallyEq.trans h₁ (Filter.EventuallyEq.symm h₂))
  refine ⟨fun l => slabSpatialSlices T (W l),fun l e hl =>
    isSpatialWeakDerivative_slabSpatialSlices (hWD l e hl),?_⟩
  simpa only [LinearIsometryEquiv.symm_apply_apply,hBase] using hg

end ChaplyginBlowup.Acoustic
