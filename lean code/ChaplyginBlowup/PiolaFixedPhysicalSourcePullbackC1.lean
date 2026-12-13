import ChaplyginBlowup.FixedFlowSlabSobolevC1
import ChaplyginBlowup.PiolaFixedCoefficientSlabC1
import ChaplyginBlowup.PiolaFixedSlabProduct
import ChaplyginBlowup.ClosedPiolaSourceMatrixWords
import ChaplyginBlowup.PiolaSourceMatrixBounds
import ChaplyginBlowup.PiolaContinuousSourceTimeNorm
import ChaplyginBlowup.CorrectedMaterialSobolevSum

/-! Read the two physical sources in the fixed Piola equation at an order
at or below the fixed base. Only G₁ uses its continuous time trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 16000000 in
theorem exists_fixed_piolaSources_L2_of_C1 :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ {T : ℝ} (hT : 0 < T) {m b : ℕ}, 1 ≤ m → m ≤ b → 4 ≤ b →
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space),
    let X (z : SpaceTime) := Φ z.1 z.2
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let S := slabSpatialSlices T
    let J := velocityJacobian v ∘ flowLift X
    Measurable X →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (Φ z.1 : Space → Space) z.2)
      (slabInterior T)) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2)
      (slabInterior T)) →
    (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ {N d Jmap L : ℝ}, 0 < N → 0 < d → 0 ≤ Jmap →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian X (t,x)-1)) (b+2) N ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (J (t,x))) (b+2) N) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (Φ t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (Φ t : Space → Space) x).det) ∧
      (volume : Measure Space).map (Φ t) ≤ ENNReal.ofReal Jmap • volume ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (Φ t : Space → Space) x‖ ≤ L^i) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ ((Φ t).symm : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ ((Φ t).symm : Space → Space) x).det) →
    ∀ (G₀ G₁ : SpaceTime → Space) (U₀ : List Space → spaceFirstL2 T)
      (U₁ : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m U₀ → (∀ t, HasSpatialWeakDerivativesTo m (fun l => U₁ l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (U₀ []) t x = G₀ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (U₁ []) t x = G₁ (t,x)) →
    let F := K*(1+(2:ℝ)^(b+2)*N)*N
    let M := (2:ℝ)^m*(1+(2:ℝ)^m)*(1+C*F)
    let A := (2:ℝ)^m*(((m.factorial:ℝ)*(max 1 L)^m)*Jmap^(1/2:ℝ)*((m+1:ℝ)*(3:ℝ)^m))*(3:ℝ)^(m+1)
    ∃ f₁ f₀ : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m f₁ ∧ HasSpatialWeakDerivativesTo m f₀ ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (f₁ []) t x =
        (velocityJacobian X (t,x)).adjoint (G₁ (flowLift X (t,x)))) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (f₀ []) t x =
        (velocityJacobian X (t,x)).adjoint ((J (t,x)).adjoint (G₁ (flowLift X (t,x)))-G₀ (flowLift X (t,x)))) ∧
      labelTimeSobolevNorm f₁ m+labelTimeSobolevNorm f₀ m ≤
        (1+(2:ℝ)^m)*M*A*(labelTimeSobolevNorm U₀ m+(2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖)) := by
  obtain ⟨C,hC,hCoeff⟩ := exists_piolaFixedCoefficientSlab_of_spatialSlices
  obtain ⟨K,hK,hMatrix⟩ := exists_piolaSourceMatrix_coordinateL2_bounds
  refine ⟨C,K,hC,hK,?_⟩
  intro T hT m b hm hmb hb Φ v X I τ S J hXm hX hv hXs hvs N d Jmap L hN hd hJmap
    hRaw hGeom hInv G₀ G₁ U₀ U₁ hU₀ hU₁ hU₀rep hU₁rep F M A
  let C₀ (z : SpaceTime) := (velocityJacobian X z).adjoint
  let C₁ (z : SpaceTime) := (C₀ z).comp (J z).adjoint
  obtain ⟨hF,hJ,hC₀,hC₁⟩ := piolaSourceMatrices_spatialWords_of_actual_slices (X := X) (v := v)
    hXs hvs hX hv
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hC₀s (t : I) : ContDiff ℝ ∞ (fun x => C₀ (t,x)) :=
    adj.toContinuousLinearEquiv.contDiff.comp (hF t)
  have hC₁s (t : I) : ContDiff ℝ ∞ (fun x => C₁ (t,x)) :=
    (hC₀s t).clm_comp (adj.toContinuousLinearEquiv.contDiff.comp (hJ t))
  have hCoordinates (t : I) :
      CoordinateL2Bound (fun x => spatialOperatorEntries (C₀ (t,x)-1)) (b+2) F ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (C₁ (t,x))) (b+2) F :=
    hMatrix (fun x => velocityJacobian X (t,x)) (fun x => J (t,x)) (hF t) (hJ t) hb
      (by omega) hN hN.le
      (fun l hl => (hRaw t).1 l (by omega)) (fun l hl => (hRaw t).2 l (by omega))
      (hRaw t).1 (hRaw t).2
  have hF₀ : 0 ≤ F := by dsimp only [F]; positivity
  obtain ⟨D₀,hD₀,hD₀eq,hD₀cap⟩ := hCoeff (show 1 ≤ b by omega)
    (F := C₀) 1 hF₀ (fun t ht => hC₀s ⟨t,Ioo_subset_Icc_self ht⟩) hC₀
    ((ae_timeInterior T).mono fun t ht => (hCoordinates ⟨t,Ioo_subset_Icc_self ht⟩).1)
  obtain ⟨D₁,hD₁,hD₁eq,hD₁cap⟩ := hCoeff (show 1 ≤ b by omega)
    (F := C₁) 0 hF₀ (fun t ht => hC₁s ⟨t,Ioo_subset_Icc_self ht⟩) hC₁
    (by filter_upwards [ae_timeInterior T] with t ht
        simpa only [sub_zero] using (hCoordinates ⟨t,Ioo_subset_Icc_self ht⟩).2)
  have hB₀ : 0 ≤ 1+C*F := by positivity
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  have hCap₀ (l : List (Fin 3)) (hl : l.length ≤ m) :
      ∀ᵐ z ∂labelSlabMeasure T, ‖D₀ (l.map axis) z‖ ≤ 1+C*F := by
    simpa only [norm_one] using hD₀cap l (hl.trans hmb)
  have hCap₁ (l : List (Fin 3)) (hl : l.length ≤ m) :
      ∀ᵐ z ∂labelSlabMeasure T, ‖D₁ (l.map axis) z‖ ≤ 1+C*F :=
    (hD₁cap l (hl.trans hmb)).mono fun _ ht => ht.trans (by rw [norm_zero]; linarith)
  have hPull := exists_finite_slabPullback_fixedSobolev_of_C1 m hm Φ hXm hX hd hJmap hGeom hInv
  have hPullRead (G : SpaceTime → Space) (u : List Space → spaceFirstL2 T)
      (hu : HasSpatialWeakDerivativesTo m u) (h : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (u []) t x = G (t,x)) :
      ∃ w : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m w ∧
        (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (w []) t x = G (flowLift X (t,x))) ∧
        labelTimeSobolevNorm w m ≤ A*labelTimeSobolevNorm u m := by
    obtain ⟨w,hw,hwp,hwn⟩ := hPull u hu
    refine ⟨w,hw,?_,hwn⟩
    filter_upwards [hwp,h,ae_timeInterior T] with t hwp h ht
    have hQMP : Measure.QuasiMeasurePreserving (Φ t : Space → Space) volume volume :=
      ⟨(Φ t).continuous.measurable,Measure.absolutelyContinuous_of_le_smul (hGeom t ht).2.2.1⟩
    exact hwp.trans (hQMP.ae_eq_comp h)
  let U₁L (l : List Space) := S (traceToLp hT.le (U₁ l))
  obtain ⟨hU₁L,hU₁Lrep,hU₁Lbound⟩ := timeSobolev_bound_of_continuousPhysicalSource hT.le m U₁ hU₁
  have hU₁rep' : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (U₁L []) t x = G₁ (t,x) := by
    filter_upwards [hU₁Lrep,hU₁rep] with t ht hG
    rw [show S.symm (U₁L []) t = traceExtension hT.le (U₁ []) t from ht]
    exact hG
  obtain ⟨Z₀,hZ₀,hZ₀rep,hZ₀bound⟩ := hPullRead G₀ U₀ hU₀ hU₀rep
  obtain ⟨Z₁,hZ₁,hZ₁rep,hZ₁bound⟩ := hPullRead G₁ U₁L hU₁L hU₁rep'
  let H₀ := labelTimeSobolevNorm U₀ m
  let H₁ := (2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize U₁ m‖)
  have hH₀ : 0 ≤ H₀ := labelTimeSobolevNorm_nonneg _ _
  have hH₁ : 0 ≤ H₁ := by dsimp only [H₁]; positivity
  have hZ₁N : labelTimeSobolevNorm Z₁ m ≤ A*H₁ :=
    hZ₁bound.trans (mul_le_mul_of_nonneg_left hU₁Lbound hA₀)
  let V₀ := piolaOrderedProduct D₀ Z₀
  let V₁ := piolaOrderedProduct D₀ Z₁
  let W := piolaOrderedProduct D₁ Z₁
  obtain ⟨hV₀,hV₀rep,hV₀norm⟩ := hD₀.fixedSlabProduct (by omega) (by omega) hB₀ hCap₀ Z₀ hZ₀
  obtain ⟨hV₁,hV₁rep,hV₁norm⟩ := hD₀.fixedSlabProduct (by omega) (by omega) hB₀ hCap₀ Z₁ hZ₁
  obtain ⟨hW,hWrep,hWnorm⟩ := hD₁.fixedSlabProduct (by omega) (by omega) hB₀ hCap₁ Z₁ hZ₁
  let p := S.symm (W [])
  let q := S.symm (V₀ [])
  have hp : HasSlabSobolevBounds m m p (M*(A*H₁)) (M*(A*H₁)) := by
    have h := hWnorm.trans (mul_le_mul_of_nonneg_left hZ₁N hM₀)
    exact ⟨W,(S.apply_symm_apply _).symm,hW,h,h⟩
  have hq : HasSlabSobolevBounds m m q (M*(A*H₀)) (M*(A*H₀)) := by
    have h := hV₀norm.trans (mul_le_mul_of_nonneg_left hZ₀bound hM₀)
    exact ⟨V₀,(S.apply_symm_apply _).symm,hV₀,h,h⟩
  obtain ⟨V,hVbase,hV,_,hVnorm⟩ := hp.sub hq
  refine ⟨V₁,V,hV₁,hV,?_,?_,?_⟩
  · filter_upwards [hV₁rep,hZ₁rep,ae_timeInterior T] with t ht hz hi
    filter_upwards [ht,hz] with x hx hzx
    rw [hx,hD₀eq [] ⟨hi,mem_univ x⟩,hzx]
    rfl
  · rw [hVbase,S.symm_apply_apply]
    filter_upwards [hWrep,hV₀rep,hZ₁rep,hZ₀rep,Lp.coeFn_sub p q,ae_timeInterior T]
      with t hwt hvt hs₁ hs₀ hpq hi
    change (p-q) t = p t-q t at hpq
    rw [hpq]
    filter_upwards [hwt,hvt,hs₁,hs₀,Lp.coeFn_sub (p t) (q t)] with x hw hv h₁ h₀ hx
    change p t x = D₁ [] (t,x) (S.symm (Z₁ []) t x) at hw
    change q t x = D₀ [] (t,x) (S.symm (Z₀ []) t x) at hv
    change (p t-q t) x = p t x-q t x at hx
    rw [hx,hw,hv,h₁,h₀,hD₁eq [] ⟨hi,mem_univ x⟩,hD₀eq [] ⟨hi,mem_univ x⟩]
    simp only [orderedDerivative,spacetimeSpatialWord,List.map_nil,C₀,C₁,comp_apply,map_sub]
  · calc
      _ ≤ M*(A*H₁)+(2:ℝ)^m*(M*(A*H₁)+M*(A*H₀)) :=
        add_le_add (hV₁norm.trans (mul_le_mul_of_nonneg_left hZ₁N hM₀)) hVnorm
      _ ≤ M*(A*(H₀+H₁))+(2:ℝ)^m*(M*(A*H₁)+M*(A*H₀)) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hH₀) hA₀) hM₀) le_rfl
      _ = _ := by ring

end ChaplyginBlowup.Acoustic
