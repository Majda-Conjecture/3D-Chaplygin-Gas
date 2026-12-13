import ChaplyginBlowup.JacobiFiniteSpatialCoefficientWords
import ChaplyginBlowup.PiolaFiniteSpatialRegularity
import ChaplyginBlowup.PiolaSpaceSliceDerivative
import ChaplyginBlowup.PiolaLabelNormBounds
import ChaplyginBlowup.PiolaKineticTimeBounds
import ChaplyginBlowup.CoordinateJetNorm
import ChaplyginBlowup.PiolaCoefficientPerturbationJets
import ChaplyginBlowup.MeasurableTimeSpatialWords

/-! Recover the genuine Piola coefficient words using time-continuous
spatial derivatives and the spatial Sobolev bounds of each time slice. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

private theorem orderedDerivative_lpNorm_le_coordinateL2 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hF : CoordinateL2Bound f n C)
    (l : List Space) (hl : l.length ≤ n) :
    MemLp (orderedDerivative l f) 2 (volume : Measure Space) ∧
      lpNorm (orderedDerivative l f) 2 volume ≤ (∏ i : Fin l.length, ‖l.get i‖)*((3:ℝ)^l.length*C) := by
  let B := ∏ i : Fin l.length, ‖l.get i‖
  let d := iteratedFDeriv ℝ l.length f
  have hB : 0 ≤ B := prod_nonneg fun i _ => norm_nonneg _
  have hD := lpNorm_iteratedFDeriv_le_coordinateWords hf l.length volume hC
    (fun j hj => hF j (hj.symm ▸ hl))
  have hPoint (x : Space) : ‖orderedDerivative l f x‖ ≤ B*‖d x‖ := by
    have h := iteratedFDeriv_apply_directionWord l.length l.get hf x
    rw [List.ofFn_get] at h
    rw [← h,mul_comm]
    exact (d x).le_opNorm l.get
  have hSC : Continuous (orderedDerivative l f) := continuousOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn).continuousOn
  have hMajor : MemLp (B • fun x => ‖d x‖) 2 (volume : Measure Space) := hD.1.norm.const_smul B
  have hMem := hMajor.of_le hSC.aestronglyMeasurable
    (Eventually.of_forall fun x => (hPoint x).trans (Real.le_norm_self _))
  have hNorm := lpNorm_mono_real hMajor hPoint
  rw [lpNorm_const_smul] at hNorm
  change lpNorm (orderedDerivative l f) 2 volume ≤ ‖B‖*lpNorm (fun x => ‖d x‖) 2 volume at hNorm
  rw [Real.norm_of_nonneg hB,lpNorm_norm hD.1.1] at hNorm
  exact ⟨hMem,hNorm.trans (mul_le_mul_of_nonneg_left hD.2 hB)⟩

set_option maxHeartbeats 18000000 in
private theorem finitePiolaSpatialCoefficients_of_sliceRepresentatives {T : ℝ} {n : ℕ} (hn : 3 ≤ n)
    {F : SpaceTime → Space →L[ℝ] Space}
    (hAt : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => F (t,x)))
    (c : Space →L[ℝ] Space) {N : ℝ} (hN : 0 ≤ N)
    (hBudget : ∀ᵐ t ∂timeMeasure T,
      CoordinateL2Bound (fun x => spatialOperatorEntries (F (t,x)-c)) n N)
    (A : List Space → SpaceTime → Space →L[ℝ] Space)
    (hMeas : ∀ l, StronglyMeasurable (A l))
    (hAeq : ∀ l t, t ∈ Ioo 0 T →
      (fun x => A l (t,x)) = orderedDerivative l (fun x => F (t,x))) :
    FinitePiolaSpatialCoefficients T n A := by
  classical
  let a (t : ℝ) (x : Space) := spatialOperatorEntries (F (t,x)-c)
  have hSmooth (l : List Space) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ContDiff ℝ ∞ (fun x => A l (t,x)) := by
    rw [hAeq l t ht]
    exact contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hAt t ht).contDiffOn)
  have hDer (l : List Space) (e : Space) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      A (e::l) (t,x) = fderiv ℝ (fun y => A l (t,y)) x e := by
    change (fun y => A (e::l) (t,y)) x = _
    rw [hAeq (e::l) t ht,hAeq l t ht] <;> rfl
  have hAs (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (a t) :=
    spatialOperatorEntries.contDiff.comp ((hAt t ht).sub contDiff_const)
  let c₀ (l : List Space) := if l = [] then c else 0
  have hRead (l : List Space) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      A l (t,x) = spatialMatrixAction (orderedDerivative l (a t) x)+c₀ l := by
    let g (x : Space) := F (t,x)-c
    have hg : ContDiff ℝ ∞ g := (hAt t ht).sub contDiff_const
    have hOperator : spatialMatrixAction (orderedDerivative l (a t) x) = orderedDerivative l g x := by
      rw [show orderedDerivative l (a t) x = spatialOperatorEntries (orderedDerivative l g x)
        from orderedDerivative_operatorEntries_on isOpen_univ l hg.contDiffOn (mem_univ _)]
      exact ContinuousLinearMap.ext (spatialMatrixAction_entries_apply _)
    have hSplit : (fun x => F (t,x)) = g+(fun _ : Space => c) :=
      funext fun x => (sub_add_cancel (F (t,x)) c).symm
    change (fun y => A l (t,y)) x = _
    rw [hAeq l t ht,hOperator,hSplit]
    change orderedDerivative l (fun y => g y+c) x = _
    rw [orderedDerivative_add isOpen_univ l hg.contDiffOn (contDiffOn_const (c := c)) (mem_univ _)]
    by_cases hl : l = []
    · subst l
      rfl
    · rw [orderedDerivative_const_nonempty c l hl]
      simp only [c₀,if_neg hl,Pi.zero_apply]
  let L (l : List Space) := (∏ i : Fin l.length, ‖l.get i‖)*((3:ℝ)^l.length*N)
  have hL₀ (l : List Space) : 0 ≤ L l := mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (by positivity) hN)
  have hLp (t : ℝ) (ht : t ∈ Ioo 0 T) (hData : CoordinateL2Bound (a t) n N)
      (l : List Space) (hl : l.length ≤ n) :
      MemLp (orderedDerivative l (a t)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative l (a t)) 2 volume ≤ L l :=
    orderedDerivative_lpNorm_le_coordinateL2 (hAs t ht) hN hData l hl
  have hSpatialL2 (l : List Space) (hl : l ≠ []) (hln : l.length ≤ n) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂timeMeasure T,
        MemLp (fun x => A l (t,x)) 2 (volume : Measure Space) ∧
        lpNorm (fun x => A l (t,x)) 2 volume ≤ M := by
    refine ⟨‖spatialMatrixAction‖*L l,mul_nonneg spatialMatrixAction.opNorm_nonneg (hL₀ l),?_⟩
    filter_upwards [hBudget,ae_timeInterior T] with t hData ht
    have h := hLp t ht hData l hln
    have he : (fun x => A l (t,x)) = spatialMatrixAction ∘ orderedDerivative l (a t) := by
      funext x
      exact (hRead l t ht x).trans (by simp only [c₀,if_neg hl,add_zero,Function.comp_apply])
    rw [he]
    let f := orderedDerivative l (a t)
    let u := h.1.toLp f
    let w := spatialMatrixAction.compLp u
    have hMem : MemLp (spatialMatrixAction ∘ f) 2 (volume : Measure Space) :=
      spatialMatrixAction.comp_memLp' h.1
    have hu : (u : Space → SpatialMatrixEntries) =ᵐ[volume] f := h.1.coeFn_toLp
    have hw : (w : Space → (Space →L[ℝ] Space)) =ᵐ[volume] spatialMatrixAction ∘ f :=
      (spatialMatrixAction.coeFn_compLp' u).trans
        (hu.mono fun x hx => congrArg spatialMatrixAction hx)
    have huNorm : ‖u‖ = lpNorm f 2 volume := by
      rw [Lp.norm_def,eLpNorm_congr_ae hu,toReal_eLpNorm h.1.1]
    have hwNorm : ‖w‖ = lpNorm (spatialMatrixAction ∘ f) 2 volume := by
      rw [Lp.norm_def,eLpNorm_congr_ae hw,toReal_eLpNorm hMem.1]
    refine ⟨hMem,?_⟩
    change lpNorm (spatialMatrixAction ∘ f) 2 volume ≤ ‖spatialMatrixAction‖*L l
    rw [← hwNorm]
    exact (spatialMatrixAction.norm_compLp_le u).trans
      (mul_le_mul_of_nonneg_left (huNorm.trans_le h.2) spatialMatrixAction.opNorm_nonneg)
  obtain ⟨C,hC,hSup⟩ := exists_smoothHilbert_wordSupBound (K := SpatialMatrixEntries)
  let M (l : List Space) := ‖spatialMatrixAction‖*(C*∑ i : Fin 3,
    (L l+2*L (axis i::l)+L (axis i::axis i::l)))+‖c₀ l‖
  have hM₀ (l : List Space) : 0 ≤ M l := by dsimp only [M]; positivity
  have hPoint (l : List Space) (hl : l.length ≤ n-2) :
      ∀ᵐ t ∂timeMeasure T, ∀ x, ‖A l (t,x)‖ ≤ M l := by
    filter_upwards [hBudget,ae_timeInterior T] with t hData ht
    intro x
    let a₀ (j : List Space) := orderedDerivative j (a t)
    let J (j : List Space) : HilbertSpatialL2 SpatialMatrixEntries :=
      if h : j.length ≤ n then (hLp t ht hData j h).1.toLp (a₀ j) else 0
    have hJ (j : List Space) (hj : j.length ≤ n) :
        (J j : Space → SpatialMatrixEntries) =ᵐ[volume] a₀ j := by
      simpa only [J,dif_pos hj] using (hLp t ht hData j hj).1.coeFn_toLp
    have hJnorm (j : List Space) (hj : j.length ≤ n) : ‖J j‖ ≤ L j := by
      rw [Lp.norm_def,eLpNorm_congr_ae (hJ j hj),toReal_eLpNorm (hLp t ht hData j hj).1.1]
      exact (hLp t ht hData j hj).2
    have hS (j : List Space) : ContDiff ℝ ∞ (a₀ j) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ j (hAs t ht).contDiffOn)
    have hS' (j : List Space) (i : Fin 3) (y : Space) :
        fderiv ℝ (a₀ j) y (axis i) = a₀ (axis i::j) y := rfl
    have hmajor := (hSup a₀ J n hS hS' hJ l (by omega) x).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => add_le_add
        (add_le_add (hJnorm l (by omega))
          (mul_le_mul_of_nonneg_left (hJnorm (axis i::l) (by simp only [List.length_cons]; omega)) (by norm_num)))
        (hJnorm (axis i::axis i::l) (by simp only [List.length_cons]; omega))) hC.le)
    rw [hRead l t ht x]
    exact (norm_add_le _ _).trans (add_le_add
      ((spatialMatrixAction.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hmajor (norm_nonneg _))) le_rfl)
  have hBound (l : List Space) (hl : l.length ≤ n-2) :
      MemLp (A l) ∞ (labelSlabMeasure T) := by
    apply memLp_top_of_bound (hMeas l).aestronglyMeasurable (M l)
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_le (hMeas l).measurable.norm measurable_const)).mpr
      ((hPoint l hl).mono fun t ht => Eventually.of_forall ht)
  let B : ℝ≥0 := ⟨∑ i : Fin 3, M [axis i],sum_nonneg fun _ _ => hM₀ _⟩
  have hLipschitz : ∀ᵐ t ∂timeMeasure T, LipschitzWith B (fun x : Space => A [] (t,x)) := by
    have hAxes : ∀ᵐ t ∂timeMeasure T, ∀ i : Fin 3, ∀ x, ‖A [axis i] (t,x)‖ ≤ M [axis i] :=
      ae_all_iff.mpr fun i => hPoint [axis i] (by simp only [List.length_singleton]; omega)
    filter_upwards [ae_timeInterior T,hAxes] with t ht hAxes
    apply lipschitzWith_of_nnnorm_fderiv_le ((hSmooth [] t ht).differentiable (by simp))
    intro x
    change ‖fderiv ℝ (fun y => A [] (t,y)) x‖ ≤ ∑ i : Fin 3, M [axis i]
    refine (opNorm_le_sum_axis _).trans (sum_le_sum fun i _ => ?_)
    rw [← hDer [] (axis i) t ht x]
    exact hAxes i x
  exact ⟨hMeas,hSmooth,hDer,hBound,hSpatialL2,⟨B,hLipschitz⟩⟩

set_option maxHeartbeats 18000000 in
theorem exists_finitePiolaSpatialCoefficients_of_spatialSlices {T : ℝ} {n : ℕ} (hn : 3 ≤ n)
    {F : SpaceTime → Space →L[ℝ] Space}
    (hAt : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => F (t,x)))
    (hF : ∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) F) (slabInterior T))
    (c : Space →L[ℝ] Space) {N : ℝ} (hN : 0 ≤ N)
    (hBudget : ∀ᵐ t ∂timeMeasure T,
      CoordinateL2Bound (fun x => spatialOperatorEntries (F (t,x)-c)) n N) :
    ∃ A : List Space → SpaceTime → Space →L[ℝ] Space,
      (∀ l, EqOn (A l) (orderedDerivative (spacetimeSpatialWord l) F) (slabInterior T)) ∧
      FinitePiolaSpatialCoefficients T n A := by
  classical
  let S : Set SpaceTime := slabInterior T
  let D (l : List Space) := orderedDerivative (spacetimeSpatialWord l) F
  let A (l : List Space) := S.piecewise (D l) 0
  have hEq (l : List Space) : EqOn (A l) (D l) S := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hOpen : IsOpen S := (slabInterior T).isOpen
  have hDC (l : List Space) : ContinuousOn (D l) S := (hF l).continuousOn
  have hMeas (l : List Space) : StronglyMeasurable (A l) :=
    ((hDC l).measurable_piecewise continuousOn_const hOpen.measurableSet).stronglyMeasurable
  have hAeq (l : List Space) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (fun x => A l (t,x)) = orderedDerivative l (fun x => F (t,x)) := by
    funext x
    exact (hEq l ⟨ht,mem_univ x⟩).trans
      (congrFun (orderedSpatialWord_slice_of_C1 isOpen_Ioo hF l t ht) x)
  exact ⟨A,hEq,finitePiolaSpatialCoefficients_of_sliceRepresentatives hn hAt c hN hBudget A hMeas hAeq⟩

set_option maxHeartbeats 4200000 in
/-- The coefficient bounds require measurable spatial words. Continuity
of the field in spacetime and smoothness of each spatial slice suffice. -/
theorem exists_finitePiolaSpatialCoefficients_of_continuousSlices {T : ℝ} {n : ℕ} (hn : 3 ≤ n)
    {F : SpaceTime → Space →L[ℝ] Space}
    (hAt : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => F (t,x)))
    (hF : ContinuousOn F (slabInterior T))
    (c : Space →L[ℝ] Space) {N : ℝ} (hN : 0 ≤ N)
    (hBudget : ∀ᵐ t ∂timeMeasure T,
      CoordinateL2Bound (fun x => spatialOperatorEntries (F (t,x)-c)) n N) :
    ∃ A : List Space → SpaceTime → Space →L[ℝ] Space,
      FinitePiolaSpatialCoefficients T n A ∧
      ∀ l t, t ∈ Ioo 0 T → (fun x => A l (t,x)) = orderedDerivative l (fun x => F (t,x)) := by
  classical
  let O : Set SpaceTime := slabInterior T
  let B : SpaceTime → Space →L[ℝ] Space := O.piecewise F 0
  have hB : Measurable B := hF.measurable_piecewise continuousOn_const (slabInterior T).isOpen.measurableSet
  have inside (t : ℝ) (ht : t ∈ Ioo 0 T) : (fun x => B (t,x)) = fun x => F (t,x) :=
    funext fun x => piecewise_eq_of_mem _ _ _ ⟨ht,mem_univ x⟩
  have hSmooth (t : ℝ) : ContDiff ℝ ∞ (fun x => B (t,x)) := by
    by_cases ht : t ∈ Ioo 0 T
    · rw [inside t ht]
      exact hAt t ht
    · have hz : (fun x => B (t,x)) = 0 :=
        funext fun x => piecewise_eq_of_notMem _ _ _ (fun hx => ht hx.1)
      rw [hz]
      exact contDiff_const
  let A (l : List Space) (y : SpaceTime) := orderedDerivative l (fun x => B (y.1,x)) y.2
  have hMeas (l : List Space) : StronglyMeasurable (A l) :=
    stronglyMeasurable_spatialWord_of_measurable hB hSmooth l
  have hAeq (l : List Space) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (fun x => A l (t,x)) = orderedDerivative l (fun x => F (t,x)) := by
    change orderedDerivative l (fun x => B (t,x)) = _
    rw [inside t ht]
  exact ⟨A,finitePiolaSpatialCoefficients_of_sliceRepresentatives hn hAt c hN hBudget A hMeas hAeq,hAeq⟩


/-- The fixed low operator bounds use two further derivatives of the
same physical coefficient, as allowed by the fixed background budget. -/
theorem boundedPiolaSpatialCoefficients_of_spatialSlices {T : ℝ} {b : ℕ} (hb : 1 ≤ b)
    {F : SpaceTime → Space →L[ℝ] Space}
    (hAt : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => F (t,x)))
    (hF : ∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) F) (slabInterior T))
    (c : Space →L[ℝ] Space) {N : ℝ} (hN : 0 ≤ N)
    (hBudget : ∀ᵐ t ∂timeMeasure T,
      CoordinateL2Bound (fun x => spatialOperatorEntries (F (t,x)-c)) (b+2) N)
    (A : List Space → SpaceTime → Space →L[ℝ] Space)
    (hA : ∀ l, EqOn (A l) (orderedDerivative (spacetimeSpatialWord l) F) (slabInterior T)) :
    ∀ l : List Space, l.length ≤ b → MemLp (A l) ∞ (labelSlabMeasure T) := by
  have witness := exists_finitePiolaSpatialCoefficients_of_spatialSlices
    (show 3 ≤ b+2 by omega) hAt hF c hN hBudget
  obtain ⟨A',hEq,hData⟩ := witness
  have hInterior : ∀ᵐ z ∂labelSlabMeasure T, z ∈ (slabInterior T : Set SpaceTime) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (slabInterior T).isOpen.measurableSet).mpr
      ((ae_timeInterior T).mono fun t ht => Eventually.of_forall fun x => ⟨ht,mem_univ x⟩)
  intro l hl
  exact (hData.bounded l (by simpa only [Nat.add_sub_cancel] using hl)).ae_eq
    (hInterior.mono fun z hz => (hEq l hz).trans (hA l hz).symm)

theorem memLp_top_operator_of_low_coordinateL2_of_spatialSlices {T : ℝ}
    {F : SpaceTime → Space →L[ℝ] Space}
    (hAt : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => F (t,x)))
    (hF : ∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) F) (slabInterior T))
    (c : Space →L[ℝ] Space) {N : ℝ} (hN : 0 ≤ N)
    (hBudget : ∀ᵐ t ∂timeMeasure T,
      CoordinateL2Bound (fun x => spatialOperatorEntries (F (t,x)-c)) 3 N) :
    MemLp F ∞ (labelSlabMeasure T) := by
  have witness := exists_finitePiolaSpatialCoefficients_of_spatialSlices (by decide : 3 ≤ 3)
    hAt hF c hN hBudget
  obtain ⟨A,hEq,hData⟩ := witness
  have hInterior : ∀ᵐ z ∂labelSlabMeasure T, z ∈ (slabInterior T : Set SpaceTime) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (slabInterior T).isOpen.measurableSet).mpr
      ((ae_timeInterior T).mono fun t ht => Eventually.of_forall fun x => ⟨ht,mem_univ x⟩)
  exact (hData.bounded [] (by decide)).ae_eq (hInterior.mono fun z hz => hEq [] hz)

end ChaplyginBlowup.Acoustic
