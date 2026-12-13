import ChaplyginBlowup.SlabWeakLocalCoefficientProduct
import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.FiniteCoordinateWeakJets
import ChaplyginBlowup.OpenAIGeometry.LpParameterIntegral

/-! A high coefficient is controlled in spatial L² uniformly in time.
Its low-order partner is controlled in spatial L∞ with a time L² bound. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

set_option maxHeartbeats 8000000 in
theorem exists_slabWord_spatialSup_timeL2 {T : ℝ} {k : ℕ}
    (u : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo k u)
    (l : List Space) (hl : l.length+2 ≤ k) :
    ∃ H : ℝ → ℝ, MemLp H 2 (timeMeasure T) ∧ (∀ t, 0 ≤ H t) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, ‖(slabSpatialSlices T).symm (u l) t x‖ ≤ H t := by
  let P := slabSpatialSlices T
  let w (j : List (Fin 3)) := P.symm (u (j.map axis))
  let U (j : List Space) := P (coordinateJetEvaluation j w)
  have hAxis := ae_coordinateWord_weakDerivative_slices hu
  have hWeak : HasSpatialWeakDerivativesTo k U := fun j e hj =>
    isSpatialWeakDerivative_slabSpatialSlices (coordinateJetEvaluation_timeL2_finiteWeakDerivative w hAxis j hj e)
  have hEq (j : List Space) (hj : j.length ≤ k) : U j = u j := by
    induction j with
    | nil => exact P.apply_symm_apply _
    | cons e j ih =>
      have hj' : j.length < k := Nat.lt_of_succ_le hj
      have h := hWeak j e hj'
      rw [ih hj'.le] at h
      exact h.unique (hu j e hj')
  have hRep (j : List Space) (hj : j.length ≤ k) :
      ∀ᵐ t ∂timeMeasure T, P.symm (u j) t = coordinateJetEvaluation j (fun i => w i t) := by
    rw [← hEq j hj]
    simpa only [U,LinearIsometryEquiv.symm_apply_apply] using coordinateJetEvaluation_timeL2_ae w j
  obtain ⟨C,hC,hSup⟩ := exists_weakHilbert_wordEssSupBound (K := Space)
  let H (t : ℝ) := C*∑ i : Fin 3, (‖P.symm (u l) t‖+
    2*‖P.symm (u (axis i::l)) t‖+‖P.symm (u (axis i::axis i::l)) t‖)
  have hMem (j : List Space) : MemLp (fun t => ‖P.symm (u j) t‖) 2 (timeMeasure T) :=
    (Lp.memLp (P.symm (u j))).norm
  have hH : MemLp H 2 (timeMeasure T) := by
    apply MemLp.const_mul
    exact memLp_finsetSum _ (fun i _ => ((hMem l).add ((hMem (axis i::l)).const_mul 2)).add
      (hMem (axis i::axis i::l)))
  refine ⟨H,hH,fun t => by dsimp only [H]; positivity,?_⟩
  have hRep₁ : ∀ᵐ t ∂timeMeasure T, ∀ i : Fin 3,
      P.symm (u (axis i::l)) t = coordinateJetEvaluation (axis i::l) (fun j => w j t) :=
    ae_all_iff.mpr fun i => hRep (axis i::l) (by simp only [List.length_cons]; omega)
  have hRep₂ : ∀ᵐ t ∂timeMeasure T, ∀ i : Fin 3,
      P.symm (u (axis i::axis i::l)) t =
        coordinateJetEvaluation (axis i::axis i::l) (fun j => w j t) :=
    ae_all_iff.mpr fun i => hRep (axis i::axis i::l) (by simpa only [List.length_cons,Nat.add_assoc] using hl)
  filter_upwards [hAxis,hRep l (by omega),hRep₁,hRep₂] with t hwt h₀ h₁ h₂
  let J (j : List Space) := coordinateJetEvaluation j (fun i => w i t)
  have hWeakJ (j : List Space) (hj : j.length < k) (e : Space) :
      IsSpatialWeakDerivative e (J j) (J (e::j)) := by
    apply coordinateJetEvaluation_weakDerivative_of_length
    intro i hi d
    exact hwt i (hi.symm ▸ hj) d
  have hBound := (hSup J k hWeakJ l hl).1
  exact hBound.mono fun x hx => by
    change ‖P.symm (u l) t x‖ ≤ H t
    rw [h₀]
    simpa only [H,h₀,h₁,h₂,J] using hx

private theorem memLp_two_prod_of_slice_majorant
    {F : SpaceTime → Space} {T : ℝ} {B : ℝ → ℝ}
    (hF : AEStronglyMeasurable F (labelSlabMeasure T)) (hB : MemLp B 2 (timeMeasure T))
    (hSlice : ∀ᵐ t ∂timeMeasure T, MemLp (fun x => F (t,x)) 2 (volume : Measure Space) ∧
      lpNorm (fun x => F (t,x)) 2 volume ≤ ‖B t‖) :
    MemLp F 2 (labelSlabMeasure T) := by
  apply (memLp_two_iff_integrable_sq_norm hF).mpr
  let f (z : SpaceTime) := ‖F z‖^2
  have hf : AEStronglyMeasurable f (labelSlabMeasure T) := hF.norm.pow 2
  refine (integrable_prod_iff hf).2 ⟨?_,?_⟩
  · filter_upwards [hSlice] with t ht
    exact (memLp_two_iff_integrable_sq_norm ht.1.1).mp ht.1
  · have hInt := (memLp_two_iff_integrable_sq_norm hB.1).mp hB
    apply hInt.mono' hf.norm.integral_prod_right'
    filter_upwards [hSlice] with t ht
    have rewriteIntegral :
        (∫ x, ‖f (t,x)‖) = (lpNorm (fun x : Space => F (t,x)) 2 volume)^2 := by
      simp only [f,norm_pow,norm_norm]
      rw [EulerLpParameterIntegral.integral_norm_sq_eq _ _ ht.1,toReal_eLpNorm ht.1.1]
    rw [rewriteIntegral,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ lpNorm_nonneg ht.2 2

set_option maxHeartbeats 8000000 in
theorem slabProductMemLp_of_highCoefficient {T : ℝ}
    {A : SpaceTime → Space →L[ℝ] Space} (hA : AEStronglyMeasurable A (labelSlabMeasure T))
    {K : ℝ} (hK : 0 ≤ K)
    (hSlice : ∀ᵐ t ∂timeMeasure T,
      MemLp (fun x => A (t,x)) 2 (volume : Measure Space) ∧ lpNorm (fun x => A (t,x)) 2 volume ≤ K)
    {k : ℕ} (u : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo k u)
    (l : List Space) (hl : l.length+2 ≤ k) :
    slabProductMemLp A (u l) := by
  let f := (spaceFirstSlabEquiv T).symm (u l)
  let F (z : SpaceTime) := A z (f z)
  let P := (slabSpatialSlices T).symm
  have hP : P (u l) = slabL2Slices T f := by
    rw [← (spaceFirstSlabEquiv T).apply_symm_apply (u l)]
    exact (slabSpatialSlices T).symm_apply_apply _
  have hEval : Continuous (fun q : (Space →L[ℝ] Space) × Space => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hF : AEStronglyMeasurable F (labelSlabMeasure T) :=
    hEval.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable f))
  obtain ⟨H,hH,hH₀,hU⟩ := exists_slabWord_spatialSup_timeL2 u hu l hl
  change MemLp F 2 (labelSlabMeasure T)
  apply memLp_two_prod_of_slice_majorant hF (hH.const_mul K)
  rw [hP] at hU
  filter_upwards [hSlice,hU,slabL2Slices_ae f,hA.prodMk_left,(Lp.aestronglyMeasurable f).prodMk_left]
    with t hAt hUt hRep hAs hFs
  let g (x : Space) := ‖A (t,x)‖
  let R := H t • g
  have hR : MemLp R 2 (volume : Measure Space) := hAt.1.norm.const_smul (H t)
  have hPt : ∀ᵐ x ∂volume, ‖F (t,x)‖ ≤ R x := by
    filter_upwards [hUt,hRep] with x hx hr
    change ‖A (t,x) (f (t,x))‖ ≤ H t*‖A (t,x)‖
    rw [← hr,mul_comm]
    exact (A (t,x)).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hFslice : MemLp (fun x => F (t,x)) 2 (volume : Measure Space) := hR.of_le
    (hEval.comp_aestronglyMeasurable (hAs.prodMk hFs)) (hPt.mono fun x hx => hx.trans (Real.le_norm_self _))
  refine ⟨hFslice,?_⟩
  have hNorm : lpNorm (fun x => F (t,x)) 2 volume ≤ lpNorm R 2 volume := by
    rw [← toReal_eLpNorm hFslice.1,← toReal_eLpNorm hR.1]
    exact ENNReal.toReal_mono hR.eLpNorm_ne_top
      (eLpNorm_mono_ae (hPt.mono fun x hx => hx.trans (Real.le_norm_self _)))
  have hCompute : lpNorm R 2 volume = H t*lpNorm (fun x => A (t,x)) 2 volume := by
    change lpNorm (H t • g) 2 volume = _
    rw [lpNorm_const_smul]
    change ‖H t‖ * lpNorm (fun x => ‖A (t,x)‖) 2 volume = _
    rw [Real.norm_of_nonneg (hH₀ t),lpNorm_norm hAt.1.1]
  rw [hCompute] at hNorm
  exact hNorm.trans (by
    simpa only [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg hK (hH₀ t)),mul_comm] using
      mul_le_mul_of_nonneg_left hAt.2 (hH₀ t))

end ChaplyginBlowup.TimeSobolev
