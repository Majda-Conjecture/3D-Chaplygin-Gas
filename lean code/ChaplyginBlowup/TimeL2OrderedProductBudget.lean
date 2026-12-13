import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! Integrate the leading and lower parts of a spatial Leibniz formula
in the physical time norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

private theorem norm_add_spatialProduct_term_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f u r : E) (A : E →L[ℝ] E) {D C : ℝ}
    (hA : ‖A‖ ≤ D) (hR : ‖r‖ ≤ C) :
    ‖f+(A u+r)‖ ≤ ‖f‖+D*‖u‖+C := by
  calc
    ‖f+(A u+r)‖ ≤ ‖f‖+‖A u+r‖ := norm_add_le _ _
    _ ≤ ‖f‖+(‖A u‖+‖r‖) := add_le_add le_rfl (norm_add_le _ _)
    _ ≤ ‖f‖+(D*‖u‖+C) := add_le_add le_rfl (add_le_add (A.le_of_opNorm_le hA _) hR)
    _ = ‖f‖+D*‖u‖+C := (add_assoc _ _ _).symm

private def timeSliceNorms {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    (u : TimeL2 T G) : TimeL2 T ℝ :=
  (Lp.memLp u).norm.toLp (fun t => ‖u t‖)

private theorem timeSliceNorms_norm {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    (u : TimeL2 T G) : ‖timeSliceNorms u‖ = ‖u‖ := by
  rw [timeSliceNorms,Lp.norm_toLp,eLpNorm_norm,Lp.norm_def]

private theorem timeSliceNorms_ae {T : ℝ} {G : Type*} [NormedAddCommGroup G]
    (u : TimeL2 T G) : ∀ᵐ t ∂timeMeasure T, timeSliceNorms u t = ‖u t‖ :=
  (Lp.memLp u).norm.coeFn_toLp

set_option maxHeartbeats 3500000 in
theorem norm_timeL2_add_orderedSpatialProduct_le_of_timeL2_commutator {T D : ℝ}
    (hD : 0 ≤ D)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (l : List Space) (V : List Space → TimeL2 T (HilbertSpatialL2 E))
    (F X : TimeL2 T (HilbertSpatialL2 E)) (g : TimeL2 T ℝ)
    (A : ℝ → List Space → HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E)
    (h : ∀ᵐ t ∂timeMeasure T,
      X t = F t+orderedJetProduct (A t) (fun j => V j t) l ∧
      ‖A t []‖ ≤ D ∧ ‖spatialWeakCommutator (A t) (fun j => V j t) l‖ ≤ ‖g t‖) :
    ‖X‖ ≤ ‖F‖+D*‖V l‖+‖g‖ := by
  let τ := timeMeasure T
  let f := timeSliceNorms F
  let w := timeSliceNorms (V l)
  let c := timeSliceNorms g
  let r : TimeL2 T ℝ := (f+D • w)+c
  have hRa : ∀ᵐ t ∂τ, r t = ‖F t‖+D*‖V l t‖+‖g t‖ := by
    have hf : ∀ᵐ t ∂τ, f t = ‖F t‖ := timeSliceNorms_ae F
    have hw : ∀ᵐ t ∂τ, w t = ‖V l t‖ := timeSliceNorms_ae (V l)
    have hc : ∀ᵐ t ∂τ, c t = ‖g t‖ := timeSliceNorms_ae g
    filter_upwards [hf,hw,hc,Lp.coeFn_smul D w,Lp.coeFn_add f (D • w),
      Lp.coeFn_add (f+D • w) c] with t hf hv hg hm ha hr
    simpa only [r,Pi.add_apply,Pi.smul_apply,ha,hm,smul_eq_mul,hf,hv,hg] using hr
  have hX : ∀ᵐ t ∂τ, ‖X t‖ ≤ ‖F t‖+D*‖V l t‖+‖g t‖ := by
    filter_upwards [h] with t ht
    rcases ht with ⟨he,hA,hComm⟩
    let z : HilbertSpatialL2 E := spatialWeakCommutator (A t) (fun j => V j t) l
    have hz : X t = F t+(A t [] (V l t)+z) := he.trans
      (congrArg (fun v : HilbertSpatialL2 E => F t+v)
        (sum_derivativePartitions_principalTerm l (fun j k => A t j (V k t))))
    calc
      ‖X t‖ = ‖F t+(A t [] (V l t)+z)‖ := congrArg norm hz
      _ ≤ _ := norm_add_spatialProduct_term_le (E := HilbertSpatialL2 E)
        (F t) (V l t) z (A t []) hA hComm
  have hXR : ‖X‖ ≤ ‖r‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hRa,hX] with t hrt hxt
    rw [hrt,Real.norm_of_nonneg ((norm_nonneg _).trans hxt)]
    exact hxt
  calc
    ‖X‖ ≤ ‖r‖ := hXR
    _ ≤ ‖f+D • w‖+‖c‖ := norm_add_le _ _
    _ ≤ ‖f‖+‖D • w‖+‖c‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by simp only [f,w,c,norm_smul,Real.norm_of_nonneg hD,timeSliceNorms_norm]

set_option maxHeartbeats 4400000 in
theorem norm_timeL2_add_orderedSpatialProduct_le {T C D : ℝ} (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (l : List Space) (V : List Space → TimeL2 T (HilbertSpatialL2 E))
    (F X : TimeL2 T (HilbertSpatialL2 E))
    (A : ℝ → List Space → HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E)
    (h : ∀ᵐ t ∂timeMeasure T,
      X t = F t+orderedJetProduct (A t) (fun j => V j t) l ∧
      ‖A t []‖ ≤ D ∧ ‖spatialWeakCommutator (A t) (fun j => V j t) l‖ ≤ C) :
    ‖X‖ ≤ ‖F‖+D*‖V l‖+Real.sqrt T*C := by
  let τ := timeMeasure T
  have hVol : τ univ = ENNReal.ofReal T := by simp [τ,timeMeasure,Real.volume_Ioc]
  letI : IsFiniteMeasure τ := ⟨hVol.symm ▸ ENNReal.ofReal_lt_top⟩
  have hg : MemLp (fun _ : ℝ => C) 2 τ := memLp_const C
  let g := hg.toLp (fun _ : ℝ => C)
  have hNorm : ‖g‖ = Real.sqrt T*C := by
    change ‖hg.toLp (fun _ : ℝ => C)‖ = _
    have hVol' : τ.real univ = T := by rw [Measure.real,hVol,ENNReal.toReal_ofReal hT]
    rw [Lp.norm_toLp,toReal_eLpNorm hg.1,lpNorm_const' (by norm_num) (by norm_num),Real.norm_of_nonneg hC,hVol',
      Real.sqrt_eq_rpow,mul_comm C] <;> norm_num
  rw [← hNorm]
  apply norm_timeL2_add_orderedSpatialProduct_le_of_timeL2_commutator hD l V F X g A
  filter_upwards [h,hg.coeFn_toLp] with t ht hgt
  refine ⟨ht.1,ht.2.1,?_⟩
  rw [show g t = C from hgt,Real.norm_of_nonneg hC]
  exact ht.2.2

end ChaplyginBlowup.TimeSobolev
