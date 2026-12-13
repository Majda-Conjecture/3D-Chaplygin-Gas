import ChaplyginBlowup.SlabJointCoefficientDifference
import ChaplyginBlowup.WeakSobolevWordInterpolation
import ChaplyginBlowup.OrderedPartitionCombinatorics
import Mathlib.Algebra.Ring.GeomSum

/-! Control the pointwise spatial Sobolev word norms by an actual
scalar (L^2) time function. Its norm is bounded by the sums of genuine
space-time derivatives in the fixed Jacobi problem. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

private def timeSliceNorm {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (v : TimeL2 T E) : TimeL2 T ℝ :=
  (Lp.memLp v).norm.toLp (fun t => ‖v t‖)

private theorem timeSliceNorm_ae {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (v : TimeL2 T E) : (timeSliceNorm v : ℝ → ℝ) =ᵐ[timeMeasure T] fun t => ‖v t‖ :=
  MemLp.coeFn_toLp (Lp.memLp v).norm

private theorem norm_timeSliceNorm {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (v : TimeL2 T E) : ‖timeSliceNorm v‖ = ‖v‖ := by
  simp only [Lp.norm_def]
  rw [eLpNorm_congr_ae (timeSliceNorm_ae v),eLpNorm_norm]

/-- A finite sum of actual time-slice norms. It dominates the spatial
word maximum at every retained order almost everywhere in time. -/
def timeSpatialWordControl {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (u : List Space → TimeL2 T E) (m : ℕ) : TimeL2 T ℝ :=
  ∑ j ∈ range (m+1), ∑ I : Fin j → Fin 3,
    timeSliceNorm (u ((List.ofFn I).map axis))

theorem timeSpatialWordControl_congr {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    {u v : List Space → TimeL2 T E} (m : ℕ)
    (h : ∀ l : List Space, l.length ≤ m → u l = v l) :
    timeSpatialWordControl u m = timeSpatialWordControl v m := by
  unfold timeSpatialWordControl
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro I _
  rw [h _ (by simpa only [List.length_map,List.length_ofFn] using Nat.lt_succ_iff.mp (mem_range.mp hj))]

private theorem timeSpatialWordControl_ae {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (u : List Space → TimeL2 T E) (m : ℕ) :
    ∀ᵐ t ∂timeMeasure T, timeSpatialWordControl u m t =
      ∑ j ∈ range (m+1), ∑ I : Fin j → Fin 3,
        ‖u ((List.ofFn I).map axis) t‖ := by
  let v (j : ℕ) (I : Fin j → Fin 3) := u ((List.ofFn I).map axis)
  let B (j : ℕ) := ∑ I : Fin j → Fin 3, timeSliceNorm (v j I)
  have hB (j : ℕ) : ∀ᵐ t ∂timeMeasure T, B j t = ∑ I : Fin j → Fin 3, ‖v j I t‖ := by
    filter_upwards [Lp.coeFn_fun_finsetSum (univ : Finset (Fin j → Fin 3)) (fun I => timeSliceNorm (v j I)),
      ae_all_iff.mpr (fun I => timeSliceNorm_ae (v j I))] with t ht hPt
    change B j t = ∑ I : Fin j → Fin 3, timeSliceNorm (v j I) t at ht
    rw [ht]
    exact sum_congr rfl (fun I _ => hPt I)
  filter_upwards [Lp.coeFn_fun_finsetSum (range (m+1)) B,ae_all_iff.mpr hB] with t ht hBt
  change timeSpatialWordControl u m t = ∑ j ∈ range (m+1), B j t at ht
  rw [ht]
  exact sum_congr rfl (fun j _ => hBt j)

theorem timeSpatialWordControl_dominates {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : List Space → TimeL2 T (HilbertSpatialL2 E)) (m : ℕ) :
    ∀ᵐ t ∂timeMeasure T, 0 ≤ timeSpatialWordControl u m t ∧ ∀ j ≤ m,
      spatialWordMaximum (fun l => u l t) j ≤ timeSpatialWordControl u m t := by
  filter_upwards [timeSpatialWordControl_ae u m] with t ht
  rw [ht]
  let f (j : ℕ) (I : Fin j → Fin 3) := ‖u ((List.ofFn I).map axis) t‖
  have h0 (j : ℕ) (I : Fin j → Fin 3) : 0 ≤ f j I := norm_nonneg _
  refine ⟨sum_nonneg (fun j _ => sum_nonneg (fun I _ => h0 j I)),?_⟩
  intro j hj
  change (univ : Finset (Fin j → Fin 3)).sup' univ_nonempty (f j) ≤
    ∑ k ∈ range (m+1), ∑ I : Fin k → Fin 3, f k I
  apply Finset.sup'_le
  intro I hI
  exact (Finset.single_le_sum (fun w _ => h0 j w) hI).trans
    (Finset.single_le_sum (f := fun k => ∑ w : Fin k → Fin 3, f k w)
      (fun k _ => sum_nonneg (fun w _ => h0 k w)) (mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem norm_timeSpatialWordControl_le {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (u : List Space → TimeL2 T E) (m : ℕ) :
    ‖timeSpatialWordControl u m‖ ≤
      ∑ j ∈ range (m+1), ∑ I : Fin j → Fin 3, ‖u ((List.ofFn I).map axis)‖ := by
  unfold timeSpatialWordControl
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_)
  apply sum_le_sum
  intro I _
  rw [norm_timeSliceNorm]

theorem norm_timeSpatialWordControl_le_of_wordNorm {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (u : List Space → TimeL2 T E) (m : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hU : ∀ j ≤ m, ∀ I : Fin j → Fin 3, ‖u ((List.ofFn I).map axis)‖ ≤ B) :
    ‖timeSpatialWordControl u m‖ ≤ (3:ℝ)^(m+1)*B := by
  refine (norm_timeSpatialWordControl_le u m).trans ?_
  have hCount : (∑ j ∈ range (m+1), (3:ℝ)^j) ≤ (3:ℝ)^(m+1) := by
    have hg := geom_sum_mul (3:ℝ) (m+1)
    have hn : 0 ≤ ∑ j ∈ range (m+1), (3:ℝ)^j := sum_nonneg (fun j _ => by positivity)
    norm_num at hg
    linarith only [hg,hn]
  calc
    _ ≤ ∑ j ∈ range (m+1), ∑ _I : Fin j → Fin 3, B :=
      sum_le_sum fun j hj => sum_le_sum fun I _ =>
        hU j (Nat.lt_succ_iff.mp (mem_range.mp hj)) I
    _ = (∑ j ∈ range (m+1), (3:ℝ)^j)*B := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
        Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount hB

def spatialWordTimeControl {T : ℝ} (u : List Space → spaceFirstL2 T) (m : ℕ) : TimeL2 T ℝ :=
  timeSpatialWordControl (fun l => (slabSpatialSlices T).symm (u l)) m

theorem spatialWordTimeControl_dominates {T : ℝ} (u : List Space → spaceFirstL2 T) (m : ℕ) :
    ∀ᵐ t ∂timeMeasure T, 0 ≤ spatialWordTimeControl u m t ∧ ∀ j ≤ m,
      spatialWordMaximum (fun l => (slabSpatialSlices T).symm (u l) t) j ≤ spatialWordTimeControl u m t :=
  timeSpatialWordControl_dominates _ m

theorem norm_spatialWordTimeControl_le {T : ℝ} (u : List Space → spaceFirstL2 T) (m : ℕ) :
    ‖spatialWordTimeControl u m‖ ≤
      ∑ j ∈ range (m+1), ∑ I : Fin j → Fin 3, ‖u ((List.ofFn I).map axis)‖ := by
  simpa only [spatialWordTimeControl,LinearIsometryEquiv.norm_map] using
    norm_timeSpatialWordControl_le (fun l => (slabSpatialSlices T).symm (u l)) m

theorem norm_spatialWordTimeControl_le_of_wordMaximum {T : ℝ}
    (u : List Space → spaceFirstL2 T) (m : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hU : ∀ j ≤ m, spatialWordMaximum u j ≤ B) :
    ‖spatialWordTimeControl u m‖ ≤ (3:ℝ)^(m+1)*B := by
  apply norm_timeSpatialWordControl_le_of_wordNorm _ m hB
  intro j hj I
  simpa only [LinearIsometryEquiv.norm_map] using (norm_weakWord_le_maximum u I).trans (hU j hj)

set_option maxHeartbeats 9500000 in
/-- Fixed coefficients such as the logarithmic weight are controlled by
their pointwise derivative bounds. The coefficient need not be in L². -/
theorem norm_timeL2_orderedJetProduct_le_of_operatorBound {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : ℝ → List Space → HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E)
    (U : List Space → TimeL2 T (HilbertSpatialL2 E))
    (V : TimeL2 T (HilbertSpatialL2 E)) (I : List (Fin 3)) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hA : ∀ᵐ t ∂timeMeasure T, ∀ J : List (Fin 3), J.length ≤ I.length → ‖A t (J.map axis)‖ ≤ C)
    (hU : ∀ J : List (Fin 3), J.length ≤ I.length → ‖U (J.map axis)‖ ≤ M)
    (hV : ∀ᵐ t ∂timeMeasure T, V t = orderedJetProduct (A t) (fun l => U l t) (I.map axis)) :
    ‖V‖ ≤ ((2:ℝ)^I.length*(3:ℝ)^(I.length+1))*(C*M) := by
  let N := timeSpatialWordControl U I.length
  let D := (2:ℝ)^I.length*C
  have hD : 0 ≤ D := mul_nonneg (by positivity) hC
  have hN : ‖N‖ ≤ (3:ℝ)^(I.length+1)*M :=
    norm_timeSpatialWordControl_le_of_wordNorm U I.length hM (fun k hk j =>
      hU (List.ofFn j) (by simpa only [List.length_ofFn] using hk))
  have hAux : ∀ᵐ t ∂timeMeasure T, ‖V t‖ ≤ D*‖N t‖ := by
    filter_upwards [hA,hV,timeSpatialWordControl_dominates U I.length] with t ha hv hn
    have hEq : orderedJetProduct (A t) (fun l => U l t) (I.map axis) =
        orderedJetProduct (fun l => A t (l.map axis)) (fun l => U (l.map axis) t) I := by
      simp only [orderedJetProduct,derivativePartitions_map,List.map_map,Function.comp_def]
    have hu (l : List (Fin 3)) (hl : l.length ≤ I.length) : ‖U (l.map axis) t‖ ≤ N t := by
      have hp := (norm_weakWord_le_maximum (fun l => U l t) l.get).trans (hn.2 l.length hl)
      simpa only [List.ofFn_get] using hp
    rw [hv,hEq,Real.norm_of_nonneg hn.1]
    simpa only [D,mul_assoc] using norm_orderedJetProduct_le_of_operatorBound
      (fun l => A t (l.map axis)) (fun l => U (l.map axis) t) I hC ha hu
  calc
    _ ≤ D*‖N‖ := Lp.norm_le_mul_norm_of_ae_le_mul hAux
    _ ≤ D*((3:ℝ)^(I.length+1)*M) := mul_le_mul_of_nonneg_left hN hD
    _ = _ := by dsimp only [D]; ring

end ChaplyginBlowup.TimeSobolev
