import ChaplyginBlowup.FiniteCoordinateWeakJets
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.WeakSobolevWordInterpolation
import ChaplyginBlowup.WeakSobolevWordSupremum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! A bound for any spatial word with prescribed directions follows
from the actual coordinate weak derivatives at the same order. -/

noncomputable section

open Finset Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem norm_coordinateJetEvaluation_le_of_length
    (l : List Space) (U : List (Fin 3) → HilbertSpatialL2 E)
    {M : ℝ} (hU : ∀ w, w.length = l.length → ‖U w‖ ≤ M) :
    ‖coordinateJetEvaluation l U‖ ≤ (l.map (fun e => 3*‖e‖)).prod*M := by
  induction l generalizing U with
  | nil =>
    simpa only [coordinateJetEvaluation_nil,List.map_nil,List.prod_nil,one_mul] using hU [] rfl
  | cons e l ih =>
    rw [coordinateJetEvaluation_cons,List.map_cons,List.prod_cons]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, ‖e‖*((l.map (fun d => 3*‖d‖)).prod*M) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs]
        have h := ih (fun w => U (i::w)) (fun w hw => hU (i::w) (by simp only [List.length_cons,hw]))
        exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le e i) h
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num <;> ring

theorem norm_finiteSpatialWeakWord_le
    {n : ℕ} (u : List Space → HilbertSpatialL2 E)
    (hu : HasSpatialWeakDerivativesTo n u) (l : List Space) (hl : l.length ≤ n) :
    ‖u l‖ ≤ (l.map (fun e => 3*‖e‖)).prod*spatialWordMaximum u l.length := by
  let U (w : List (Fin 3)) := u (w.map axis)
  let V (w : List Space) := coordinateJetEvaluation w U
  have hV : HasSpatialWeakDerivativesTo n V := by
    intro w e hw
    apply coordinateJetEvaluation_weakDerivative_of_length
    intro j hj i
    exact hu (j.map axis) (axis i) (by simpa only [List.length_map,hj] using hw)
  have he : u l = V l := hu.eq_of_base hV rfl l hl hl
  rw [he]
  refine norm_coordinateJetEvaluation_le_of_length l U ?_
  intro w hw
  have h := norm_weakWord_le_maximum u w.get
  rw [List.ofFn_get,hw] at h
  exact h

theorem finiteSpatialWeakWord_memLp_of_rep
    {n : ℕ} (u : List Space → HilbertSpatialL2 E)
    (hu : HasSpatialWeakDerivativesTo n u) (l : List Space) (hl : l.length ≤ n) {a : Space → E}
    (hRep : (u l : Space → E) =ᵐ[(volume : Measure Space)] a) :
    MemLp a 2 (volume : Measure Space) ∧
      lpNorm a 2 volume ≤ (l.map (fun e => 3*‖e‖)).prod*spatialWordMaximum u l.length := by
  have hMem := (Lp.memLp (u l)).ae_eq hRep
  refine ⟨hMem,?_⟩
  have hEq : ‖u l‖ = lpNorm a 2 volume := by
    rw [Lp.norm_def,eLpNorm_congr_ae hRep,toReal_eLpNorm hMem.1]
  rw [← hEq]
  exact norm_finiteSpatialWeakWord_le u hu l hl

open TimeSobolev

/-- A fixed number of lower coefficient derivatives is bounded on the
slab whenever the actual higher slices have uniformly bounded spatial
weak derivatives. -/
theorem finiteCoefficient_memLpTop_of_sliceWeakWords {T : ℝ} {n : ℕ} [MeasurableSpace E] [BorelSpace E]
    (a : List Space → ℝ × Space → E) (A : ℝ → List Space → HilbertSpatialL2 E) {M : ℝ}
    (hMeas : ∀ l, AEStronglyMeasurable (a l) ((timeMeasure T).prod (volume : Measure Space)))
    (hA : ∀ᵐ t ∂timeMeasure T,
      HasSpatialWeakDerivativesTo n (A t) ∧
      (∀ l : List Space, l.length ≤ n → (A t l : Space → E) =ᵐ[volume] fun x => a l (t,x)) ∧
      ∀ k ≤ n, spatialWordMaximum (A t) k ≤ M)
    (l : List Space) (hl : l.length+2 ≤ n) :
    MemLp (a l) ⊤ ((timeMeasure T).prod (volume : Measure Space)) := by
  obtain ⟨C,hC,hSup⟩ := exists_weakHilbert_wordEssSupBound (K := E)
  let d (w : List Space) := (w.map (fun e => 3*‖e‖)).prod
  let N := C*∑ i : Fin 3, (d l*M+2*(d (axis i::l)*M)+d (axis i::axis i::l)*M)
  have hd (w : List Space) : 0 ≤ d w := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    positivity
  have hSlice : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), ‖a l (t,x)‖ ≤ N := by
    filter_upwards [hA] with t ht
    have hBound (w : List Space) (hw : w.length ≤ n) : ‖A t w‖ ≤ d w*M :=
      (norm_finiteSpatialWeakWord_le (A t) ht.1 w hw).trans
        (mul_le_mul_of_nonneg_left (ht.2.2 w.length hw) (hd w))
    filter_upwards [(hSup (A t) n (fun w hw e => ht.1 w e hw) l hl).1,
      ht.2.1 l (by omega)] with x hn hx
    rw [← hx]
    refine hn.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hC.le)
    exact add_le_add (add_le_add (hBound _ (by omega))
      (mul_le_mul_of_nonneg_left (hBound _ (by simp only [List.length_cons]; omega)) (by norm_num)))
      (hBound _ (by simp only [List.length_cons]; omega))
  let g := (hMeas l).mk (a l)
  have hgMeas : Measurable g := (hMeas l).stronglyMeasurable_mk.measurable
  have hg : a l =ᵐ[((timeMeasure T).prod (volume : Measure Space))] g := (hMeas l).ae_eq_mk
  have hG : ∀ᵐ z ∂((timeMeasure T).prod (volume : Measure Space)), ‖g z‖ ≤ N := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hgMeas.norm measurable_const)).mpr
    filter_upwards [hSlice,Measure.ae_ae_of_ae_prod hg] with t ht he
    filter_upwards [ht,he] with x h hx
    rwa [← hx]
  exact memLp_top_of_bound (hMeas l) N (by
    filter_upwards [hG,hg] with z hz he
    rwa [he])

end ChaplyginBlowup
