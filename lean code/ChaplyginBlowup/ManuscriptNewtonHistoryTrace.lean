import ChaplyginBlowup.ConjugatingWeightReciprocalTrace
import ChaplyginBlowup.SpatialSobolevTraceBounds

/-! Add the true correction to the prepared increment on the previous
time interval. Both terms are read in the same unweighted Sobolev norm. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 13000000 in
theorem exists_manuscriptNewtonHistoryTrace_of_weighted_correction
    {S T a R : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) (ha : 0 ≤ a)
    (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (old : Icc (0:ℝ) S → Space → AcousticFibre)
    (approx updated : Icc (0:ℝ) T → Space → AcousticFibre)
    (A : List Space → Trace S EnergySpace) (U : List Space → Trace T EnergySpace)
    (hA : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => A l t))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    let j (t : Icc (0:ℝ) S) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
    (∀ t, (A [] t : Space → AcousticFibre) =ᵐ[volume] fun x => approx (j t) x-old t x) →
    (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (updated t x-approx t x)) →
    ∃ V : List Space → Trace S EnergySpace,
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x => updated (j t) x-old t x) ∧
      ∀ m, ‖spatialSobolevTraceSize V m‖ ≤
        (2:ℝ)^m*(‖spatialSobolevTraceSize A m‖+
          ((2:ℝ)^(2*m)*(2:ℝ)^(4*(m+1)^3))*‖spatialSobolevTraceSize U m‖) := by
  intro j hA₀ hU₀
  obtain ⟨W,hW,hW₀,hNorm⟩ :=
    exists_conjugatingWeight_reciprocal_sobolevTrace (hS.trans hST) ha ha' hR U hU
  let I := Icc (0:ℝ) S
  let J := Icc (0:ℝ) T
  let inc : C(I,J) := ⟨j,continuous_subtype_val.subtype_mk fun t : I => ⟨t.2.1,t.2.2.trans hST⟩⟩
  let P (l : List Space) := (W l).comp inc
  let V (l : List Space) := A l+P l
  have hP (l : List Space) (t : I) : P l t = W l (j t) := rfl
  have hWeak (n : ℕ) (t : I) : HasSpatialWeakDerivativesTo n (fun l => V l t) := by
    intro l e hl
    exact (hA n t l e hl).add (hW n (j t) l e hl)
  have hPhys (t : I) : (P [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => updated (j t) x-approx (j t) x := by
    rw [hP]
    filter_upwards [hW₀ (j t),hU₀ (j t)] with x hUno hWeighted
    rw [hUno,hWeighted,smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul]
  have hRep (t : I) : (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x => updated (j t) x-old t x := by
    filter_upwards [hA₀ t,hPhys t,Lp.coeFn_add (A [] t) (P [] t)] with x hApprox hCorr hAdd
    change (A [] t+P [] t) x = updated (j t) x-old t x
    rw [hAdd,Pi.add_apply,hApprox,hCorr]
    abel
  have hRestrict (m : ℕ) : ‖spatialSobolevTraceSize P m‖ ≤ ‖spatialSobolevTraceSize W m‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖spatialSobolevTraceSize W m (j t)‖ ≤ ‖spatialSobolevTraceSize W m‖
    exact (spatialSobolevTraceSize W m).norm_coe_le_norm (j t)
  refine ⟨V,hWeak,hRep,?_⟩
  intro m
  have hAdd : ‖spatialSobolevTraceSize V m‖ ≤
      (2:ℝ)^m*(‖spatialSobolevTraceSize A m‖+‖spatialSobolevTraceSize P m‖) := by
    simpa only [V,Finset.sum_singleton] using norm_spatialSobolevTraceSize_add_finsetSum_le
      m ({()} : Finset Unit) A (fun _ => P)
  exact hAdd.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((hRestrict m).trans (hNorm m))) (by positivity))

/-- Read both physical components of the history increment, preserving
the norm and the previous interval used for their sum. -/
theorem exists_soundHistory_componentTraces {T : ℝ}
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (d : Icc (0:ℝ) T → Space → AcousticFibre)
    (hRep : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] d t) :
    ∃ C : List Space → Trace T (HilbertSpatialL2 ℝ),
      ∃ V : List Space → Trace T (HilbertSpatialL2 Space),
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => C l t)) ∧
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ t, (C [] t : Space → ℝ) =ᵐ[volume] fun x => (d t x).fst) ∧
      (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => (d t x).snd) ∧
      ∀ m, ‖spatialSobolevTraceSize C m‖+‖spatialSobolevTraceSize V m‖ ≤
        (2:ℝ)^(m+1)*‖spatialSobolevTraceSize U m‖ := by
  let A := WithLp.fstL 2 ℝ ℝ Space
  let B := WithLp.sndL 2 ℝ ℝ Space
  let L₀ : EnergySpace →L[ℝ] HilbertSpatialL2 ℝ := A.compLpL (μ := volume) 2
  let L₁ : EnergySpace →L[ℝ] HilbertSpatialL2 Space := B.compLpL (μ := volume) 2
  let C (l : List Space) := L₀.compLeftContinuous ℝ (Icc 0 T) (U l)
  let V (l : List Space) := L₁.compLeftContinuous ℝ (Icc 0 T) (U l)
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) z
  have hB : ‖B‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) z
  have hC (t : Icc (0:ℝ) T) : (C [] t : Space → ℝ) =ᵐ[volume] fun x => (d t x).fst := by
    filter_upwards [A.coeFn_compLpL (U [] t),hRep t] with x hx hd
    change (L₀ (U [] t)) x = _
    exact hx.trans (congrArg A hd)
  have hV (t : Icc (0:ℝ) T) : (V [] t : Space → Space) =ᵐ[volume] fun x => (d t x).snd := by
    filter_upwards [B.coeFn_compLpL (U [] t),hRep t] with x hx hd
    change (L₁ (U [] t)) x = _
    exact hx.trans (congrArg B hd)
  refine ⟨C,V,fun n t l e hl => (hU n t l e hl).compLpL A,
    fun n t l e hl => (hU n t l e hl).compLpL B,hC,hV,?_⟩
  intro m
  let M := ‖spatialSobolevTraceSize U m‖
  have hCₘ : ‖spatialSobolevTraceSize C m‖ ≤ (2:ℝ)^m*M := by
    refine (norm_spatialSobolevTraceSize_map_le m L₀ U).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (A.norm_compLpL_le.trans hA) (norm_nonneg _)).trans_eq (one_mul _))
      (by positivity)
  have hVₘ : ‖spatialSobolevTraceSize V m‖ ≤ (2:ℝ)^m*M := by
    refine (norm_spatialSobolevTraceSize_map_le m L₁ U).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (B.norm_compLpL_le.trans hB) (norm_nonneg _)).trans_eq (one_mul _))
      (by positivity)
  exact (add_le_add hCₘ hVₘ).trans_eq (by rw [pow_succ]; change _ = _*M; ring)

end ChaplyginBlowup.Acoustic
