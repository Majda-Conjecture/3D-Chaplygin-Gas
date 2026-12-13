import ChaplyginBlowup.ProductL2Slices
import ChaplyginBlowup.L2OperatorFieldLimits
import ChaplyginBlowup.SobolevTrajectory
import ChaplyginBlowup.TimeSobolevSpace
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The scalar coefficient in a Bessel source acts on the space-first
L² time space. The spatial multiplier of each slice is the one used
in the distribution identity. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

set_option maxHeartbeats 4200000 in
theorem exists_complexSlabMultiplier {T K : ℝ} (hK : 0 ≤ K)
    (a : ℝ × Space → ℂ)
    (ha : AEStronglyMeasurable a ((timeMeasure T).prod (volume : Measure Space)))
    (hA : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖a z‖ ≤ K)
    (hSlice : ∀ t : ℝ, MemLp (fun x => a (t,x)) ⊤ (volume : Measure Space)) :
    ∃ M : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2, ‖M‖ ≤ K ∧
      ∀ U : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T,
        M U t = ((hSlice t).toLp (fun x => a (t,x))) • U t := by
  let τ := timeMeasure T
  let ν : Measure Space := volume
  let P := ContinuousLinearMap.mul ℝ ℂ
  let A (z : ℝ × Space) := P (a z)
  have hM : AEStronglyMeasurable A (τ.prod ν) := P.continuous.comp_aestronglyMeasurable ha
  have hB : ∀ᵐ z ∂τ.prod ν, ‖A z‖ ≤ K := hA.mono fun z hz =>
    (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (a z)).trans hz
  let h := memLp_top_of_bound hM K hB
  let F := boundedL2Multiplier h
  let S : JointL2 ℂ τ ν ≃ₗᵢ[ℝ] TimeL2 T SpatialL2 := productL2Slices
  let M := S.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (F.comp S.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hMap (U : TimeL2 T SpatialL2) : M U = S (F (S.symm U)) := rfl
  have hF : ‖F‖ ≤ K := boundedL2Multiplier_norm_le h hK hB
  refine ⟨M,opNorm_le_bound M hK ?_,?_⟩
  · intro U
    rw [hMap,S.norm_map,← S.symm.norm_map U]
    exact F.le_of_opNorm_le hF (S.symm U)
  · intro U
    let U' := S.symm U
    have h₁ : ∀ᵐ t ∂τ, ∀ᵐ x ∂ν, M U t x = F U' (t,x) := by
      rw [hMap]
      exact productL2Slices_ae (F U')
    have h₂ := Measure.ae_ae_eq_curry_of_prod (boundedL2Multiplier_ae h U')
    have h₃ : ∀ᵐ t ∂τ, ∀ᵐ x ∂ν, U t x = U' (t,x) := by
      have hS := productL2Slices_ae U'
      change ∀ᵐ t ∂τ, ∀ᵐ x ∂ν, S U' t x = U' (t,x) at hS
      rw [show S U' = U from S.apply_symm_apply U] at hS
      exact hS
    filter_upwards [h₁,h₂,h₃] with t hb₁ hb₂ hb₃
    apply Lp.ext
    let c := (hSlice t).toLp (fun x => a (t,x))
    filter_upwards [hb₁,hb₂,hb₃,(hSlice t).coeFn_toLp,Lp.coeFn_lpSMul (r := 2) c (U t)]
      with x hx₁ hx₂ hx₃ hx₄ hx₅
    change F U' (t,x) = A (t,x) (U' (t,x)) at hx₂
    change c x = a (t,x) at hx₄
    change M U t x = (c • U t : SpatialL2) x
    rw [hx₁,hx₂,← hx₃,hx₅]
    change a (t,x)*U t x = c x*U t x
    rw [hx₄]

set_option maxHeartbeats 900000 in
theorem memLp_slice_complexMultiplier {T K : ℝ} (hK : 0 ≤ K)
    (a : ℝ × Space → ℂ)
    (ha : AEStronglyMeasurable a ((timeMeasure T).prod (volume : Measure Space)))
    (hA : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖a z‖ ≤ K)
    (hSlice : ∀ t : ℝ, MemLp (fun x => a (t,x)) ⊤ (volume : Measure Space))
    {U : ℝ → SpatialL2} (hU : MemLp U 2 (timeMeasure T)) :
    let V (t : ℝ) := ((hSlice t).toLp (fun x => a (t,x))) • U t
    MemLp V 2 (timeMeasure T) ∧ lpNorm V 2 (timeMeasure T) ≤ K*lpNorm U 2 (timeMeasure T) := by
  intro V
  obtain ⟨M,hM,hRep⟩ := exists_complexSlabMultiplier hK a ha hA hSlice
  let U' := hU.toLp U
  have hV : (M U' : ℝ → SpatialL2) =ᵐ[timeMeasure T] V := by
    filter_upwards [hRep U',hU.coeFn_toLp] with t ht hUₜ
    change U' t = U t at hUₜ
    rw [ht,hUₜ]
  have hVmem : MemLp V 2 (timeMeasure T) := (Lp.memLp (M U')).ae_eq hV
  have hVnorm := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) hV
  have hVN : lpNorm V 2 (timeMeasure T) = ‖M U'‖ := by
    exact (toReal_eLpNorm hVmem.aestronglyMeasurable).symm.trans
      ((congrArg ENNReal.toReal hVnorm.symm).trans (Lp.norm_def (M U')).symm)
  have hUN : lpNorm U 2 (timeMeasure T) = ‖U'‖ := by
    exact (toReal_eLpNorm hU.aestronglyMeasurable).symm.trans (Lp.norm_toLp U hU).symm
  refine ⟨hVmem,?_⟩
  rw [hVN,hUN]
  exact M.le_of_opNorm_le hM U'

end ChaplyginBlowup.Sobolev
