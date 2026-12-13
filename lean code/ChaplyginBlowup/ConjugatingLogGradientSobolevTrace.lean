import ChaplyginBlowup.FixedContinuousSobolevMultiplier
import ChaplyginBlowup.SpatialMultiplierTraceProduct
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.ConjugatingWeightSpatialJets

/-! The actual fixed weight term has the original curvature-radius cost
in the spatial Sobolev norm at every closed time slice. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Newtonian TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 17000000 in
theorem exists_conjugatingLogGradient_component_sobolevTrace {T a R : ℝ}
    (hT : 0 ≤ T) (hR : 1 ≤ R) (i : Fin 3)
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t)) :
    ∃ W : List Space → Trace T (HilbertSpatialL2 K),
      (∀ n t, HasSpatialWeakDerivativesTo n (fun w => W w t)) ∧
      (∀ t : Icc (0:ℝ) T, (W [] t : Space → K) =ᵐ[volume]
        fun x => (conjugatingLogGradient a R x i) • U [] t x) ∧
      ∀ n, ‖spatialSobolevTraceSize W n‖ ≤
        (2:ℝ)^(2*n)*(|a| * R⁻¹*(2:ℝ)^((n+1)^2))*‖spatialSobolevTraceSize U n‖ := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let g := conjugatingLogGradient a R
  let C := ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ K)).comp
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let A (t : Icc (0:ℝ) T) (x : Space) := C (g x)
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hRp
  have hA (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (A t) := C.contDiff.comp hg
  obtain ⟨b,hb,hbUnit⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hRp
  have hW (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n A :=
    (HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent g hg
      (fun w _ => ⟨b w,hb w⟩)).map C (fun _ => hg)
  obtain ⟨W,hW₀,hWs⟩ := exists_spatialMultiplierTraceProduct_of_boundedWords hT A hA hW U hU
  refine ⟨W,hWs,hW₀,?_⟩
  intro n
  let B := |a| * R⁻¹*(2:ℝ)^((n+1)^2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hAxis (j : Fin 3) : ‖axis j‖ = 1 := by simp [axis]
  have hCap (w : List (Fin 3)) (hw : w.length ≤ n) (t : Icc (0:ℝ) T) (x : Space) :
      ‖orderedDerivative (w.map axis) (A t) x‖ ≤ B := by
    let v := orderedDerivative (w.map axis) g x
    have hMap : orderedDerivative (w.map axis) (A t) x = C v :=
      orderedDerivative_map isOpen_univ (w.map axis) C hg.contDiffOn (mem_univ x)
    have hCn : ‖C v‖ ≤ ‖v‖ := by
      apply opNorm_le_bound _ (norm_nonneg _)
      intro q
      change ‖v i • q‖ ≤ ‖v‖*‖q‖
      rw [norm_smul,Real.norm_eq_abs,← inner_axis]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [hAxis,mul_one] using abs_real_inner_le_norm v (axis i)
    rw [hMap]
    refine hCn.trans ((hb (w.map axis) x).trans ?_)
    have hUnit : ∀ d ∈ w.map axis, ‖d‖ ≤ 1 := by
      intro d hd
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
      simp only [hAxis,le_rfl]
    rw [hbUnit _ hUnit,List.length_map]
    have hInv : 0 ≤ R⁻¹ := inv_nonneg.mpr hRp.le
    have hP : R⁻¹^(w.length+1) ≤ R⁻¹ := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hInv (inv_le_one_of_one_le₀ hR)) hInv).trans_eq
        (mul_one _)
    have hExp : (2:ℝ)^((w.length+1)^2) ≤ (2:ℝ)^((n+1)^2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.succ_le_succ hw) _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP (abs_nonneg _)) hExp
      (by positivity) (by positivity)
  exact norm_spatialSobolevTraceSize_le_of_fixedMultiplier A hA (hW n) hB hCap U W (hU n) (hWs n) hW₀

end ChaplyginBlowup.Acoustic
