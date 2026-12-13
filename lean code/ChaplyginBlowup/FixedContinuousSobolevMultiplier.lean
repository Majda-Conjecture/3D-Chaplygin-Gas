import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.FiniteSpatialMultiplierTameNorm
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! Bounded coefficient derivatives suffice for a fixed-order product
estimate on the original continuous Sobolev traces. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 10500000 in
theorem norm_spatialSobolevTraceSize_le_of_fixedMultiplier
    {T C : ℝ} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (hJets : HasContinuousBoundedSpatialDerivativesTo n A)
    (hC : 0 ≤ C)
    (hCap : ∀ w : List (Fin 3), w.length ≤ n → ∀ t x, ‖orderedDerivative (w.map axis) (A t) x‖ ≤ C)
    (U W : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t))
    (hBase : ∀ t, ∀ᵐ x ∂(volume : Measure Space), W [] t x = A t x (U [] t x)) :
    ‖spatialSobolevTraceSize W n‖ ≤ (2:ℝ)^(2*n)*C*‖spatialSobolevTraceSize U n‖ := by
  obtain ⟨M,hM,hProd⟩ := exists_finite_spatialMultiplierTrace A hA hJets
  obtain ⟨V,hV,hV₀,hVeq⟩ := exists_trace_spatialJets_of_multiplierTrace A M hM hProd U hU
  let B := ‖spatialSobolevTraceSize U n‖
  have hOp (w : List (Fin 3)) (hw : w.length ≤ n) (t : Icc (0:ℝ) T) :
      ‖M (w.map axis) t‖ ≤ C := by
    have hSmooth := orderedDerivative_contDiffOn isOpen_univ (w.map axis) (hA t).contDiffOn
    have hBound : ∀ᵐ x ∂(volume : Measure Space), ‖orderedDerivative (w.map axis) (A t) x‖ ≤ C :=
      Eventually.of_forall (hCap w hw t)
    have hMem := memLp_top_of_bound (contDiffOn_univ.mp hSmooth).continuous.aestronglyMeasurable C hBound
    exact spatialMultiplier_norm_le_of_ae_action hMem (M (w.map axis) t)
      (hM _ (by simpa only [List.length_map] using hw) t) hC hBound
  have hEq (w : List (Fin 3)) (hw : w.length ≤ n) (t : Icc (0:ℝ) T) :
      W (w.map axis) t = V (w.map axis) t := by
    have hZero : W [] t = V [] t := by
      apply Lp.ext
      filter_upwards [hBase t,hV₀ t] with x hx hy
      exact hx.trans hy.symm
    have hLen : (w.map axis).length ≤ n := by simpa only [List.length_map] using hw
    exact (hW t).eq_of_base (hV t) hZero _ hLen hLen
  have hUWord (w : List (Fin 3)) (hw : w.length ≤ n) (t : Icc (0:ℝ) T) :
      ‖U (w.map axis) t‖ ≤ B :=
    ((U (w.map axis)).norm_coe_le_norm t).trans (by
      simpa only [List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize U hw w.get)
  have hBound (w : List (Fin 3)) (hw : w.length ≤ n) :
      ‖W (w.map axis)‖ ≤ (2:ℝ)^n*(C*B) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    rw [hEq w hw t,hVeq]
    have h := norm_orderedJetProduct_le_of_operatorBound (fun j => M (j.map axis) t)
      (fun j => U (j.map axis) t) w hC
      (fun j hj => hOp j (hj.trans hw) t) (fun j hj => hUWord j (hj.trans hw) t)
    have h' : ‖orderedJetProduct (fun j => M j t) (fun j => U j t) (w.map axis)‖ ≤ (2:ℝ)^w.length*(C*B) := by
      simpa only [orderedJetProduct,derivativePartitions_map,List.map_map,Function.comp_def] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw)
      (mul_nonneg hC (norm_nonneg _)))
  have h := spatialSobolevTraceSize_le_of_wordBounds n W (by positivity : 0 ≤ (2:ℝ)^n*(C*B))
    (fun k hk w => hBound (List.ofFn w) (by simpa only [List.length_ofFn] using hk))
  refine h.trans_eq ?_
  rw [show 2*n = n+n by omega,pow_add]
  ring

end ChaplyginBlowup.Acoustic
