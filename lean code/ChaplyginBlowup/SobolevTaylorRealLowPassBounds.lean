import ChaplyginBlowup.SobolevTaylorRealLowPass
import ChaplyginBlowup.SobolevTaylorLowPassDerivatives
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! The same scale controls both low-passes in each real Taylor segment. -/

noncomputable section

open MeasureTheory LineDeriv Finset
open scoped ContDiff SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

private def cutoffDerivativeSum (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ w : Fin i → Fin 3,
    ∫ y : Space, ‖(∂^{axis ∘ w} taylorKernel) y‖

private theorem cutoffDerivativeSum_nonneg (n : ℕ) : 0 ≤ cutoffDerivativeSum n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

private theorem norm_taylorLowPassℝ_word_le {B : ℝ} (j i : ℕ) (w : Fin i → Fin 3)
    (f : 𝓢(Space,ℝ)) (hf : ∀ x, ‖f x‖ ≤ B) (x : Space) :
    ‖orderedDerivative (List.ofFn (axis ∘ w)) (taylorLowPassℝ j f) x‖ ≤
      ((2:ℝ)^j)^i*(∫ y : Space, ‖(∂^{axis ∘ w} taylorKernel) y‖)*B := by
  let complexInput := f.postcompCLM Complex.ofRealCLM
  let smoothed := taylorLowPass j complexInput
  have hword : orderedDerivative (List.ofFn (axis ∘ w)) (taylorLowPassℝ j f) x =
      ((∂^{axis ∘ w} smoothed) x).re := by
    rw [← iteratedFDeriv_apply_directionWord i (axis ∘ w) ((taylorLowPassℝ j f).smooth ⊤) x]
    change iteratedFDeriv ℝ i (Complex.reCLM ∘ smoothed) x (axis ∘ w) = _
    rw [Complex.reCLM.iteratedFDeriv_comp_left (smoothed.contDiffAt (i:ℕ∞)) le_rfl]
    change (iteratedFDeriv ℝ i smoothed x (axis ∘ w)).re = _
    rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  rw [hword,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_lineDeriv_taylorLowPass_le (axis ∘ w) j
    complexInput (fun y => by simpa [complexInput,SchwartzMap.postcompCLM_apply] using hf y) x)

theorem exists_taylorLowPassℝ_segment_spatial_bounds (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j (f : 𝓢(Space,ℝ)), (∀ x, ‖f x‖ ≤ B) →
      ∀ x i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (taylorLowPassℝ j f) x‖ ≤ (D*(2:ℝ)^j)^i ∧
      ‖iteratedFDeriv ℝ i (taylorLowPassℝ (j+1) f) x‖ ≤ (D*(2:ℝ)^j)^i := by
  let K := cutoffDerivativeSum n
  let A := 1+K*B
  have hK : 0 ≤ K := cutoffDerivativeSum_nonneg n
  have hA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg hK hB)
  have bound (j : ℕ) (f : 𝓢(Space,ℝ)) (hf : ∀ x, ‖f x‖ ≤ B)
      (x : Space) (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i (taylorLowPassℝ j f) x‖ ≤ (A*(2:ℝ)^j)^i := by
    let M (w : Fin i → Fin 3) : ℝ := ∫ y : Space, ‖(∂^{axis ∘ w} taylorKernel) y‖
    have hSum : ∑ w, M w ≤ K := by
      apply single_le_sum (f := fun k => ∑ w : Fin k → Fin 3,
        ∫ y : Space, ‖(∂^{axis ∘ w} taylorKernel) y‖)
      · exact fun _ _ => sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
      · exact mem_range.mpr (Nat.lt_succ_of_le hin)
    have hScale : 0 ≤ ((2:ℝ)^j)^i := by positivity
    calc
      _ ≤ ∑ w : Fin i → Fin 3, ‖orderedDerivative ((List.ofFn w).map axis) (taylorLowPassℝ j f) x‖ :=
        norm_iteratedFDeriv_le_sum_coordinateWord i ((taylorLowPassℝ j f).smooth ⊤) x
      _ ≤ ∑ w : Fin i → Fin 3, ((2:ℝ)^j)^i*M w*B := by
        refine sum_le_sum fun w _ => ?_
        simpa only [List.map_ofFn,M] using norm_taylorLowPassℝ_word_le j i w f hf x
      _ = ((2:ℝ)^j)^i*((∑ w, M w)*B) := by rw [← sum_mul, ← mul_sum]; ring
      _ ≤ ((2:ℝ)^j)^i*(K*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSum hB) hScale
      _ ≤ ((2:ℝ)^j)^i*A^i := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hA (by omega))) hScale
      _ = (A*(2:ℝ)^j)^i := by rw [mul_pow,mul_comm]
  refine ⟨2*A, by linarith only [hA], fun j f hf x i hi hin => ⟨?_,?_⟩⟩
  · refine (bound j f hf x i hi hin).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)
  · have hScale : A*(2:ℝ)^(j+1) = (2*A)*(2:ℝ)^j := by rw [pow_succ]; ring
    exact (bound (j+1) f hf x i hi hin).trans_eq (congrArg (fun u : ℝ => u^i) hScale)

end ChaplyginBlowup.Sobolev
