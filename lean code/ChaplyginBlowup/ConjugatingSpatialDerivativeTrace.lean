import ChaplyginBlowup.ConjugatingLogGradientSobolevTrace
import ChaplyginBlowup.SoundConservativeSpatialTraceRate
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! The weighted first spatial derivative is the original derivative
minus the exact logarithmic weight gradient. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 17000000 in
theorem exists_conjugatingSpatialDerivativeTrace {T a R : ℝ} (hT : 0 ≤ T) (hR : 1 ≤ R)
    (i : Fin 3) (U : List Space → Trace T EnergySpace)
    (u : Icc (0:ℝ) T → Space → AcousticFibre) (hu : ∀ t, ContDiff ℝ ∞ (u t))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t))
    (hU₀ : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t) :
    ∃ W : List Space → Trace T EnergySpace,
      (∀ n t, HasSpatialWeakDerivativesTo n (fun w => W w t)) ∧
      (∀ t : Icc (0:ℝ) T, (W [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => fderiv ℝ (u t) x (axis i)-(conjugatingLogGradient a R x i) • u t x) ∧
      ∀ n, ‖spatialSobolevTraceSize W n‖ ≤
        (2:ℝ)^n*(1+(2:ℝ)^(2*n)*(|a| * R⁻¹*(2:ℝ)^((n+1)^2)))*
          ‖spatialSobolevTraceSize U (n+1)‖ := by
  obtain ⟨G,hG,hG₀,hGN⟩ := exists_conjugatingLogGradient_component_sobolevTrace (a := a) hT hR i U hU
  let W (w : List Space) := U (w++[axis i])-G w
  have hW (n : ℕ) (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo n (fun w => W w t) := by
    intro w e hw
    have hLen : (w++[axis i]).length < n+1 := by
      simp only [List.length_append,List.length_singleton]
      omega
    exact (hU (n+1) t (w++[axis i]) e hLen).sub (hG n t w e hw)
  refine ⟨W,hW,?_,?_⟩
  · intro t
    have hD : (U [axis i] t : Space → AcousticFibre) =ᵐ[volume] fun x => fderiv ℝ (u t) x (axis i) :=
      (hU 1 t).ae_eq_orderedDerivative_of_smoothBase (hu t) (hU₀ t) [axis i] (by simp)
    filter_upwards [hD,hG₀ t,hU₀ t,Lp.coeFn_sub (U [axis i] t) (G [] t)] with x hdx hg hx hSub
    change (U [axis i] t-G [] t) x = _
    rw [show (U [axis i] t-G [] t) x = U [axis i] t x-G [] t x from hSub,hdx,hg,hx]
  · intro n
    let D := (2:ℝ)^(2*n)*(|a| * R⁻¹*(2:ℝ)^((n+1)^2))
    let M := ‖spatialSobolevTraceSize U (n+1)‖
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hGhigh : ‖spatialSobolevTraceSize G n‖ ≤ D*M :=
      (hGN n).trans (mul_le_mul_of_nonneg_left
        (norm_spatialSobolevTraceSize_monotone U (Nat.le_succ n)) hD)
    have hWord (k : ℕ) (hk : k ≤ n) (J : Fin k → Fin 3) :
        ‖W ((List.ofFn J).map axis)‖ ≤ M+D*M := by
      let l := List.ofFn J++[i]
      have hl : l.length ≤ n+1 := by
        simp only [l,List.length_append,List.length_ofFn,List.length_singleton]
        omega
      have hA : ‖U (((List.ofFn J).map axis)++[axis i])‖ ≤ M := by
        simpa only [List.ofFn_get,l,List.map_append,List.map_cons,List.map_nil] using
          norm_coordinate_traceWord_le_sobolevTraceSize U hl l.get
      have hB : ‖G ((List.ofFn J).map axis)‖ ≤ D*M :=
        (norm_coordinate_traceWord_le_sobolevTraceSize G hk J).trans hGhigh
      exact (norm_sub_le _ _).trans (add_le_add hA hB)
    have hBound := spatialSobolevTraceSize_le_of_wordBounds n W (by positivity : 0 ≤ M+D*M) hWord
    refine hBound.trans_eq ?_
    change (2:ℝ)^n*(M+D*M) = (2:ℝ)^n*(1+D)*M
    ring

end ChaplyginBlowup.Acoustic
