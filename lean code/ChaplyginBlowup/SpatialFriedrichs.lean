import ChaplyginBlowup.SpatialFriedrichsBound
import ChaplyginBlowup.SpatialTestDerivative

/-! The actual spatial Friedrichs error, with no derivative of the input field. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology RealInnerProductSpace Distributions

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 2600000 in
/-- The distributional commutator tends to zero strongly for every true
L² input. This is the limit needed for the undifferentiated weak solution. -/
theorem tendsto_spatialFriedrichsError_zero {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hA1 : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hAD : ∀ x, ‖fderiv ℝ A x‖ ≤ D) (e : Space) (u : L²) :
    Tendsto (fun n => spatialFriedrichsError n e (spatialCoefficientL2 hA)
      (spatialCoefficientL2 (memLp_spatialCoefficientDerivative hA1 hAD e)) u) atTop (𝓝 0) := by
  let M := spatialCoefficientL2 hA
  let Me := spatialCoefficientL2 (memLp_spatialCoefficientDerivative hA1 hAD e)
  let E (n : ℕ) := spatialFriedrichsError n e M Me
  obtain ⟨C,hC,hBound⟩ := exists_spatialFriedrichsError_bound (K := K) e
  let B := C * D
  have hB : 0 ≤ B := mul_nonneg hC hD
  have hEB (n : ℕ) : ‖E n‖ ≤ B := hBound A hA hA1 D hD hAD n
  have hSmooth (φ : SpatialTest K) : Tendsto (fun n => E n (spatialTestL2 φ)) atTop (𝓝 0) := by
    let x := spatialTestL2 φ
    let y := spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)
    have hx : IsSpatialWeakDerivative e x y := spatialTestL2_hasWeakDerivative e φ
    have hy : IsSpatialWeakDerivative e (M x) (M y + Me x) := hx.coefficient hA hA1 hD hAD
    have hEq (n : ℕ) : E n x = spatialMollifier n (M y) - M (spatialMollifier n y) := by
      change spatialMollifierDerivative n e (M x) - M (spatialMollifierDerivative n e x) -
        spatialMollifier n (Me x) = _
      rw [spatialMollifierDerivative_eq_of_weakDerivative n hx,
        spatialMollifierDerivative_eq_of_weakDerivative n hy,map_add]
      abel
    change Tendsto (fun n => E n x) atTop (𝓝 0)
    simp only [hEq]
    simpa only [sub_self,Function.comp_def] using (spatialMollifier_tendsto (M y)).sub
      ((M.continuous.tendsto y).comp (spatialMollifier_tendsto y))
  change Tendsto (fun n => E n u) atTop (𝓝 0)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hBp : 0 < 2*(B+1) := by positivity
  obtain ⟨_,⟨φ,rfl⟩,hφ⟩ := Metric.mem_closure_iff.mp (denseRange_spatialTestL2 (K := K) u)
    (ε/(2*(B+1))) (div_pos hε hBp)
  let x := spatialTestL2 φ
  have hxsmall : B * ‖u-x‖ < ε/2 := by
    rw [dist_eq_norm] at hφ
    have h := (lt_div_iff₀ hBp).mp hφ
    change ‖u-x‖ * (2*(B+1)) < ε at h
    nlinarith only [h,norm_nonneg (u-x)]
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hSmooth φ) (ε/2) (half_pos hε)
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_zero_right]
  have hRest : ‖E n (u-x)‖ ≤ B * ‖u-x‖ := (E n).le_of_opNorm_le (hEB n) _
  have hSmooth' := hN n hn
  rw [dist_zero_right] at hSmooth'
  have he : E n u = E n (u-x) + E n x := by rw [map_sub,sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith only [hRest,hxsmall,hSmooth'])

/-- The differentiated flux commutator has the exact spatial weak derivative
and converges strongly without requiring a derivative of the input. -/
theorem spatialMollificationError_weakDerivative_and_tendsto_zero {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hA₁ : ContDiff ℝ 1 A)
    {D : ℝ} (hD : 0 ≤ D) (hAD : ∀ x, ‖fderiv ℝ A x‖ ≤ D) (e : Space) (u : L²) :
    let M := spatialCoefficientL2 hA
    let Me := spatialCoefficientL2 (memLp_spatialCoefficientDerivative hA₁ hAD e)
    let J (n : ℕ) := spatialMollifier (K := K) n
    let Jd (n : ℕ) := spatialMollifierDerivative (K := K) n e
    let W (n : ℕ) := Jd n (M u) - M (Jd n u) - Me (J n u)
    (∀ n, IsSpatialWeakDerivative e (J n (M u) - M (J n u)) (W n)) ∧
    Tendsto W atTop (𝓝 0) := by
  intro M Me J Jd W
  constructor
  · intro n
    have hLeft := spatialMollifier_hasWeakDerivative n e (M u)
    have hRight := (spatialMollifier_hasWeakDerivative n e u).coefficient hA hA₁ hD hAD
    have h := hLeft.sub hRight
    change IsSpatialWeakDerivative e (J n (M u) - M (J n u))
      (Jd n (M u) - (M (Jd n u) + Me (J n u))) at h
    simpa only [W,sub_add_eq_sub_sub] using h
  · have hF : Tendsto (fun n => spatialFriedrichsError n e M Me u) atTop (𝓝 0) :=
      tendsto_spatialFriedrichsError_zero hA hA₁ hD hAD e u
    have hR : Tendsto (fun n => J n (Me u) - Me (J n u)) atTop (𝓝 0) := by
      simpa only [sub_self,Function.comp_def] using
        (spatialMollifier_tendsto (Me u)).sub ((Me.continuous.tendsto u).comp (spatialMollifier_tendsto u))
    have hW (n : ℕ) : spatialFriedrichsError n e M Me u + (J n (Me u) - Me (J n u)) = W n := by
      change Jd n (M u) - M (Jd n u) - J n (Me u) + (J n (Me u) - Me (J n u)) =
        Jd n (M u) - M (Jd n u) - Me (J n u)
      abel
    simpa only [hW,zero_add] using hF.add hR

end ChaplyginBlowup
