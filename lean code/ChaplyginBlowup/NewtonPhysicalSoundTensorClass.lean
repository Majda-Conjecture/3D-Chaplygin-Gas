import ChaplyginBlowup.WeightedPhysicalSobolevFlowInput
import ChaplyginBlowup.NewtonPhysicalDerivativeClass
import ChaplyginBlowup.ManuscriptFourierNorm

/-! The same physical sound time jets belong to the manuscript's weighted
derivative class in both the spatial integral and pointwise norms. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev Newton

theorem exists_physicalSoundTensorClass_of_Newton_order_bounds {D B : ℝ}
    (hD : 0 < D) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T freq G M a R : ℝ},
      1 ≤ freq → 1 ≤ G → Real.log freq ≤ G → 0 ≤ M → M ≤ 2*Real.exp (B*G) →
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      ∀ (U : Fin 3 → List Space → Trace T EnergySpace)
        (z : Fin 3 → Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ i n t, HasSpatialWeakDerivativesTo n (fun l => U i l t)) →
      (∀ i t, ContDiff ℝ ∞ (z i t)) →
      (∀ i t, (U i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • z i t x) →
      let A (m : ℕ) := freq^(m+4)*(M*DerivativeWeight.weight m ((3/2:ℝ)*G) freq)
      (∀ i m, angularFourierFactor*‖spatialSobolevTraceSize (U i) m‖ ≤ A m) →
      (∀ i m (w : List (Fin 3)), w.length ≤ m → ∀ (t : Icc (0:ℝ) T) x,
        conjugatingWeight a R x*‖orderedDerivative (w.map axis) (z i t) x‖ ≤
          (2:ℝ)^(m+4*(m+1)^3)*(D*A m)) →
      ∃ H K J : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ J ∧ Real.log H+Real.log K+J ≤ C*G ∧
        ∀ i m (t : Icc (0:ℝ) T),
        let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
        let F := iteratedFDeriv ℝ m (z i t)
        let L := H*K^m*((m.factorial:ℝ)^2)*Real.exp (J*(m:ℝ)^16)
        MemLp F 2 μ ∧ lpNorm F 2 μ ≤ L ∧ ∀ x, conjugatingWeight a R x*‖F x‖ ≤ L := by
  let D₀ := max D angularFourierFactor⁻¹
  have hD₀ : 0 < D₀ := hD.trans_le (le_max_left _ _)
  obtain ⟨C₀,hC₀,hClass⟩ := exists_physicalDerivativeClass_of_Newton_order_weights hD₀ hB
  let C := C₀+Real.log 3
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hC : 0 < C := add_pos_of_pos_of_nonneg hC₀ hlog
  refine ⟨C,hC,?_⟩
  intro T freq G M a R hF hG hFreqLog hM hMUp ha hUpper hR U z hU hZ hZRep A hL2 hPoint
  obtain ⟨H,K,J,hH,hK,hJ,hCost,hMNorm⟩ := hClass hF hG hFreqLog hM hMUp
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hCost' : Real.log H+Real.log (3*K)+J ≤ C*G := by
    rw [Real.log_mul (by norm_num) hK₀.ne',show C*G = C₀*G+Real.log 3*G by dsimp only [C]; ring]
    linarith only [hCost,le_mul_of_one_le_right hlog hG]
  refine ⟨H,3*K,J,hH,(by nlinarith only [hK]),hJ,hCost',?_⟩
  intro i m t μ F L
  let K₂ := (2:ℝ)^(m+4*(m+1)^3)
  let V := H*K^m*((m.factorial:ℝ)^2)*Real.exp (J*(m:ℝ)^16)
  have hV : K₂*(D₀*A m) ≤ V := hMNorm m
  have hA : 0 ≤ A m := by dsimp only [A,DerivativeWeight.weight]; positivity
  have hL : (3:ℝ)^m*V = L := by dsimp only [V,L]; rw [mul_pow]; ring
  obtain ⟨hMem,hBnd⟩ := weightedPhysicalJetBounds_of_sobolevTrace ha hUpper hR (U i) (hU i)
    (z i) (fun t => (hZ i t).continuous) (hZRep i) m t
  have hTrace : ‖spatialSobolevTraceSize (U i) m‖ ≤ D₀*A m := calc
    _ ≤ A m/angularFourierFactor :=
      (le_div_iff₀ angularFourierFactor_pos).mpr (by simpa only [mul_comm] using hL2 i m)
    _ ≤ _ := by
      rw [div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA
  have hLp : lpNorm F 2 μ ≤ L := calc
    _ ≤ (3:ℝ)^m*(K₂*‖spatialSobolevTraceSize (U i) m‖) := hBnd
    _ ≤ (3:ℝ)^m*V := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hTrace (by positivity)).trans hV) (by positivity)
    _ = _ := hL
  refine ⟨hMem,hLp,?_⟩
  intro x
  let χ := conjugatingWeight a R x
  have hχ : 0 ≤ χ := (conjugatingWeight_pos a R x).le
  have hw (w : Fin m → Fin 3) :
      χ*‖orderedDerivative ((List.ofFn w).map axis) (z i t) x‖ ≤ V :=
    (hPoint i m (List.ofFn w) (by simp) t x).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) (by positivity)).trans hV)
  calc
    _ ≤ χ*(∑ w : Fin m → Fin 3, ‖orderedDerivative ((List.ofFn w).map axis) (z i t) x‖) :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_sum_coordinateWord m (hZ i t) x) hχ
    _ ≤ (3:ℝ)^m*V := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun w _ => hw w).trans_eq ?_
      simp
    _ = _ := hL

end ChaplyginBlowup.Acoustic
