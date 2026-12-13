import ChaplyginBlowup.ManuscriptOffShellBackgroundGrowth
import ChaplyginBlowup.NewtonOffShellCoefficientCost

/-! The two off-shell residual traces in the inverse also supply the
Newton high-order coefficient. Their common low physical size fixes the
power of the inverse budget before the trial. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newton

set_option maxHeartbeats 16500000 in
theorem exists_manuscriptOffShellNewtonTraces_with_order_budget (b dLow : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P →
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space)
        (V V₁ : List Space → Trace T EnergySpace),
      let z (t : Icc (0:ℝ) T) (x : Space) := soundPerturbation v c (t,x)
      (∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x) ∧ DifferentiableAt ℝ v (t,x)) →
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
      (∀ t, ContDiff ℝ ∞ (z t)) →
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => (soundResidual v c (t,x)).1)) →
      (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V₁ w t)) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] z t) →
      (∀ t, (V₁ [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0)) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (V w)) (V₁ w t) (Icc 0 T) t) →
      ‖spatialSobolevTraceSize V (b+1)‖ ≤ P^dLow → ‖spatialSobolevTraceSize V₁ b‖ ≤ P^dLow →
      ∃ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Γ w t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => E w t)) ∧
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume]
          fun x => relativeMassResidual (fun q => (c q)⁻¹) v (t,x)) ∧
        (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
          fun x => spatialOperatorEntries (velocityJacobian (momentumResidual (fun q => (c q)⁻¹) v) (t,x))) ∧
        ∀ n, b ≤ n → weightedInverseBackgroundSobolevNorm n V Γ E ≤
          C*P^((8+2*dLow)*(n+1)^2)*Real.exp (127*((n:ℝ)+1)^3)*
            (1+‖spatialSobolevTraceSize V (n+2)‖+‖spatialSobolevTraceSize V₁ (n+1)‖) := by
  obtain ⟨Cr,Cγ,Ce,hCr,hCγ,hCe,hTraces⟩ := exists_manuscriptOffShellBackground_from_physicalTraces
  let C := 1+7*Cγ*Cr+2*Ce*Cr
  have hC : 0 < C := by positivity
  refine ⟨C,hC,?_⟩
  intro T P hT hP c v V V₁ z hDiff hc hz hRes hRange hV hV₁ hV₀ hV₁₀ hVt hLow hRate
  obtain ⟨Γ,E,hΓ,hE,hΓ₀,hE₀,hHigh⟩ :=
    hTraces hT hP c v V V₁ hDiff hc hz hRes hRange hV hV₁ hV₀ hV₁₀ hVt
  refine ⟨Γ,E,hΓ,hE,hΓ₀,hE₀,?_⟩
  intro n hn
  have hP₁ : 1 ≤ P := (by norm_num : (1:ℝ) ≤ 2).trans hP
  let L := P^dLow
  have hL : 0 ≤ L := pow_nonneg (zero_le_one.trans hP₁) dLow
  have hGrowth := offShellBackgroundCoefficient_le hP₁ hL hCr.le hCγ.le hCe.le dLow n le_rfl
  dsimp only at hGrowth
  have hShift : ((n+1:ℕ):ℝ)+1 = (n:ℝ)+2 := by push_cast; ring
  rw [← hShift] at hGrowth
  exact (hHigh hb hn hL hLow hRate).trans
    (mul_le_mul_of_nonneg_right hGrowth (by positivity))

end ChaplyginBlowup.Acoustic
