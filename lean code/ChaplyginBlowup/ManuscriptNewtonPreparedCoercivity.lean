import ChaplyginBlowup.ManuscriptNewtonCoercivityVariation

/-! Keep the signed feedback margin after reserving the mass increment.
The inverse uses the same mass integral and signed curvature of the trial. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

/-- The scalar condition used by the trial argument. The limit on the
mass budget also gives the uniform exponential cap needed by the radius. -/
theorem manuscriptNewtonTrial_mass_and_curvature_margins {T M Q m κ : ℝ}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hm : 0 ≤ m) (hm₂ : m ≤ 1/2)
    (hM : M ≤ m) (hNorm : Q*T^2/Real.pi^2 ≤ (1-κ)*(1-m)) :
    Real.exp M ≤ 2 ∧ (T/Real.pi)*Real.exp (M/2) ≤ T ∧
      κ ≤ 1-(Q*T^2/Real.pi^2)*Real.exp M := by
  have hm₁ : 0 < 1-m := by linarith only [hm₂]
  have hLo : 1-m ≤ (Real.exp m)⁻¹ := by
    rw [← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-m)]
  have hInv : Real.exp m ≤ (1-m)⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hm₁ hLo
  have hInv₂ : (1-m)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ hm₁).mpr (by linarith only [hm₂])
  have hBound : Real.exp M ≤ (1-m)⁻¹ := (Real.exp_le_exp.mpr hM).trans hInv
  have hHalf : Real.exp (M/2) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith only [hM,hm])).trans (hInv.trans hInv₂)
  have hPoincare : (T/Real.pi)*Real.exp (M/2) ≤ T := by
    calc
      _ ≤ (T/Real.pi)*Real.pi := mul_le_mul_of_nonneg_left
        (hHalf.trans (by linarith only [Real.pi_gt_three])) (div_nonneg hT Real.pi_pos.le)
      _ = T := div_mul_cancel₀ T Real.pi_ne_zero
  have hProd : (Q*T^2/Real.pi^2)*Real.exp M ≤ 1-κ := by
    have hQ' : 0 ≤ Q*T^2/Real.pi^2 := by positivity
    calc
      _ ≤ ((1-κ)*(1-m))*(1-m)⁻¹ :=
        mul_le_mul hNorm hBound (Real.exp_nonneg M) (hQ'.trans hNorm)
      _ = _ := by rw [mul_assoc,mul_inv_cancel₀ hm₁.ne',mul_one]
  exact ⟨hBound.trans hInv₂,hPoincare,by linarith only [hProd]⟩

/-- Preserve a specific curvature margin using upper budgets for the
actual mass and the actual pointwise Jacobi variation. -/
theorem preparedNewtonTrial_coercivity_retains_margin
    {T Q δMass δQ m κ : ℝ}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hδQ : 0 ≤ δQ) (hm : 0 ≤ m) (hm₂ : m ≤ 1/2)
    (c₀ c : SpaceTime → ℝ) (v₀ v : SpaceTime → Space)
    (hMass : ManuscriptNewtonTrialLowGeometry.massIntegral T c₀ v₀+T*δMass ≤ m)
    (hReserve : (Q+δQ)*T^2/Real.pi^2 ≤ (1-κ)*(1-m)) :
    let ρ₀ (z : SpaceTime) := (c₀ z)⁻¹
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ₀ := relativeMassResidual ρ₀ v₀
    let γ := relativeMassResidual ρ v
    let M₀ (t : ℝ) := lpNorm (fun x => γ₀ (t,x)) ⊤ (volume : Measure Space)
    let M (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
    (∀ t ∈ Icc 0 T, MemLp (fun x => γ₀ (t,x)) ⊤ (volume : Measure Space)) →
    (∀ t ∈ Icc 0 T, MemLp (fun x => γ (t,x)) ⊤ (volume : Measure Space)) →
    IntervalIntegrable M₀ volume 0 T → IntervalIntegrable M volume 0 T →
    (∀ t ∈ Icc 0 T, ∀ x, |γ (t,x)-γ₀ (t,x)| ≤ δMass) →
    (∀ᵐ z ∂slabVolume T, ∀ p : Space, ⟪effectiveJacobiCurvature ρ₀ v₀ z p,p⟫ ≤ Q*‖p‖^2) →
    (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v z-jacobiCurvature ρ₀ v₀ z‖ ≤ δQ) →
    (∀ᵐ z ∂slabVolume T, ∀ p : Space, ⟪effectiveJacobiCurvature ρ v z p,p⟫ ≤ (Q+δQ)*‖p‖^2) ∧
    let L := ManuscriptNewtonTrialLowGeometry.massIntegral T c v
    Real.exp L ≤ 2 ∧ (T/Real.pi)*Real.exp (L/2) ≤ T ∧
      κ ≤ 1-((Q+δQ)*T^2/Real.pi^2)*Real.exp L := by
  intro ρ₀ ρ γ₀ γ M₀ M hL₀ hL hI₀ hI hMassError hSign hDiff
  have hDiffMass := @abs_massIntegral_sub_le T δMass hT c₀ c v₀ v hL₀ hL hI₀ hI hMassError
  have hUpper := (le_abs_self _).trans hDiffMass
  have hLfinal : ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ m := by
    linarith only [hMass,hUpper]
  refine ⟨?_,manuscriptNewtonTrial_mass_and_curvature_margins hT (add_nonneg hQ hδQ) hm hm₂ hLfinal hReserve⟩
  filter_upwards [hSign,hDiff] with z hS hD p
  exact effectiveJacobiCurvature_add_margin hS hD p

end ChaplyginBlowup.Acoustic
