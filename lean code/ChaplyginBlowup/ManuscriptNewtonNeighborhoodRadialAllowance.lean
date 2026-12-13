import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry

/-! A smaller radial allowance can establish the solver's trial geometry
with the original inverse constants, radius, and all actual trial fields. -/

noncomputable section

open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev

theorem exists_manuscriptNewton_radialAllowance {ε Qmax : ℝ} (hε : 0 < ε) (hQ : 0 < Qmax) :
    ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e^(4/3:ℝ) ≤ Qmax ∧ e⁻¹ ≤ ε⁻¹+Qmax^(-(3/4):ℝ) := by
  let q := Qmax^(3/4:ℝ)
  let e := min ε q
  have hq : 0 < q := Real.rpow_pos_of_pos hQ _
  have he : 0 < e := lt_min hε hq
  have hPow : q^(4/3:ℝ) = Qmax := by
    dsimp only [q]
    rw [← Real.rpow_mul hQ.le,show (3/4:ℝ)*(4/3)=1 by norm_num,Real.rpow_one]
  have hInv : q⁻¹ = Qmax^(-(3/4):ℝ) := by
    dsimp only [q]
    rw [Real.rpow_neg hQ.le]
  refine ⟨e,he,min_le_left _ _,(Real.rpow_le_rpow he.le (min_le_right _ _) (by norm_num)).trans_eq hPow,?_⟩
  by_cases le : ε ≤ q
  · dsimp only [e]
    rw [min_eq_left le]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hQ.le _)
  · dsimp only [e]
    rw [min_eq_right (le_of_not_ge le),hInv]
    exact le_add_of_nonneg_left (inv_nonneg.mpr hε.le)

theorem ManuscriptNewtonTrialNeighborhood.mono_radialAllowance
    {T freq d D ν Cinv κ₀ Qmax ε₁ ε₂ C dLow Bphys G a R γ : ℝ}
    {hT : 0 ≤ T} {hf : 0 < freq} {bLin b : ℕ}
    {base : ScaledSoundCorrectionSpace hT hf b} (hε : ε₁ ≤ ε₂)
    (h : ManuscriptNewtonTrialNeighborhood hT hf d D ν Cinv κ₀ Qmax ε₁ C dLow Bphys G a R γ bLin b base) :
    ManuscriptNewtonTrialNeighborhood hT hf d D ν Cinv κ₀ Qmax ε₂ C dLow Bphys G a R γ bLin b base := by
  unfold ManuscriptNewtonTrialNeighborhood at h ⊢
  intro E Erest W J z hz hJ hLift c v Bg hc hv hcS hvS hGraph hBg hRep
  obtain ⟨g⟩ := h z hz hJ hLift c v Bg hc hv hcS hvS hGraph hBg hRep
  exact ⟨{g with envelope_small := g.envelope_small.trans (ENNReal.ofReal_le_ofReal hε)}⟩

end ChaplyginBlowup.Acoustic
