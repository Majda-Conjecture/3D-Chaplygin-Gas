import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry
import ChaplyginBlowup.ManuscriptExactFlowScalarBudget

/-! The duration, distortion and velocity bounds of the exact trial
feed the complete-flow estimate at the original correction radius. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem ManuscriptNewtonTrialLowGeometry.flow_bounds_le_exp
    {T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R : ℝ} {bLin : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {Bg : List Space → Trace T EnergySpace}
    (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
    (hT : 0 < T) (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (hR : T ≤ R) (hL : 0 ≤ dLow) (hB : 0 ≤ Bphys) (hG : 1 ≤ G) :
    let B := 1+dLow*Bphys
    1 ≤ B ∧ 1+T ≤ Real.exp (B*G) ∧ g.flow_bound ≤ Real.exp (B*G) ∧
      1+D*T/R ≤ Real.exp (B*G) ∧ ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ D := by
  intro B
  have hP : 0 < g.parameter := zero_lt_two.trans_le g.parameter_lower
  have hT' : 1+T ≤ g.parameter^dLow :=
    (le_add_of_nonneg_right (inv_nonneg.mpr hT.le)).trans g.time_parameter
  have hD' : 1+D ≤ g.parameter^dLow := by
    refine (le_add_of_nonneg_right (inv_nonneg.mpr hd.le)).trans ?_
    exact (le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr hν₁.le))).trans g.sound_parameter
  obtain ⟨hB₁,hDuration,hDistortion,hTravel⟩ := manuscriptExactFlow_scalarBounds_le_exp
    hT (hd.le.trans hD) hR hP hL hB hG g.parameter_log hT' hD' g.flow_bound_parameter
  refine ⟨hB₁,hDuration,hDistortion,hTravel,?_⟩
  intro t x
  obtain ⟨hc,hc',hv⟩ := g.sound_range t t.property x
  exact hv.trans ((mul_le_of_le_one_left (hd.le.trans hc) hν₁.le).trans hc')

end ChaplyginBlowup.Acoustic
