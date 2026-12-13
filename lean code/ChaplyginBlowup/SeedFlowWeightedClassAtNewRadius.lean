import ChaplyginBlowup.SeedFullParticleFlowDerivativeClass
import ChaplyginBlowup.SeedWeightedJetsAtNewRadius

/-! Use the previous actual state and particle maps at the weight
radius of the new step, with the payment in the manuscript's logarithm. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

theorem SeedFlowSpatialTimeJets.change_radius {T a R Rold A r H : ℝ} {Φ : ℝ → Space ≃ₜ Space}
    (data : SeedFlowSpatialTimeJets T a Rold A r H Φ) (ha : 0 ≤ a)
    (hR : 0 < R) (hold : 0 < Rold) :
    SeedFlowSpatialTimeJets T a R A r ((max 1 (Rold/R))^a*H) Φ := by
  intro i t
  obtain ⟨x,y,p,q⟩ := data i t
  exact ⟨x.change_radius ha hR hold,y.change_radius ha hR hold,
    p.change_radius ha hR hold,q.change_radius ha hR hold⟩

theorem logarithmic_cost_of_new_radius {a R Rold H : ℝ}
    (ha : 0 ≤ a) (hR : 1 ≤ R) (hold : 1 ≤ Rold) (hH : 1 ≤ H) :
    Real.log ((max 1 (Rold/R))^a*H) ≤ a*Real.log Rold+Real.log H := by
  let k := max 1 (Rold/R)
  have h₁ : 1 ≤ k := le_max_left _ _
  have h₀ := zero_lt_one.trans_le h₁
  have hK : k ≤ Rold := max_le hold (div_le_self (zero_le_one.trans hold) hR)
  rw [show max 1 (Rold/R) = k from rfl,
    Real.log_mul (Real.rpow_pos_of_pos h₀ _).ne' (zero_lt_one.trans_le hH).ne',
    Real.log_rpow h₀]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log h₀ hK) ha) le_rfl

end ChaplyginBlowup.Seed
