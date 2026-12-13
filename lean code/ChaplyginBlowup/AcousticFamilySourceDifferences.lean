import ChaplyginBlowup.AcousticFamilySourceNorm
import ChaplyginBlowup.AcousticMassSourceAlgebra

/-! Add only the errors of the individual sources. The leading term is
the norm of the whole original array, with coefficient one. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz ChaplyginBlowup.Dyadic

variable {A : Type*} [Fintype A]

set_option maxHeartbeats 2800000 in
/-- Strong convergence of each error gives the correct leading ordinary
and annular costs for the whole array, without a cardinality factor. -/
theorem eventually_family_source_costs_of_difference {τ : Measure ℝ} [SFinite τ]
    (F W : A → Variables ℝ) (F' W' : ℕ → A → Variables ℝ)
    (hF : ∀ a, (F a).Sobolev τ) (hW : ∀ a, (W a).Sobolev τ)
    (hF' : ∀ n a, (F' n a).Sobolev τ) (hW' : ∀ n a, (W' n a).Sobolev τ)
    (hLimF : ∀ a, Tendsto (fun n => ordinaryNorm τ (F' n a-F a).kinetic) atTop (𝓝 0))
    (hLimW : ∀ a, Tendsto (fun n => sourceNorm τ (W' n a-W a).kinetic) atTop (𝓝 0))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      ordinaryNorm τ (familyKinetic (F' n)) ≤ ordinaryNorm τ (familyKinetic F)+δ ∧
      sourceNorm τ (familyKinetic (W' n)) ≤ sourceNorm τ (familyKinetic W)+δ := by
  let D (n : ℕ) (a : A) := F' n a-F a
  let E (n : ℕ) (a : A) := W' n a-W a
  have hD (n : ℕ) (a : A) : (D n a).Sobolev τ := (hF' n a).sub (hF a)
  have hE (n : ℕ) (a : A) : (E n a).Sobolev τ := (hW' n a).sub (hW a)
  have hD₀ : Tendsto (fun n => ∑ a, ordinaryNorm τ (D n a).kinetic) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun a _ => hLimF a)
  have hE₀ : Tendsto (fun n => ∑ a, sourceNorm τ (E n a).kinetic) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun a _ => hLimW a)
  filter_upwards [hD₀.eventually_lt_const hδ,hE₀.eventually_lt_const hδ] with n hnD hnE
  have hF₀ : (fun a => D n a+F a) = F' n := funext fun a => (F' n a).sub_add_cancel (F a)
  have hW₀ : (fun a => E n a+W a) = W' n := funext fun a => (W' n a).sub_add_cancel (W a)
  have hDF := ordinary_familyKinetic_add_le (D n) F
    (componentNorm_meas fun a => (hD n a).kinetic_meas) (componentNorm_meas fun a => (hF a).kinetic_meas)
  have hEW := weighted_familyKinetic_add_le (E n) W
    (componentNorm_meas fun a => (hE n a).kinetic_meas) (componentNorm_meas fun a => (hW a).kinetic_meas)
  rw [hF₀] at hDF
  rw [hW₀] at hEW
  have hDF' := (ordinaryNorm_componentNorm_le_sum τ (fun a => (D n a).kinetic)
    (fun a => (hD n a).kinetic_meas)).trans hnD.le
  have hEW' := (sourceNorm_componentNorm_le_sum τ (fun a => (E n a).kinetic)
    (fun a => (hE n a).kinetic_meas)).trans hnE.le
  exact ⟨(hDF.trans (add_le_add_left hDF' _)).trans_eq (add_comm _ _),
    (hEW.trans (add_le_add_left hEW' _)).trans_eq (add_comm _ _)⟩

end ChaplyginBlowup.Acoustic
