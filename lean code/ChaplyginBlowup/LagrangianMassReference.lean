import ChaplyginBlowup.LagrangianMassAdjoint
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Use a fixed measurable spatial multiplier to compare the weighted norms of both the displacement and its time derivative. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace ChaplyginBlowup.Acoustic

/-- A time-independent measurable lower envelope for the inverse square root
of the mass, with the same single exponential comparison as on each curve. -/
theorem exists_measurable_reference_mass_multiplier {T : ℝ} (hT : 0 ≤ T)
    {X : SpaceTime → Space} {ρ γ : SpaceTime → ℝ} {B : ℝ → ℝ}
    (hρ : ∀ a : Space, 0 < ρ (0, a))
    (hcont : ContinuousOn (lagrangianMass X ρ) (Icc 0 T ×ˢ (univ : Set Space)))
    (hformula : ∀ t ∈ Icc 0 T, ∀ a : Space, lagrangianMass X ρ (t, a) =
      ρ (0, a) * Real.exp (accumulatedMassResidual (fun s => γ (flowLift X (s, a))) t))
    (hγ : ∀ a : Space, IntervalIntegrable (fun t => γ (flowLift X (t, a))) volume 0 T)
    (hB : IntervalIntegrable B volume 0 T)
    (hmajor : ∀ t ∈ Icc 0 T, ∀ a : Space, |γ (flowLift X (t, a))| ≤ B t) :
    ∃ M : Space → ℝ, Measurable M ∧ (∀ a, 0 < M a) ∧
      ∀ t ∈ Icc 0 T, ∀ a,
        M a ≤ (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ ∧
        (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ ≤
          Real.exp ((∫ s in 0..T, B s) / 2) * M a := by
  let J := Icc (0 : ℝ) T
  let m (t : J) (a : Space) := (Real.sqrt (lagrangianMass X ρ (t.1, a)))⁻¹
  let C := Real.exp ((∫ s in 0..T, B s) / 2)
  let _ : Nonempty J := ⟨⟨0, le_rfl, hT⟩⟩
  have hw (t : J) (a : Space) : 0 < lagrangianMass X ρ (t.1, a) := by
    rw [hformula _ t.2]
    exact mul_pos (hρ a) (Real.exp_pos _)
  have hmc (t : J) : Continuous (m t) := by
    have hslice : Continuous fun a : Space => lagrangianMass X ρ (t.1, a) :=
      continuousOn_univ.mp (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun a ha => ⟨t.2, ha⟩))
    exact (Real.continuous_sqrt.comp hslice).inv₀
      (fun a => (Real.sqrt_pos.2 (hw t a)).ne')
  have hex (a : Space) : ∃ c > 0, ∀ t : J, c ≤ m t a ∧ m t a ≤ C * c := by
    let Γ := fun s : ℝ => γ (flowLift X (s, a))
    let S := (Real.sqrt (ρ (0, a)))⁻¹
    have hS : 0 < S := inv_pos.mpr (Real.sqrt_pos.2 (hρ a))
    obtain ⟨c, hc, hcmp⟩ := exists_reference_mass_factor hT (hγ a) hB (fun t ht => hmajor t ht a)
    refine ⟨S * c, mul_pos hS hc, fun t => ?_⟩
    have hval : m t a = S * Real.exp (-accumulatedMassResidual Γ t.1 / 2) := by
      dsimp only [m, S]
      rw [hformula _ t.2, Real.sqrt_mul (hρ a).le, ← Real.exp_half, neg_div, Real.exp_neg]
      field_simp
      rfl
    rw [hval]
    refine ⟨mul_le_mul_of_nonneg_left (hcmp _ t.2).1 hS.le, ?_⟩
    calc
      _ ≤ S * (C * c) := mul_le_mul_of_nonneg_left (hcmp _ t.2).2 hS.le
      _ = _ := by ring
  have hBdd (a : Space) : BddBelow (range (fun t : J => m t a)) := by
    obtain ⟨c, _, h⟩ := hex a
    exact ⟨c, fun _ ⟨t, ht⟩ => ht ▸ (h t).1⟩
  let M (a : Space) := ⨅ t : J, m t a
  have hM : Measurable M :=
    (upperSemicontinuous_ciInf hBdd (fun t => (hmc t).upperSemicontinuous)).measurable
  have hlo (a : Space) : 0 < M a := by
    obtain ⟨c, hc, h⟩ := hex a
    exact hc.trans_le (le_ciInf fun t => (h t).1)
  refine ⟨M, hM, hlo, fun t ht a => ⟨ciInf_le (hBdd a) ⟨t, ht⟩, ?_⟩⟩
  obtain ⟨c, _, h⟩ := hex a
  exact (h ⟨t, ht⟩).2.trans
    (mul_le_mul_of_nonneg_left (le_ciInf fun s => (h s).1) (Real.exp_pos _).le)

end ChaplyginBlowup.Acoustic
