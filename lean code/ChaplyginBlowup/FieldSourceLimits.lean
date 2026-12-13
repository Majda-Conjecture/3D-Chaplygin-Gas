import ChaplyginBlowup.FieldSourceNorm
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The triangle inequality for the spacetime annular norm and lower semicontinuity under spatial L² convergence at each time. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ChaplyginBlowup.Dyadic
variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem timeL2_add {f g : ι → ℝ≥0∞} (hf : AEMeasurable f τ) (hg : AEMeasurable g τ) :
    timeL2 τ (fun t => f t + g t) ≤ timeL2 τ f + timeL2 τ g := by
  let d : Bool → ι → ℝ≥0∞ := fun b => if b then f else g
  have hm (b : Bool) : AEMeasurable (d b) τ := by cases b <;> simp [d,hf,hg]
  simpa [tsum_fintype, Fintype.sum_bool, d, add_comm] using timeL2_tsum_le τ d hm

private theorem field_triangle {F G U : ι → Lp E 2 (volume : Measure Space)}
    (hF : AEStronglyMeasurable F τ) (hG : AEStronglyMeasurable G τ)
    (h : ∀ t i, sectionSize i (U t) ≤ sectionSize i (F t) + sectionSize i (G t)) :
    fieldSourceNorm τ U ≤ fieldSourceNorm τ F + fieldSourceNorm τ G := by
  unfold fieldSourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  have h₁ := (continuous_sectionSize i).comp_aestronglyMeasurable hF
  have h₂ := (continuous_sectionSize i).comp_aestronglyMeasurable hG
  rw [← mul_add]
  exact mul_le_mul_right ((timeL2_mono τ (Eventually.of_forall fun t => h t i)).trans
    (timeL2_add τ h₁.aemeasurable h₂.aemeasurable)) _

theorem fieldSourceNorm_add {F G : ι → Lp E 2 (volume : Measure Space)}
    (hF : AEStronglyMeasurable F τ) (hG : AEStronglyMeasurable G τ) :
    fieldSourceNorm τ (fun t => F t + G t) ≤ fieldSourceNorm τ F + fieldSourceNorm τ G := by
  apply field_triangle τ hF hG
  intro t i
  unfold sectionSize
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (s := shell i) (Lp.coeFn_add (F t) (G t)))]
  exact eLpNorm_add_le (Lp.memLp (F t)).1.restrict (Lp.memLp (G t)).1.restrict (by norm_num)

theorem fieldSourceNorm_sub {F G : ι → Lp E 2 (volume : Measure Space)}
    (hF : AEStronglyMeasurable F τ) (hG : AEStronglyMeasurable G τ) :
    fieldSourceNorm τ (fun t => F t - G t) ≤ fieldSourceNorm τ F + fieldSourceNorm τ G := by
  apply field_triangle τ hF hG
  intro t i
  unfold sectionSize
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (s := shell i) (Lp.coeFn_sub (F t) (G t)))]
  exact eLpNorm_sub_le (Lp.memLp (F t)).1.restrict (Lp.memLp (G t)).1.restrict (by norm_num)

private theorem timeL2_fatou (f : ℕ → ι → ℝ≥0∞) (g : ι → ℝ≥0∞)
    (hm : ∀ n, AEMeasurable (f n) τ)
    (h : ∀ᵐ t ∂τ, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    timeL2 τ g ≤ atTop.liminf (fun n => timeL2 τ (f n)) := by
  have he : (∫⁻ t, g t^2 ∂τ) = ∫⁻ t, atTop.liminf (fun n => f n t^2) ∂τ := by
    apply lintegral_congr_ae
    filter_upwards [h] with t ht
    exact (((ENNReal.continuous_pow 2).tendsto (g t)).comp ht).liminf_eq.symm
  let S (z : ℝ≥0∞) := z^((2:ℝ)⁻¹)
  have hS : Monotone S := fun _ _ hxy => ENNReal.rpow_le_rpow hxy (by positivity)
  have hc : Continuous S := ENNReal.continuous_rpow_const
  change S (∫⁻ t, g t^2 ∂τ) ≤ _
  rw [he]
  exact (hS (lintegral_liminf_le' fun n => (hm n).pow_const 2)).trans_eq
    (hS.map_liminf_of_continuousAt (fun n => ∫⁻ t, f n t^2 ∂τ) hc.continuousAt)

/-- Uniform estimates survive almost-everywhere-in-time convergence in spatial L².
No mixed norm of the limit is assumed finite. -/
theorem fieldSourceNorm_le_of_tendsto {F : ℕ → ι → Lp E 2 (volume : Measure Space)}
    {U : ι → Lp E 2 (volume : Measure Space)} {b : ℝ≥0∞}
    (hm : ∀ n, AEStronglyMeasurable (F n) τ)
    (ht : ∀ᵐ t ∂τ, Tendsto (fun n => F n t) atTop (𝓝 (U t)))
    (hb : ∀ n, fieldSourceNorm τ (F n) ≤ b) :
    fieldSourceNorm τ U ≤ b := by
  let Z (n : ℕ) (i : ℤ) := timeL2 τ (fun t => sectionSize i (F n t))
  have h (i : ℤ) : weight i * timeL2 τ (fun t => sectionSize i (U t)) ≤
      atTop.liminf (fun n => weight i * Z n i) := by
    have hlim := timeL2_fatou τ (fun n t => sectionSize i (F n t)) (fun t => sectionSize i (U t))
      (fun n => ((continuous_sectionSize i).comp_aestronglyMeasurable (hm n)).aemeasurable)
      (ht.mono fun t ht' => (continuous_sectionSize i).continuousAt.tendsto.comp ht')
    have hmul : Monotone (fun z : ℝ≥0∞ => weight i * z) := fun _ _ hab => mul_le_mul_right hab _
    exact (hmul hlim).trans_eq (hmul.map_liminf_of_continuousAt (fun n => Z n i)
      (ENNReal.continuous_const_mul (by exact ENNReal.ofReal_ne_top)).continuousAt)
  calc
    _ = ∫⁻ i, weight i * timeL2 τ (fun t => sectionSize i (U t)) ∂Measure.count :=
      (lintegral_count _).symm
    _ ≤ ∫⁻ i, atTop.liminf (fun n => weight i * Z n i) ∂Measure.count := lintegral_mono h
    _ ≤ atTop.liminf (fun n => ∫⁻ i, weight i * Z n i ∂Measure.count) :=
      lintegral_liminf_le (fun _ => measurable_of_countable _)
    _ ≤ b := liminf_le_of_frequently_le' (.of_forall fun n => by rw [lintegral_count]; exact hb n)

end ChaplyginBlowup.Dyadic
