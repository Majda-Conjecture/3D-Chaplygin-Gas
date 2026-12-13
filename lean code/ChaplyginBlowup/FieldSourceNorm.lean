import ChaplyginBlowup.ShellTimeSum

/-! Express the spacetime annular source norm in terms of the spatial L² slices at each time. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic

variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)
variable {E : Type*} [NormedAddCommGroup E]

def sectionSize (i : ℤ) (F : Lp E 2 (volume : Measure Space)) : ℝ≥0∞ :=
  eLpNorm F 2 (volume.restrict (shell i))

theorem continuous_sectionSize [NormedSpace ℝ E] (i : ℤ) : Continuous (sectionSize (E := E) i) := by
  let μ := volume.restrict (shell i)
  have hle : μ ≤ (1 : ℝ≥0∞) • volume := by simpa [μ] using
    (Measure.restrict_le_self : volume.restrict (shell i) ≤ volume)
  let D : Lp E 2 (volume : Measure Space) →L[ℝ] Lp E 2 μ :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  have he : sectionSize i = fun F : Lp E 2 (volume : Measure Space) => ‖D F‖ₑ := by
    funext F
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle F).symm
  rw [he]
  exact D.continuous.enorm

def fieldSourceNorm (F : ι → Lp E 2 (volume : Measure Space)) : ℝ≥0∞ :=
  ∑' i : ℤ, weight i * timeL2 τ (fun t => sectionSize i (F t))

/-- The mixed-field definition is exactly the manuscript's L²(I × A_R) sum for any physical representative. -/
theorem fieldSourceNorm_eq_sourceNorm [SFinite τ] (F : ι → Lp E 2 (volume : Measure Space)) (H : ι × Space → E)
    (hH : AEStronglyMeasurable H (τ.prod volume))
    (hrep : ∀ᵐ t ∂τ, (fun x => H (t,x)) =ᵐ[volume] F t) :
    fieldSourceNorm τ F = sourceNorm τ H := by
  apply tsum_congr
  intro i
  rw [← timeL2_spatialShell τ i hH]
  congr 1
  unfold timeL2
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hrep] with t ht
  have he := eLpNorm_congr_ae (p := 2) (ae_restrict_of_ae (s := shell i) ht)
  exact congrArg (fun z : ℝ≥0∞ => z^2) he.symm

end ChaplyginBlowup.Dyadic
