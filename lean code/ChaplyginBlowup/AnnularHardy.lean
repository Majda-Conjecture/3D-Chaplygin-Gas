import ChaplyginBlowup.RadialComparison
import ChaplyginBlowup.OutwardSum

/-! The spacetime Hardy inequality in `LE*` for homogeneous Sobolev potentials. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace ChaplyginBlowup.Hardy
open Helmholtz ChaplyginBlowup.Dyadic
variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)

/-- The three-dimensional annular Hardy bound. Only spatial L² of the weak
gradient is needed at each time; its global spacetime L² norm may be infinite. -/
theorem annular_hardy (g : ι → gradientSpace (volume : Measure Space))
    (hg : AEStronglyMeasurable g τ) :
    fieldSourceNorm τ (fun t => radialPotential (g t)) ≤
      8 * fieldSourceNorm τ (fun t => (g t).val) := by
  let u (j : ℤ) (t : ι) := sectionSize j (radialPotential (g t))
  let d (j : ℤ) (t : ι) := sectionSize j (g t).val
  have hm (j : ℤ) : AEMeasurable (d j) τ := ((continuous_sectionSize j).comp_aestronglyMeasurable
    (continuous_subtype_val.comp_aestronglyMeasurable hg)).aemeasurable
  have h (j : ℤ) (t : ι) : u j t ≤ ∑' k : ℕ,
      (3/4 : ℝ≥0∞)^k * (d (j+(k:ℤ)) t + d (j+(k:ℤ)+1) t) := by
    apply outward_iteration radial_contraction_lt_one (fun i => u i t)
      (fun i => d i t + d (i+1) t) (B := ‖radialPotential (g t)‖ₑ) (by finiteness)
    · intro i
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq (Lp.enorm_def _).symm
    · intro i
      exact (radial_comparison (g t) i).trans_eq (add_comm _ _)
  apply outward_source_sum
  intro j
  calc
    _ ≤ timeL2 τ (fun t => ∑' k : ℕ, (3/4 : ℝ≥0∞)^k * (d (j+k) t + d (j+k+1) t)) :=
      timeL2_mono τ (Eventually.of_forall (h j))
    _ ≤ ∑' k : ℕ, timeL2 τ (fun t => (3/4 : ℝ≥0∞)^k * (d (j+k) t + d (j+k+1) t)) :=
      timeL2_tsum_le τ _ fun k => aemeasurable_const.mul ((hm _).add (hm _))
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [timeL2_const_mul τ (by finiteness)]
      exact mul_le_mul_right (timeL2_add τ (hm _) (hm _)) _

end ChaplyginBlowup.Hardy
