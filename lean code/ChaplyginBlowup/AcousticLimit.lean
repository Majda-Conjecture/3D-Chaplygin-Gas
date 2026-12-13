import ChaplyginBlowup.AcousticSources
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Pass to the limit separately in the time supremum and on each fixed annulus, retaining the same constant in the mixed estimate. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic

private theorem liminf_sum (u v : ℕ → ℝ≥0∞) :
    atTop.liminf u + atTop.liminf v ≤ atTop.liminf (fun n => u n+v n) := by
  let F (n : ℕ) (b : Bool) := if b then u n else v n
  have h := lintegral_liminf_le (μ := (Measure.count : Measure Bool)) (u := (atTop : Filter ℕ)) (f := F)
    (fun _ => measurable_of_countable _)
  simpa only [lintegral_count,tsum_fintype,Fintype.sum_bool,F,ite_true,Bool.false_eq_true,ite_false,add_comm] using h

/-- The observations of the continuous energy trace and the
almost-everywhere local-energy fields can be passed to the limit
together. The two uses of time agree when evaluated on the physical trace. -/
theorem mixed_bound_of_observation_limit {a T : ℝ} (U : Variables ℝ) (V : ℕ → Variables ℝ)
    (endpoint : Icc a T → ℝ≥0∞) (obs : ℕ → Icc a T → ℝ≥0∞) {R : ℝ≥0∞} (rhs : ℕ → ℝ≥0∞)
    (hm : ∀ n, AEStronglyMeasurable (V n).size ((volume.restrict (Icc a T)).prod volume))
    (htrace : ∀ t : Icc a T, Tendsto (fun n => obs n t) atTop (𝓝 (endpoint t)))
    (hlocal : ∀ j : ℤ, ∀ᵐ z ∂((volume.restrict (Icc a T)).prod (volume : Measure Space)).restrict (cylinder j),
      Tendsto (fun n => (V n).size z) atTop (𝓝 (U.size z)))
    (hbound : ∀ᶠ n in atTop, (⨆ t : Icc a T, obs n t) +
      localEnergy (volume.restrict (Icc a T)) (V n).size ≤ rhs n)
    (hR : Tendsto rhs atTop (𝓝 R)) :
    (⨆ t : Icc a T, endpoint t) + localEnergy (volume.restrict (Icc a T)) U.size ≤ R := by
  let τ := volume.restrict (Icc a T)
  let N (n : ℕ) := ⨆ t : Icc a T, obs n t
  let L (n : ℕ) := localEnergy τ (V n).size
  have ht : (⨆ t : Icc a T, endpoint t) ≤ atTop.liminf N := by
    apply iSup_le
    intro t
    rw [← (htrace t).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup (obs n) t)
  have hl : localEnergy τ U.size ≤ atTop.liminf L := by
    apply iSup_le
    intro j
    let A (n : ℕ) := shellL2 τ (V n).size j
    have ha : shellL2 τ U.size j ≤ atTop.liminf A := Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (hm n).restrict) U.size (hlocal j)
    have mono : Monotone (fun z : ℝ≥0∞ => (weight j)⁻¹*z) := fun _ _ he => mul_le_mul_right he _
    refine ((mono ha).trans_eq (mono.map_liminf_of_continuousAt A
      (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr (weight_ne_zero j))).continuousAt)).trans ?_
    exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup (fun k : ℤ => (weight k)⁻¹*shellL2 τ (V n).size k) j)
  exact (add_le_add ht hl).trans ((liminf_sum N L).trans ((liminf_le_liminf hbound).trans_eq hR.liminf_eq))

/-- Shells may use different exceptional null sets. No uniform convergence in
the local energy norm is required for the estimate to pass to the limit. -/
theorem mixed_bound_of_limit {a T : ℝ} (U : Variables ℝ) (V : ℕ → Variables ℝ) {R : ℝ≥0∞} (rhs : ℕ → ℝ≥0∞)
    (hm : ∀ n, AEStronglyMeasurable (V n).size ((volume.restrict (Icc a T)).prod volume))
    (htrace : ∀ t : Icc a T, Tendsto
      (fun n => eLpNorm (fun x : Space => (V n).kinetic (t,x)) 2 volume) atTop
      (𝓝 (eLpNorm (fun x : Space => U.kinetic (t,x)) 2 volume)))
    (hlocal : ∀ j : ℤ, ∀ᵐ z ∂((volume.restrict (Icc a T)).prod (volume : Measure Space)).restrict (cylinder j),
      Tendsto (fun n => (V n).size z) atTop (𝓝 (U.size z)))
    (hbound : ∀ᶠ n in atTop, (⨆ t : Icc a T, eLpNorm (fun x : Space => (V n).kinetic (t,x)) 2 volume) +
      localEnergy (volume.restrict (Icc a T)) (V n).size ≤ rhs n)
    (hR : Tendsto rhs atTop (𝓝 R)) :
    (⨆ t : Icc a T, eLpNorm (fun x : Space => U.kinetic (t,x)) 2 volume) +
      localEnergy (volume.restrict (Icc a T)) U.size ≤ R :=
  mixed_bound_of_observation_limit U V (fun t => eLpNorm (fun x : Space => U.kinetic (t,x)) 2 volume)
    (fun n t => eLpNorm (fun x : Space => (V n).kinetic (t,x)) 2 volume) rhs hm htrace hlocal hbound hR

end ChaplyginBlowup.Acoustic
