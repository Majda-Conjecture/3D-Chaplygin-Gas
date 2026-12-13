import ChaplyginBlowup.AcousticCountedNorm
import ChaplyginBlowup.AcousticLimit

/-! Pass to the limit in the joint norm of the finite family of derivatives, treating each spatial annulus and each endpoint of the time interval separately. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic

variable {A X E J : Type*} [Fintype A] [NormedAddCommGroup E]

theorem componentNorm_tendsto {u : J → A → X → E} {v : A → X → E} {l : Filter J} {x : X}
    (h : ∀ a, Tendsto (fun i => u i a x) l (𝓝 (v a x))) :
    Tendsto (fun i => componentNorm (u i) x) l (𝓝 (componentNorm v x)) := by
  unfold componentNorm
  exact (Real.continuous_sqrt.tendsto _).comp
    (tendsto_finsetSum Finset.univ (fun a _ => ((h a).norm).pow 2))

theorem componentNorm_l2_eq_rpow [MeasurableSpace X] (μ : Measure X) (u : A → X → E)
    (hu : ∀ a, AEStronglyMeasurable (u a) μ) :
    eLpNorm (componentNorm u) 2 μ = (∑ a, (eLpNorm (u a) 2 μ)^2)^((2:ℝ)⁻¹) := by
  rw [← componentNorm_l2_sq μ u hu, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

theorem componentNorm_l2_tendsto [MeasurableSpace X] {μ : Measure X} {u : J → A → X → E}
    {v : A → X → E} {l : Filter J}
    (hu : ∀ i a, AEStronglyMeasurable (u i a) μ) (hv : ∀ a, AEStronglyMeasurable (v a) μ)
    (h : ∀ a, Tendsto (fun i => eLpNorm (u i a) 2 μ) l (𝓝 (eLpNorm (v a) 2 μ))) :
    Tendsto (fun i => eLpNorm (componentNorm (u i)) 2 μ) l (𝓝 (eLpNorm (componentNorm v) 2 μ)) := by
  simp_rw [componentNorm_l2_eq_rpow μ _ (hu _), componentNorm_l2_eq_rpow μ _ hv]
  have hp (a : A) : Tendsto (fun i => (eLpNorm (u i a) 2 μ)^2) l
      (𝓝 ((eLpNorm (v a) 2 μ)^2)) := by
    simpa only [Function.comp_def, ENNReal.rpow_two] using
      ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp (h a)
  exact ((ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹)).tendsto _).comp
    (tendsto_finsetSum Finset.univ (fun a _ => hp a))

private theorem liminf_pair (u v : ℕ → ℝ≥0∞) :
    atTop.liminf u + atTop.liminf v ≤ atTop.liminf (fun n => u n+v n) := by
  let F (n : ℕ) (b : Bool) := if b then u n else v n
  have h := lintegral_liminf_le (μ := (Measure.count : Measure Bool)) (u := (atTop : Filter ℕ)) (f := F)
    (fun _ => measurable_of_countable _)
  simpa only [lintegral_count,tsum_fintype,Fintype.sum_bool,F,ite_true,Bool.false_eq_true,ite_false,add_comm] using h

/-- Preserve the combined family estimate using its actual continuous
endpoint observations and the almost-everywhere shell limits. -/
theorem family_mixed_bound_of_observation_limit {s T : ℝ}
    (U : A → Variables ℝ) (V : ℕ → A → Variables ℝ)
    (endpoint : Icc s T → ℝ≥0∞) (obs : ℕ → Icc s T → ℝ≥0∞)
    {R : ℝ≥0∞} (rhs : ℕ → ℝ≥0∞)
    (hm : ∀ n a, AEStronglyMeasurable (V n a).size ((volume.restrict (Icc s T)).prod volume))
    (htrace : ∀ t : Icc s T, Tendsto (fun n => obs n t) atTop (𝓝 (endpoint t)))
    (hlocal : ∀ j : ℤ, ∀ᵐ z ∂((volume.restrict (Icc s T)).prod (volume : Measure Space)).restrict (cylinder j),
      ∀ a, Tendsto (fun n => (V n a).size z) atTop (𝓝 ((U a).size z)))
    (hbound : ∀ᶠ n in atTop, (⨆ t : Icc s T, obs n t) +
      localEnergy (volume.restrict (Icc s T)) (componentNorm fun a => (V n a).size) ≤ rhs n)
    (hR : Tendsto rhs atTop (𝓝 R)) :
    (⨆ t : Icc s T, endpoint t) +
      localEnergy (volume.restrict (Icc s T)) (componentNorm fun a => (U a).size) ≤ R := by
  let τ := volume.restrict (Icc s T)
  let W (n : ℕ) := componentNorm fun a => (V n a).size
  let S := componentNorm fun a => (U a).size
  let N (n : ℕ) := ⨆ t : Icc s T, obs n t
  let L (n : ℕ) := localEnergy τ (W n)
  have ht : (⨆ t : Icc s T, endpoint t) ≤ atTop.liminf N := by
    apply iSup_le
    intro t
    rw [← (htrace t).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup (obs n) t)
  have hl : localEnergy τ S ≤ atTop.liminf L := by
    apply iSup_le
    intro j
    let D (n : ℕ) := shellL2 τ (W n) j
    have ha : shellL2 τ S j ≤ atTop.liminf D := Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (componentNorm_meas (hm n)).restrict) S ((hlocal j).mono fun _ h =>
        componentNorm_tendsto h)
    have mono : Monotone (fun z : ℝ≥0∞ => (weight j)⁻¹*z) := fun _ _ he => mul_le_mul_right he _
    refine ((mono ha).trans_eq (mono.map_liminf_of_continuousAt D
      (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr (weight_ne_zero j))).continuousAt)).trans ?_
    exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup (fun k : ℤ => (weight k)⁻¹*shellL2 τ (W n) k) j)
  exact (add_le_add ht hl).trans ((liminf_pair N L).trans ((liminf_le_liminf hbound).trans_eq hR.liminf_eq))

/-- Trace and pointwise convergence on each shell preserve the combined family
estimate with its original constant. The exceptional sets may depend on the shell. -/
theorem family_mixed_bound_of_limit {s T : ℝ} (U : A → Variables ℝ) (V : ℕ → A → Variables ℝ)
    {R : ℝ≥0∞} (rhs : ℕ → ℝ≥0∞)
    (hm : ∀ n a, AEStronglyMeasurable (V n a).size ((volume.restrict (Icc s T)).prod volume))
    (htrace : ∀ t : Icc s T, Tendsto
      (fun n => eLpNorm (fun x : Space => componentNorm (fun a => (V n a).kinetic) (t,x)) 2 volume) atTop
      (𝓝 (eLpNorm (fun x : Space => componentNorm (fun a => (U a).kinetic) (t,x)) 2 volume)))
    (hlocal : ∀ j : ℤ, ∀ᵐ z ∂((volume.restrict (Icc s T)).prod (volume : Measure Space)).restrict (cylinder j),
      ∀ a, Tendsto (fun n => (V n a).size z) atTop (𝓝 ((U a).size z)))
    (hbound : ∀ᶠ n in atTop, (⨆ t : Icc s T,
        eLpNorm (fun x : Space => componentNorm (fun a => (V n a).kinetic) (t,x)) 2 volume) +
      localEnergy (volume.restrict (Icc s T)) (componentNorm fun a => (V n a).size) ≤ rhs n)
    (hR : Tendsto rhs atTop (𝓝 R)) :
    (⨆ t : Icc s T, eLpNorm (fun x : Space => componentNorm (fun a => (U a).kinetic) (t,x)) 2 volume) +
      localEnergy (volume.restrict (Icc s T)) (componentNorm fun a => (U a).size) ≤ R :=
  family_mixed_bound_of_observation_limit U V
    (fun t => eLpNorm (fun x : Space => componentNorm (fun a => (U a).kinetic) (t,x)) 2 volume)
    (fun n t => eLpNorm (fun x : Space => componentNorm (fun a => (V n a).kinetic) (t,x)) 2 volume)
    rhs hm htrace hlocal hbound hR

end ChaplyginBlowup.Acoustic
