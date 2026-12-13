import ChaplyginBlowup.AcousticSources
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Extend the uniform energy estimate on interior time intervals to both endpoints of the original interval. -/
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic

private theorem shellL2_time_windows {T : ℝ} {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 T))
    (hsub : ∀ n, Icc (a n) (b n) ⊆ Icc 0 T) {S : ℝ × Space → ℝ}
    (hS : AEStronglyMeasurable S (((volume : Measure ℝ).restrict (Icc 0 T)).prod volume))
    (j : ℤ) :
    Tendsto (fun n => shellL2 (volume.restrict (Icc (a n) (b n))) S j) atTop
      (𝓝 (shellL2 (volume.restrict (Icc 0 T)) S j)) := by
  let τ := (volume : Measure ℝ).restrict (Icc 0 T)
  let μ := (τ.prod (volume : Measure Space)).restrict (cylinder j)
  let window (n : ℕ) := (Prod.fst ⁻¹' Icc (a n) (b n) : Set (ℝ × Space))
  have htime : AECover τ atTop (fun n => Icc (a n) (b n)) := aecover_Icc_of_Icc ha hb
  have hcover : AECover μ atTop window :=
    ⟨ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae htime.ae_eventually_mem),
      fun _ => measurableSet_Icc.preimage measurable_fst⟩
  have hmeasure (n : ℕ) : μ.restrict (window n) =
      ((volume.restrict (Icc (a n) (b n))).prod (volume : Measure Space)).restrict (cylinder j) := by
    have hprod : window n = Icc (a n) (b n) ×ˢ (univ : Set Space) := by ext z; simp [window]
    unfold μ
    rw [Measure.restrict_comm (hcover.measurableSet n), hprod, ← Measure.prod_restrict,
      Measure.restrict_univ, Measure.restrict_restrict_of_subset (hsub n)]
  have hm : AEMeasurable (fun z => ‖S z‖ₑ ^ (2 : ℕ)) μ := hS.restrict.enorm.pow_const _
  have hlimit := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp
    (hcover.lintegral_tendsto_of_nat hm)
  simp_rw [Function.comp_def, hmeasure] at hlimit
  simpa only [shellL2, μ, τ, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
    ENNReal.toReal_ofNat, ENNReal.rpow_two] using hlimit

/-- As the interior intervals increase to the full interval, the bounds for the supremum in time and the local energy norm on the whole space hold with the same constant. -/
theorem mixed_bound_of_interior_profiles {T : ℝ} (hT : 0 < T) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 T))
    (ha_mem : ∀ n, a n ∈ Icc 0 T) (hsub : ∀ n, Icc (a n) (b n) ⊆ Icc 0 T)
    (kinetic : ℝ → ℝ≥0∞) (S : ℝ × Space → ℝ)
    (hS : AEStronglyMeasurable S ((volume.restrict (Icc 0 T)).prod volume))
    {C sourceCost : ℝ≥0∞} (hC : C ≠ ⊤) (hkinetic : ContinuousOn kinetic (Icc 0 T)) :
    (∀ᶠ n in atTop, (⨆ t : Icc (a n) (b n), kinetic t) +
      localEnergy (volume.restrict (Icc (a n) (b n))) S ≤ C * (kinetic (a n) + sourceCost)) →
    (⨆ t : Icc (0 : ℝ) T, kinetic t) +
      localEnergy (volume.restrict (Icc 0 T)) S ≤ C * (kinetic 0 + sourceCost) := by
  intro hestimate
  let τ := (volume : Measure ℝ).restrict (Icc 0 T)
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have ha' : Tendsto a atTop (𝓝[Icc 0 T] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall ha_mem⟩
  have htrace₀ : Tendsto (fun n => kinetic (a n)) atTop (𝓝 (kinetic 0)) :=
    (show Tendsto kinetic (𝓝[Icc 0 T] (0 : ℝ)) (𝓝 (kinetic 0)) from
      hkinetic 0 hzero).comp ha'
  have hrhs : Tendsto (fun n => C * (kinetic (a n) + sourceCost)) atTop
      (𝓝 (C * (kinetic 0 + sourceCost))) :=
    ((ENNReal.continuous_const_mul hC).tendsto _).comp (htrace₀.add tendsto_const_nhds)
  have hint (j : ℤ) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      kinetic t + (weight j)⁻¹ * shellL2 τ S j ≤ C * (kinetic 0 + sourceCost) := by
    have hconv := shellL2_time_windows ha hb hsub hS j
    have hscaled := ((ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr (weight_ne_zero j))).tendsto _).comp hconv
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := kinetic t)).add hscaled) hrhs
    filter_upwards [hestimate, ha.eventually (Iio_mem_nhds ht.1), hb.eventually (Ioi_mem_nhds ht.2)]
      with n hn h₁ h₂
    have hwindow : t ∈ Icc (a n) (b n) := ⟨(show a n < t from h₁).le, (show t < b n from h₂).le⟩
    refine (add_le_add (le_iSup (fun s : Icc (a n) (b n) => kinetic s) ⟨t, hwindow⟩) ?_).trans hn
    exact le_iSup (fun k : ℤ => (weight k)⁻¹ *
      shellL2 (volume.restrict (Icc (a n) (b n))) S k) j
  let : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, hzero⟩⟩
  change (⨆ t : Icc (0 : ℝ) T, kinetic t) + localEnergy τ S ≤ _
  unfold localEnergy
  apply ENNReal.iSup_add_iSup_le
  intro t j
  have hcont : ContinuousOn (fun s => kinetic s + (weight j)⁻¹ * shellL2 τ S j) (closure (Ioo 0 T)) := by
    rw [closure_Ioo hT.ne]
    exact hkinetic.add continuousOn_const
  exact le_on_closure (hint j) hcont continuousOn_const (by rw [closure_Ioo hT.ne]; exact t.2)

/-- The scalar energy solution is a special case of the same time-window argument. -/
theorem mixed_bound_of_interior {T : ℝ} (hT : 0 < T) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 T))
    (ha_mem : ∀ n, a n ∈ Icc 0 T) (hsub : ∀ n, Icc (a n) (b n) ⊆ Icc 0 T)
    (U : Variables ℝ) (hU : U.Sobolev (volume.restrict (Icc 0 T)))
    {C sourceCost : ℝ≥0∞} (hC : C ≠ ⊤) :
    let kinetic := fun t => eLpNorm (fun x : Space => U.kinetic (t,x)) 2 volume
    ContinuousOn kinetic (Icc 0 T) →
    (∀ᶠ n in atTop, (⨆ t : Icc (a n) (b n), kinetic t) +
      localEnergy (volume.restrict (Icc (a n) (b n))) U.size ≤ C * (kinetic (a n) + sourceCost)) →
    (⨆ t : Icc (0 : ℝ) T, kinetic t) +
      localEnergy (volume.restrict (Icc 0 T)) U.size ≤ C * (kinetic 0 + sourceCost) :=
  mixed_bound_of_interior_profiles hT ha hb ha_mem hsub _ U.size hU.size_meas hC

end ChaplyginBlowup.Acoustic
