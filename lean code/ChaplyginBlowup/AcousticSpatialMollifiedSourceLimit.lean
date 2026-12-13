import ChaplyginBlowup.AcousticSpatialMollifiedPotential
import ChaplyginBlowup.SpatialMollifierOrdinarySource
import ChaplyginBlowup.AcousticMassSourceAlgebra
import ChaplyginBlowup.CutoffTraces
import ChaplyginBlowup.SlabWeightedSource
import ChaplyginBlowup.AcousticKineticNorm

/-! The regularized ordinary and weighted acoustic sources retain the same
homogeneous potentials. Both Hardy costs vanish in the original norms. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz ChaplyginBlowup.Dyadic

private theorem memLp_two_of_compact_potential {τ : Measure ℝ} {U : Variables ℝ}
    (hU : U.Sobolev τ) {S : Set Space} (hS : IsCompact S)
    (hSupp : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ S → U.potential (t,x) = 0) :
    ∀ᵐ t ∂τ, MemLp (fun x => U.potential (t,x)) 2 volume := by
  let μ := (volume : Measure Space).restrict S
  let _ : IsFiniteMeasure μ := ⟨by
    change (volume : Measure Space).restrict S univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hS.measure_lt_top⟩
  filter_upwards [hU.slices,hSupp] with t ht hz
  obtain ⟨g,_,hp⟩ := ht
  let f (x : Space) := U.potential (t,x)
  have h₆ : MemLp f 6 volume := (memLp_congr_ae hp).mpr (Lp.memLp (potentialOf g))
  have h₂ : MemLp f 2 μ := (h₆.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num)
  have h : MemLp (S.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hS.measurableSet).mpr h₂
  refine (memLp_congr_ae ?_).mp h
  filter_upwards [hz] with x hx
  by_cases hmem : x ∈ S
  · exact indicator_of_mem hmem f
  · exact (indicator_of_notMem hmem f).trans (hx hmem).symm

private theorem ordinary_kinetic_le_sources {τ : Measure ℝ} [SFinite τ] {U : Variables ℝ}
    (hU : U.Sobolev τ) :
    ordinaryNorm τ U.kinetic ≤ ordinaryNorm τ U.p+ordinaryNorm τ U.q := by
  let F (z : SpaceTime) := ‖U.p z‖
  let G (z : SpaceTime) := ‖U.q z‖
  have h : ordinaryNorm τ U.kinetic ≤ ordinaryNorm τ (F+G) :=
    lintegral_mono fun t => eLpNorm_mono_real fun x => by
      change |U.kinetic (t,x)| ≤ |U.p (t,x)|+‖U.q (t,x)‖
      rw [abs_of_nonneg (show 0 ≤ U.kinetic (t,x) from Real.sqrt_nonneg _)]
      exact U.kinetic_le_components (t,x)
  have hF : ordinaryNorm τ F = ordinaryNorm τ U.p := by simp only [ordinaryNorm,F,eLpNorm_norm]
  have hG : ordinaryNorm τ G = ordinaryNorm τ U.q := by simp only [ordinaryNorm,G,eLpNorm_norm]
  exact h.trans ((ordinaryNorm_add_le hU.p_meas.norm hU.q_meas.norm).trans_eq (congrArg₂ (·+·) hF hG))

private theorem weighted_kinetic_le_sources {τ : Measure ℝ} {U : Variables ℝ}
    (hU : U.Sobolev τ) : sourceNorm τ U.kinetic ≤ sourceNorm τ U.p+sourceNorm τ U.q := by
  unfold sourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← mul_add]
  apply mul_le_mul_right
  let μ := (τ.prod (volume : Measure Space)).restrict (cylinder j)
  have h : eLpNorm U.kinetic 2 μ ≤ eLpNorm (fun z => ‖U.p z‖+‖U.q z‖) 2 μ :=
    eLpNorm_mono_real fun z => by
      change |U.kinetic z| ≤ |U.p z|+‖U.q z‖
      rw [abs_of_nonneg (show 0 ≤ U.kinetic z from Real.sqrt_nonneg _)]
      exact U.kinetic_le_components z
  have hA := eLpNorm_add_le (μ := μ) hU.p_meas.norm.restrict hU.q_meas.norm.restrict (by norm_num : (1:ℝ≥0∞) ≤ 2)
  change eLpNorm (fun z => ‖U.p z‖+‖U.q z‖) 2 μ ≤
    eLpNorm (fun z => ‖U.p z‖) 2 μ + eLpNorm (fun z => ‖U.q z‖) 2 μ at hA
  exact h.trans (by simpa only [shellL2,μ,eLpNorm_norm] using hA)

/-- The cutoff ordinary source and its true homogeneous potential converge
in the source norm that also counts the potential divided by radius. -/
theorem Variables.Sobolev.spatiallyMollify_ordinary_size_zero {τ : Measure ℝ} [SFinite τ]
    {U : Variables ℝ} (hU : U.Sobolev τ) {S : Set Space} (hS : IsCompact S)
    (hSupp : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ S → U.potential (t,x) = 0)
    (hSource : ordinaryNorm τ U.kinetic ≠ ⊤) :
    let D (n : ℕ) := (⟨spatiallyMollify n U.p,spatiallyMollify n U.q,
      spatiallyMollify n U.potential⟩ : Variables ℝ)-U
    Tendsto (fun n => ordinaryNorm τ (D n).size) atTop (𝓝 0) := by
  intro D
  have hp : ordinaryNorm τ U.p ≠ ⊤ := ne_top_of_le_ne_top hSource
    (lintegral_mono fun t => eLpNorm_mono_real fun x => U.p_le_kinetic (t,x))
  have hq : ordinaryNorm τ U.q ≠ ⊤ := ne_top_of_le_ne_top hSource
    (lintegral_mono fun t => eLpNorm_mono_real fun x => U.q_le_kinetic (t,x))
  have ht := memLp_two_of_compact_potential hU hS hSupp
  have hD (n : ℕ) : (D n).Sobolev τ := (hU.spatiallyMollify_of_memLp_potential ht n).sub hU
  have hLim := (spatiallyMollify_ordinaryNorm_error_zero hU.p_meas hp).add
    (spatiallyMollify_ordinaryNorm_error_zero hU.q_meas hq)
  have hLim₃ := ((ENNReal.continuous_const_mul (by norm_num : (3:ℝ≥0∞) ≠ ⊤)).tendsto 0).comp
    (by simpa only [add_zero] using hLim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞)))
    (by simpa only [Function.comp_def,mul_zero] using hLim₃) (Eventually.of_forall fun _ => bot_le)
  exact Eventually.of_forall fun n => ((hD n).ordinary_bound).trans
    (mul_le_mul_right (ordinary_kinetic_le_sources (hD n)) 3)

/-- The cutoff annular source and its true homogeneous potential converge
in the original weighted size, including its Hardy term. -/
theorem Variables.Sobolev.spatiallyMollify_weighted_size_zero {I : Set ℝ} (hI : MeasurableSet I)
    {U : Variables ℝ} (hU : U.Sobolev ((volume : Measure ℝ).restrict I))
    {S : Set Space} (hS : IsCompact S)
    (hSupp : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ᵐ x ∂volume, x ∉ S → U.potential (t,x) = 0)
    (hSource : sourceNorm ((volume : Measure ℝ).restrict I) U.kinetic ≠ ⊤) :
    let τ := (volume : Measure ℝ).restrict I
    let D (n : ℕ) := (⟨spatiallyMollify n U.p,spatiallyMollify n U.q,
      spatiallyMollify n U.potential⟩ : Variables ℝ)-U
    Tendsto (fun n => sourceNorm τ (D n).size) atTop (𝓝 0) := by
  intro τ D
  have hp : sourceNorm τ U.p ≠ ⊤ := ne_top_of_le_ne_top hSource
    (ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (eLpNorm_mono_real U.p_le_kinetic) _)
  have hq : sourceNorm τ U.q ≠ ⊤ := ne_top_of_le_ne_top hSource
    (ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (eLpNorm_mono_real U.q_le_kinetic) _)
  have ht := memLp_two_of_compact_potential hU hS hSupp
  have hD (n : ℕ) : (D n).Sobolev τ := (hU.spatiallyMollify_of_memLp_potential ht n).sub hU
  have hLim := (spatiallyMollify_restrict_sourceNorm hI hU.p_meas hp).2.add
    (spatiallyMollify_restrict_sourceNorm hI hU.q_meas hq).2
  have hLim₉ := ((ENNReal.continuous_const_mul (by norm_num : (9:ℝ≥0∞) ≠ ⊤)).tendsto 0).comp
    (by simpa only [add_zero] using hLim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞)))
    (by simpa only [Function.comp_def,mul_zero] using hLim₉) (Eventually.of_forall fun _ => bot_le)
  exact Eventually.of_forall fun n => ((hD n).weighted_bound).trans
    (mul_le_mul_right (weighted_kinetic_le_sources (hD n)) 9)


/-- The normalized potential of the pure spatial approximation has the actual
convolved weak gradient. This holds for the whole ordinary or annular source. -/
theorem Variables.Sobolev.spatiallyMollify_compact_potential {τ : Measure ℝ} [SFinite τ]
    {U : Variables ℝ} (hU : U.Sobolev τ) {S : Set Space} (hS : IsCompact S)
    (hSupp : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ S → U.potential (t,x) = 0) (n : ℕ) :
    (⟨spatiallyMollify n U.p,spatiallyMollify n U.q,spatiallyMollify n U.potential⟩ :
      Variables ℝ).Sobolev τ :=
  hU.spatiallyMollify_of_memLp_potential (memLp_two_of_compact_potential hU hS hSupp) n

set_option maxHeartbeats 1700000 in
/-- The one in front of each original norm is retained for the actual
mollified sources, and for the ordinary source after adding a commutator. -/
theorem spatiallyMollify_source_costs_le {τ : Measure ℝ} [SFinite τ]
    (U W E J K : Variables ℝ)
    (hU : U.Sobolev τ) (hW : W.Sobolev τ) (hE : E.Sobolev τ) (hJ : J.Sobolev τ) (hK : K.Sobolev τ) :
    ordinaryNorm τ (J+E).kinetic ≤
      ordinaryNorm τ U.kinetic + ordinaryNorm τ (J-U).size + ordinaryNorm τ E.kinetic ∧
    sourceNorm τ K.kinetic ≤ sourceNorm τ W.kinetic + sourceNorm τ (K-W).size := by
  have hSize (X : Variables ℝ) (z : SpaceTime) : ‖X.kinetic z‖ ≤ X.size z := by
    rw [Real.norm_of_nonneg (show 0 ≤ X.kinetic z from Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hO : ordinaryNorm τ J.kinetic ≤ ordinaryNorm τ U.kinetic + ordinaryNorm τ (J-U).size := by
    calc
      ordinaryNorm τ J.kinetic = ordinaryNorm τ ((J-U)+U).kinetic :=
        congrArg (fun X : Variables ℝ => ordinaryNorm τ X.kinetic) (Variables.sub_add_cancel J U).symm
      _ ≤ ordinaryNorm τ (J-U).kinetic + ordinaryNorm τ U.kinetic :=
        (J-U).ordinary_kinetic_add_le U (hJ.sub hU).kinetic_meas hU.kinetic_meas
      _ = ordinaryNorm τ U.kinetic + ordinaryNorm τ (J-U).kinetic := add_comm _ _
      _ ≤ _ := by
        apply add_le_add_right
        apply lintegral_mono
        intro t
        exact eLpNorm_mono_real (fun x => hSize (J-U) (t,x))
  refine ⟨(J.ordinary_kinetic_add_le E hJ.kinetic_meas hE.kinetic_meas).trans (add_le_add_left hO _),?_⟩
  calc
    sourceNorm τ K.kinetic = sourceNorm τ ((K-W)+W).kinetic :=
      congrArg (fun X : Variables ℝ => sourceNorm τ X.kinetic) (Variables.sub_add_cancel K W).symm
    _ ≤ sourceNorm τ (K-W).kinetic + sourceNorm τ W.kinetic :=
      (K-W).weighted_kinetic_add_le W (hK.sub hW).kinetic_meas hW.kinetic_meas
    _ = sourceNorm τ W.kinetic + sourceNorm τ (K-W).kinetic := add_comm _ _
    _ ≤ _ := by
      apply add_le_add_right
      apply ENNReal.tsum_le_tsum
      intro j
      apply mul_le_mul_right
      exact eLpNorm_mono_real (hSize (K-W))


set_option maxHeartbeats 1500000 in
/-- The actual pure spatial source budgets are bounded by the original
ordinary and annular budgets plus any positive tolerance, eventually
in the spatial smoothing index for each fixed cutoff. -/
theorem eventually_spatiallyMollify_source_costs {I : Set ℝ} (hI : MeasurableSet I)
    {F W : Variables ℝ} {E : ℕ → Variables ℝ} {S : Set Space} (hS : IsCompact S) :
    let τ := (volume : Measure ℝ).restrict I
    F.Sobolev τ → W.Sobolev τ → (∀ n, (E n).Sobolev τ) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ S → F.potential (t,x) = 0) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ S → W.potential (t,x) = 0) →
    ordinaryNorm τ F.kinetic ≠ ⊤ → sourceNorm τ W.kinetic ≠ ⊤ →
    Tendsto (fun n => ordinaryNorm τ (E n).kinetic) atTop (𝓝 0) →
    ∀ δ : ℝ≥0∞, 0 < δ →
      let J (n : ℕ) (U : Variables ℝ) : Variables ℝ :=
        ⟨spatiallyMollify n U.p,spatiallyMollify n U.q,spatiallyMollify n U.potential⟩
      ∀ᶠ n in atTop,
        ordinaryNorm τ (J n F+E n).kinetic ≤ ordinaryNorm τ F.kinetic + δ ∧
        sourceNorm τ (J n W).kinetic ≤ sourceNorm τ W.kinetic + δ := by
  intro τ hF hW hE hFS hWS hFO hWA hEL δ hδ J
  have hFJ (n : ℕ) : (J n F).Sobolev τ := hF.spatiallyMollify_compact_potential hS hFS n
  have hWJ (n : ℕ) : (J n W).Sobolev τ := hW.spatiallyMollify_compact_potential hS hWS n
  have hFL : Tendsto (fun n => ordinaryNorm τ (J n F-F).size) atTop (𝓝 0) :=
    hF.spatiallyMollify_ordinary_size_zero hS hFS hFO
  have hWL : Tendsto (fun n => sourceNorm τ (J n W-W).size) atTop (𝓝 0) :=
    hW.spatiallyMollify_weighted_size_zero hI hS hWS hWA
  have hFE : Tendsto (fun n => ordinaryNorm τ (J n F-F).size + ordinaryNorm τ (E n).kinetic) atTop (𝓝 0) := by
    simpa only [add_zero] using hFL.add hEL
  filter_upwards [hFE.eventually_lt_const hδ,hWL.eventually_lt_const hδ] with n hn hw
  have h := spatiallyMollify_source_costs_le F W (E n) (J n F) (J n W) hF hW (hE n) (hFJ n) (hWJ n)
  refine ⟨?_,h.2.trans (add_le_add_right hw.le _)⟩
  apply h.1.trans
  rw [add_assoc]
  exact add_le_add_right hn.le _

end ChaplyginBlowup.Acoustic
