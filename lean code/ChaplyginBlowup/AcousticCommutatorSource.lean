import ChaplyginBlowup.AcousticGlobalFluxLimit
import ChaplyginBlowup.MollifiedSliceTraces
import ChaplyginBlowup.SlabSourceEstimates
import ChaplyginBlowup.AcousticSourceWork

/-! The flux commutators give an ordinary source with a canonical L⁶ potential. The full ordinary source norm tends to zero. -/
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

private theorem mollified_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : SpaceTime → E} (hu : MemLp u 2 volume) (n : ℕ) :
    MemLp (mollify (smoothingKernel n) u) 2 volume :=
  ⟨(smooth_mollify (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1
    (hu.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable,
    (mollify_l2_le (smoothingBump n) hu).trans_lt hu.2⟩

private theorem ae_memLp_slices {τ : Measure ℝ} [SFinite τ] {u : SpaceTime → ℝ}
    (h : MemLp u 2 (τ.prod volume)) : ∀ᵐ t ∂τ, MemLp (fun x => u (t,x)) 2 volume := by
  have he (t : ℝ) : (eLpNorm (fun x => u (t,x)) 2 volume)^2 = ∫⁻ x, ‖u (t,x)‖ₑ^2 :=
    l2_square_integral _ _
  have hM : AEMeasurable (fun t => ∫⁻ x, ‖u (t,x)‖ₑ^2) τ :=
    (h.1.enorm.pow_const (2:ℕ)).lintegral_prod_right'
  have hF : (∫⁻ t, ∫⁻ x, ‖u (t,x)‖ₑ^2 ∂volume ∂τ) ≠ ⊤ := by
    rw [← lintegral_prod _ (h.1.enorm.pow_const (2:ℕ)), ← l2_square_integral]
    exact (ENNReal.pow_lt_top h.2).ne
  filter_upwards [h.1.prodMk_left,ae_lt_top' hM hF] with t ht hfin
  refine ⟨ht,lt_top_iff_ne_top.mpr (fun hs => ?_)⟩
  rw [← he t,hs] at hfin
  simp at hfin

private theorem sobolev_of_smooth_memLp_potential {τ : Measure ℝ} [SFinite τ]
    {p ψ : SpaceTime → ℝ} (hp : AEStronglyMeasurable p (τ.prod volume))
    (hψ : ContDiff ℝ ∞ ψ) (h₂ : MemLp ψ 2 (τ.prod volume))
    (hfin : ordinaryNorm τ (spatialGradient ψ) ≠ ⊤) :
    (Variables.ofFields p ψ).Sobolev τ := by
  have hq := smooth_spatialGradient hψ
  have hQ : (Variables.ofFields p ψ).q = spatialGradient ψ :=
    funext fun z => (spatialGradient_slice (hψ.differentiable (by simp) z)).symm
  refine ⟨hp,hQ ▸ hq.continuous.aestronglyMeasurable,hψ.continuous.aestronglyMeasurable,?_⟩
  have hmeas : AEMeasurable (fun t => eLpNorm (fun x => spatialGradient ψ (t,x)) 2 volume) τ :=
    (slice_l2_measurable hq.continuous.stronglyMeasurable volume).aemeasurable
  filter_upwards [ae_memLp_slices h₂, ae_lt_top' hmeas hfin] with t ht hs
  have hslice : ContDiff ℝ ∞ (fun x : Space => ψ (t,x)) := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hgrad : gradient (fun x : Space => ψ (t,x)) = fun x => spatialGradient ψ (t,x) :=
    funext fun x => (spatialGradient_slice (hψ.differentiable (by simp) (t,x))).symm
  apply smooth_canonical_of_radial hslice
  · rw [hgrad]
    exact ⟨(hq.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable, hs⟩
  · apply smooth_radial_memLp_of_exterior_bound hslice ht
    intro x hx
    rw [norm_div, norm_norm]
    exact div_le_self (norm_nonneg _) (by linarith)

def commutatorSource (n : ℕ) (c : SpaceTime → ℝ) (v : SpaceTime → Space) (U : Variables ℝ) : Variables ℝ :=
  Variables.ofFields (vectorFluxErrorDiv (smoothingKernel n) c v U) (scalarFluxError (smoothingKernel n) c v U)

/-- In the same smooth approximations used in the equations, the correction is
an ordinary Sobolev source. Its norm goes to zero with the same smoothing scale. -/
theorem commutatorSource_eventually_sobolev {τ : Measure ℝ} [IsFiniteMeasure τ] (hτ : τ ≤ volume)
    (U : Variables ℝ) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ ∞ c) (h₀ : ∀ z, c z ≠ 0) (hv : ContDiff ℝ ∞ v)
    (hU : MemLp (fun z => (U.p z,U.q z)) 2 volume)
    {Lv Ls : ℝ≥0} {Mv Ms : ℝ}
    (hLv : LipschitzWith Lv (fun z => vectorFluxMap (c z) (v z)))
    (hLs : LipschitzWith Ls (fun z => scalarFluxMap (c z) (v z)))
    (hMv : ∀ z, ‖vectorFluxMap (c z) (v z)‖ ≤ Mv)
    (hMs : ∀ z, ‖scalarFluxMap (c z) (v z)‖ ≤ Ms) :
    (∀ᶠ n : ℕ in atTop, (commutatorSource n c v U).Sobolev τ) ∧
      Tendsto (fun n => ordinaryNorm τ (commutatorSource n c v U).kinetic) atTop (𝓝 0) := by
  let F := fun z => (U.p z,U.q z)
  let A := fun z => vectorFluxMap (c z) (v z)
  let B := fun z => scalarFluxMap (c z) (v z)
  let G n := vectorFluxErrorDiv (smoothingKernel n) c v U
  let f n := scalarFluxError (smoothingKernel n) c v U
  have hA := vectorFluxMap_contDiff hc h₀ hv
  have hB := scalarFluxMap_contDiff hc hv
  have hAF : MemLp (fun z => A z (F z)) 2 volume :=
    field_action_memLp hA.continuous hU ((norm_nonneg _).trans (hMv 0)) hMv
  have hBbound : 0 ≤ Ms := (norm_nonneg _).trans (hMs 0)
  have hBF : MemLp (fun z => B z (F z)) 2 volume := field_action_memLp hB.continuous hU hBbound hMs
  have hg (n : ℕ) : ContDiff ℝ ∞ (G n) := by
    apply contDiff_spatialDivergence (k := ∞) _ (by simp)
    exact mollificationError_contDiff (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1 le_rfl
      hA (hU.locallyIntegrable (by norm_num)) (hAF.locallyIntegrable (by norm_num))
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    mollificationError_contDiff (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1 le_rfl
      hB (hU.locallyIntegrable (by norm_num)) (hBF.locallyIntegrable (by norm_num))
  have hL (n : ℕ) : MemLp (f n) 2 (τ.prod volume) := by
    have hm := (mollified_memLp hBF n).sub (field_action_memLp hB.continuous (mollified_memLp hU n) hBbound hMs)
    exact hm.mono_measure (Measure.prod_mono hτ le_rfl)
  obtain ⟨hGlim,hflim⟩ := acoustic_global_flux_errors_l1l2_zero U hτ
    (hc.of_le (by simp)) h₀ (hv.of_le (by simp)) hU hLv hLs hMv hMs
  constructor
  · filter_upwards [(tendsto_order.mp hflim).2 1 (by norm_num)] with n hn
    exact sobolev_of_smooth_memLp_potential (hg n).continuous.aestronglyMeasurable (hf n) (hL n)
      (hn.trans_le le_top).ne
  · have hlim := hGlim.add hflim
    rw [add_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => bot_le)
    apply Eventually.of_forall
    intro n
    have hq : (commutatorSource n c v U).q = spatialGradient (f n) :=
      funext fun z => (spatialGradient_slice ((hf n).differentiable (by simp) z)).symm
    have h := ordinary_kinetic_components_le τ (commutatorSource n c v U)
      (hg n).continuous.aestronglyMeasurable
      (hq ▸ (smooth_spatialGradient (hf n)).continuous.aestronglyMeasurable)
    rwa [hq] at h

end ChaplyginBlowup.Acoustic
