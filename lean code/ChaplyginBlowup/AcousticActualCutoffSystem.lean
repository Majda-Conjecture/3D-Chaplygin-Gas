import ChaplyginBlowup.AcousticCutoffFluxIntegrability
import ChaplyginBlowup.AcousticCutoffSourceIntegrability
import ChaplyginBlowup.AcousticPotentialLocal

/-! Construct the actual compact weak system from the two original source
norms and the same physical solution on the finite closed slab. -/

noncomputable section

open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 3800000 in
/-- The original weak acoustic equations and their actual ordinary and
annular source norms give the localized weak equations and all the joint
L¹ rates needed for a pure spatial convolution on the original slab. -/
theorem weak_acoustic_cut_mixed_sources_of_original_norms {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {U F W : Variables ℝ}
    (hP : WeakBalanceOn (Ioo 0 T) U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) (F.p+W.p))
    (hΨ : WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+(F.potential+W.potential) z))
    (hU : U.Sobolev (timeMeasure T)) (hF : F.Sobolev (timeMeasure T)) (hW : W.Sobolev (timeMeasure T))
    (hUp : MemLp U.p 2 ((timeMeasure T).prod volume)) (hUq : MemLp U.q 2 ((timeMeasure T).prod volume))
    (hFO : ordinaryNorm (timeMeasure T) F.kinetic ≠ ⊤) (hWA : sourceNorm (timeMeasure T) W.kinetic ≠ ⊤)
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (hv : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) :
    let I := Ioo (0:ℝ) T
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let P := cutField χ U.p
    let Ψ := cutField χ U.potential
    let Q := localizedGradient χ U.potential U.q
    let A (z : SpaceTime) := vectorFlux (c z) (v z) (Q z) (P z)
    let B (z : SpaceTime) := scalarFlux (c z) (v z) (Q z) (P z)
    let G₀ := cutPressureSourceOfWeakGradient χ c U F.p v
    let G₁ := cutField χ W.p
    let f₀ := cutPotentialSource χ U.potential F.potential v
    let f₁ := cutField χ W.potential
    WeakBalanceOn I P A (G₀+G₁) ∧
    WeakBalanceOn I Ψ 0 (B+(f₀+f₁)) ∧
    Integrable P μ ∧ Integrable Ψ μ ∧ Integrable Q μ ∧ Integrable A μ ∧ Integrable B μ ∧
    Integrable G₀ μ ∧ Integrable G₁ μ ∧ Integrable f₀ μ ∧ Integrable f₁ μ := by
  intro I μ P Ψ Q A B G₀ G₁ f₀ f₁
  let O : Set SpaceTime := Prod.fst ⁻¹' I
  let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure,Real.volume_Ioc]⟩
  have hUp' := hUp.locallyIntegrable (by norm_num)
  have hUq' := hUq.locallyIntegrable (by norm_num)
  have hUψ := hU.potential_locallyIntegrable hUq
  obtain ⟨hGp,_,hfp⟩ := hF.locallyIntegrable_rate_fields (Or.inl hFO)
  obtain ⟨hHp,_,hgp⟩ := hW.locallyIntegrable_rate_fields (Or.inr hWA)
  obtain ⟨hPI,hΨI,hQI,hAI,hBI⟩ := integrable_actual_cutoff_fluxes hc.continuousOn hv hn hUp' hUψ hUq' hχ hK
  obtain ⟨hRaw,hG₀,hG₁,hf₀,hf₁⟩ := integrable_actual_cutoff_sources hT hc hn hv hUp' hUψ hUq'
    hGp hHp hfp hgp hχ hK
  have hO : O = I ×ˢ (univ : Set Space) := by ext z; simp [O]
  have hμ : (volume : Measure SpaceTime).restrict O = μ := by
    change ((volume : Measure ℝ).prod (volume : Measure Space)).restrict O = _
    rw [hO,← Measure.prod_restrict,Measure.restrict_univ,restrict_Ioo_eq_restrict_Ioc]
  have hLoc {u : SpaceTime → ℝ} (h : LocallyIntegrable u μ) :
      LocallyIntegrableOn u O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hμ ▸ h)
  have hSub : O ⊆ Icc 0 T ×ˢ (univ : Set Space) := by
    rw [hO]
    exact prod_mono Ioo_subset_Icc_self Subset.rfl
  have hAc (i : Fin 3) : LocallyIntegrableOn (fun z => A z i) O volume :=
    hLoc (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).integrable_comp hAI).locallyIntegrable)
  obtain ⟨hPC,hΨC⟩ := weak_acoustic_cut_mixed_sources hP hΨ hU hUq hχ (hc.mono hSub)
    (fun z hz => hn z.1 (hSub hz).1 z.2) (hLoc hUp') hAc (hLoc hRaw.locallyIntegrable)
  exact ⟨hPC,hΨC,hPI,hΨI,hQI,hAI,hBI,hG₀,hG₁,hf₀,hf₁⟩

end ChaplyginBlowup.Acoustic
