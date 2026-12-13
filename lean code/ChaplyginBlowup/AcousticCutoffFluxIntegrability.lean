import ChaplyginBlowup.AcousticActualCutoffIntegrability
import ChaplyginBlowup.AcousticWeakLocalization

/-! Joint L¹ for the actual spatial cutoff and the original two physical
fluxes on the same finite closed slab. -/

noncomputable section

open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 2200000 in
/-- The pressure, homogeneous potential, weak gradient and physical fluxes
of the actual cutoff are jointly integrable on the original time measure. -/
theorem integrable_actual_cutoff_fluxes {T : ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    {U : Variables ℝ} (hp : LocallyIntegrable U.p ((timeMeasure T).prod volume))
    (hψ : LocallyIntegrable U.potential ((timeMeasure T).prod volume))
    (hq : LocallyIntegrable U.q ((timeMeasure T).prod volume))
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let P := cutField χ U.p
    let Ψ := cutField χ U.potential
    let Q := localizedGradient χ U.potential U.q
    Integrable P μ ∧ Integrable Ψ μ ∧ Integrable Q μ ∧
      Integrable (fun z => vectorFlux (c z) (v z) (Q z) (P z)) μ ∧
      Integrable (fun z => scalarFlux (c z) (v z) (Q z) (P z)) μ := by
  intro μ P Ψ Q
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let K := tsupport χ
  let g (z : SpaceTime) := gradient χ z.2
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space).flip
  have hχC : Continuous (fun z : SpaceTime => χ z.2) := hχ.continuous.comp continuous_snd
  have hg : Continuous g := (smooth_gradient hχ).continuous.comp continuous_snd
  have hs (x : Space) (hx : x ∉ K) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hsG (x : Space) (hx : x ∉ K) : gradient χ x = 0 := by
    rw [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero]
  have hPI : Integrable P μ := integrable_of_closedSlab_compact_factor hp hχC.continuousOn hK
    (fun _ _ x hx => hs x hx)
  have hΨI : Integrable Ψ μ := integrable_of_closedSlab_compact_factor hψ hχC.continuousOn hK
    (fun _ _ x hx => hs x hx)
  have hPart : Integrable (fun z => U.potential z • g z) μ :=
    integrable_of_closedSlab_compact_operator hψ (L.continuous.comp hg).continuousOn hK
      (fun t _ x hx => by change U.potential (t,x) • gradient χ x = 0; rw [hsG x hx,smul_zero])
  have hQI : Integrable Q μ := (integrable_of_closedSlab_compact_factor hq hχC.continuousOn hK
    (fun _ _ x hx => hs x hx)).add hPart
  have hPs (t : ℝ) (x : Space) (hx : x ∉ K) : P (t,x) = 0 := by simp [P,cutField,hs x hx]
  have hQs (t : ℝ) (x : Space) (hx : x ∉ K) : Q (t,x) = 0 := by
    simp [Q,localizedGradient,hs x hx,hsG x hx]
  have hInv : ContinuousOn (fun z => (c z)⁻¹) S := hc.inv₀ (fun z hz => hn z.1 hz.1 z.2)
  have hInvQ : Integrable (fun z => (c z)⁻¹ • Q z) μ :=
    integrable_of_closedSlab_compact_operator hQI.locallyIntegrable
      (hInv.smul (continuousOn_const (c := ContinuousLinearMap.id ℝ Space))) hK
      (fun t _ x hx => by simp only [hQs t x hx,map_zero])
  have hPv : Integrable (fun z => P z • v z) μ :=
    integrable_of_closedSlab_compact_operator hPI.locallyIntegrable
      (L.continuous.comp_continuousOn hv) hK (fun t _ x hx => by simp only [hPs t x hx,map_zero])
  let M := ContinuousLinearMap.mul ℝ ℝ
  have hcP : Integrable (fun z => (c z)^3*P z) μ :=
    integrable_of_closedSlab_compact_operator hPI.locallyIntegrable
      (M.continuous.comp_continuousOn (hc.pow 3)) hK (fun t _ x hx => by simp only [hPs t x hx,map_zero])
  have hvQ : Integrable (fun z => ⟪v z,Q z⟫) μ :=
    integrable_of_closedSlab_compact_operator hQI.locallyIntegrable
      ((innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).continuous.comp_continuousOn hv) hK
      (fun t _ x hx => by simp only [hQs t x hx,map_zero])
  exact ⟨hPI,hΨI,hQI,hInvQ.sub hPv,hcP.sub hvQ⟩

end ChaplyginBlowup.Acoustic
