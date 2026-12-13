import ChaplyginBlowup.AcousticActualCutoffSystem
import ChaplyginBlowup.AcousticPhysicalCutoffTraces
import ChaplyginBlowup.AcousticWeakMollifiedEnergy
import ChaplyginBlowup.AcousticWeakMollifiedPositiveCosts
import ChaplyginBlowup.AcousticMollifiedTraceForcing
import ChaplyginBlowup.AcousticMollifiedCutoffKineticTrace

/-! The same closed cutoff traces work for every actual spatial smoothing
and for every choice of the radial multiplier. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian ChaplyginBlowup.Dyadic

set_option maxHeartbeats 6000000 in
/-- Choose the closed cutoff traces once for every spatial smoothing
index and every multiplier radius. Their strong kinetic convergence,
all closed energy increments and the radial costs are on the same
physical weak solution and use the actual split sources. -/
theorem exists_acoustic_cutoff_spatial_laws_same_traces {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {U F W : Variables ℝ}
    (hP : WeakBalanceOn (Ioo 0 T) U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) (F.p+W.p))
    (hΨ : WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+(F.potential+W.potential) z))
    (hU : U.Sobolev (timeMeasure T)) (hF : F.Sobolev (timeMeasure T)) (hW : W.Sobolev (timeMeasure T))
    (hUp : MemLp U.p 2 ((timeMeasure T).prod volume)) (hUq : MemLp U.q 2 ((timeMeasure T).prod volume))
    (hFO : ordinaryNorm (timeMeasure T) F.kinetic ≠ ⊤) (hWA : sourceNorm (timeMeasure T) W.kinetic ≠ ⊤)
    (mc : Measurable c) (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, 0 < c (t,x))
    (P : Trace T ScalarL2) (Ψ : Trace T Potential) (Q : Trace T SpatialL2)
    (hHom : ∀ t, (Ψ t,Q t) ∈ homogeneousSpace (volume : Measure Space))
    (hPt : ∀ᵐ t ∂timeMeasure T, (fun x => U.p (t,x)) =ᵐ[volume] (traceExtension hT.le P t : ScalarL2))
    (hΨt : ∀ᵐ t ∂timeMeasure T, (fun x => U.potential (t,x)) =ᵐ[volume] (traceExtension hT.le Ψ t : Potential))
    (hQt : ∀ᵐ t ∂timeMeasure T, (fun x => U.q (t,x)) =ᵐ[volume] (traceExtension hT.le Q t : SpatialL2))
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) :
    let τ := timeMeasure T
    let G₀ := cutPressureSourceOfWeakGradient χ c U F.p v
    let G₁ := cutField χ W.p
    let f₀ := cutPotentialSource χ U.potential F.potential v
    let f₁ := cutField χ W.potential
    let A (z : SpaceTime) := vectorFlux (c z) (v z)
      (localizedGradient χ U.potential U.q z) (cutField χ U.p z)
    let B (z : SpaceTime) := scalarFlux (c z) (v z)
      (localizedGradient χ U.potential U.q z) (cutField χ U.p z)
    ∃ Pχ Ψχ : Trace T ScalarL2, ∃ Qχ : Trace T SpatialL2,
      (P (leftEndpoint hT.le) = 0 → Pχ (leftEndpoint hT.le) = 0) ∧
      (Ψ (leftEndpoint hT.le) = 0 → Ψχ (leftEndpoint hT.le) = 0) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ tsupport χ → Pχ t x = 0 ∧ Ψχ t x = 0) ∧
      (∀ᵐ t ∂τ, (fun x => cutField χ U.p (t,x)) =ᵐ[volume] traceToLp hT.le Pχ t) ∧
      (∀ᵐ t ∂τ, (fun x => cutField χ U.potential (t,x)) =ᵐ[volume] traceToLp hT.le Ψχ t) ∧
      (∀ᵐ t ∂τ, (fun x => localizedGradient χ U.potential U.q (t,x)) =ᵐ[volume] traceToLp hT.le Qχ t) ∧
      Tendsto (fun n => spatialMollifiedTrace n Pχ) atTop (𝓝 Pχ) ∧
      Tendsto (fun n => spatialMollifiedTrace n Qχ) atTop (𝓝 Qχ) ∧
      ∀ n : ℕ,
      let κ := spatialSmoothingTest n
      let J {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : SpaceTime → E) (t : ℝ) :=
        spatialConvolution κ (fun y => D (t,y))
      let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Pχ z.1 y) z.2
      let ψ (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Ψχ z.1 y) z.2
      let q (t : ℝ) := gradient (fun x => ψ (t,x))
      let Aδ (t : ℝ) (x : Space) := vectorFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x))
      let Bδ (t : ℝ) (x : Space) := scalarFlux (c (t,x)) (v (t,x)) (q t x) (p (t,x))
      let G (z : SpaceTime) := divergence (J A z.1) z.2 + J (G₀+G₁) z.1 z.2-divergence (Aδ z.1) z.2
      let f (z : SpaceTime) := J (B+(f₀+f₁)) z.1 z.2 - Bδ z.1 z.2
      let E (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) (q t x) (p (t,x))
      let e (t : ℝ) := ∫ x, coefficientRate (c (t,x)) (deriv (fun r => c (r,x)) t)
        (deriv (fun r => v (r,x)) t) (q t x) (p (t,x)) +
        ⟪Aδ t x,gradient (fun y => f (t,y)) x⟫ + Bδ t x*G (t,x)
      (∀ t : Icc (0:ℝ) T,
        ((spatialMollifiedTrace n Pχ t : Space → ℝ) =ᵐ[volume] fun x => p (t,x)) ∧
        ((spatialMollifiedTrace n Qχ t : Space → Space) =ᵐ[volume] q t)) ∧
      (Integrable e τ ∧ ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
        (∫ t in a..b, e t) = E b-E a) ∧
      (∀ R : ℝ, 0 < R →
        let M (t : ℝ) := ∫ x, radialWeight R x * (p (t,x)*dilation (fun y => ψ (t,y)) x)
        let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p (z.1,x))
          (fun x => ψ (z.1,x)) (fun x => v (z.1,x)) z.2
        bulkMass τ R c (.ofFields p ψ) + surfaceMass τ R c (.ofFields p ψ) ≤ ‖M 0‖ₑ+‖M T‖ₑ+
          ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R (.ofFields p ψ) (.ofFields G f) (t,x)‖ₑ) ∂volume ∂τ) ∧
      (∀ᵐ t ∂τ, (∀ x, G (t,x) = (J G₀ t x + divergence (J A t - Aδ t) x) + J G₁ t x) ∧
        (∀ x, f (t,x) = (J f₀ t x + (J B t x - Bδ t x)) + J f₁ t x)) := by
  intro τ G₀ G₁ f₀ f₁ A B
  have hn' : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0 := fun t ht x => (hn t ht x).ne'
  obtain ⟨hPC,hΨC,hPi,hΨi,hQi,hAi,hBi,hG₀i,hG₁i,hf₀i,hf₁i⟩ :=
    weak_acoustic_cut_mixed_sources_of_original_norms hT hP hΨ hU hF hW hUp hUq hFO hWA
      hc hn' hv.continuousOn hχ hK
  obtain ⟨Pχ,Ψχ,Qχ,hCut,hs,hMoll,hPlim,hQlim⟩ :=
    exists_spatialMollified_cutoffKineticTraces P Ψ Q hHom hχ hK
  have hPc := cutoffTrace_ae hT.le P Pχ hPt (fun t => (hCut t).1)
  have hΨc := cutoffTrace_ae hT.le Ψ Ψχ hΨt (fun t => (hCut t).2.1)
  have hQc : ∀ᵐ t ∂τ, (fun x => localizedGradient χ U.potential U.q (t,x)) =ᵐ[volume] traceToLp hT.le Qχ t := by
    filter_upwards [hQt,hΨt,traceToLp_ae hT.le Qχ] with t hqt hψt hQχt
    let s := projIcc 0 T hT.le t
    change traceToLp hT.le Qχ t = Qχ s at hQχt
    rw [hQχt]
    filter_upwards [hqt,hψt,(hCut s).2.2] with x hqx hψx hx
    change χ x • U.q (t,x)+U.potential (t,x) • gradient χ x = Qχ s x
    rw [hx,hqx,hψx]
    rfl
  refine ⟨Pχ,Ψχ,Qχ,cutoffTrace_zero P Pχ (fun t => (hCut t).1) _,
    cutoffTrace_zero Ψ Ψχ (fun t => (hCut t).2.1) _,hs,hPc,hΨc,hQc,hPlim,hQlim,?_⟩
  intro n κ J
  have hPs (t : Icc (0:ℝ) T) : ∀ᵐ x ∂volume, x ∉ tsupport χ → Pχ t x = 0 :=
    (hs t).mono fun x hx hxK => (hx hxK).1
  have hΨs (t : Icc (0:ℝ) T) : ∀ᵐ x ∂volume, x ∉ tsupport χ → Ψχ t x = 0 :=
    (hs t).mono fun x hx hxK => (hx hxK).2
  have hG := hG₀i.add hG₁i
  have hf := hBi.add (hf₀i.add hf₁i)
  have hE := hPC.energy_integral_spatialConvolution_subintervals hT κ hΨC Pχ Ψχ hPc hΨc hPi hΨi
    hAi hG hf hK.isCompact hPs hΨs hc hv hn'
  have hRad (R : ℝ) (hR : 0 < R) := hPC.positive_costs_spatialConvolution hT hR κ hΨC Pχ Ψχ hPc hΨc hPi hΨi
    hAi hG hf hK.isCompact hPs hΨs mc hc hv hn
  refine ⟨?_,hE,hRad,?_⟩
  · intro t
    have ht' : projIcc 0 T hT.le (t:ℝ) = t := projIcc_of_mem hT.le t.property
    simpa only [traceExtension,ht'] using hMoll n t
  have ht : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hCoeff : ∀ᵐ t ∂τ, ContDiff ℝ 1 (fun x => c (t,x)) ∧ (∀ x, c (t,x) ≠ 0) ∧
      ContDiff ℝ 1 (fun x => v (t,x)) := by
    filter_upwards [ht] with t ht'
    have hct : ContDiff ℝ 1 (fun x => c (t,x)) := contDiffOn_univ.mp <|
      hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht',trivial⟩)
    have hvt : ContDiff ℝ 1 (fun x => v (t,x)) := contDiffOn_univ.mp <|
      hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht',trivial⟩)
    exact ⟨hct,hn' t ht',hvt⟩
  apply hU.spatialConvolution_cutoffTrace_forcing hT.le Pχ Ψχ κ hχ hPc hΨc
    (c := c) (v := v) (G := G₀) (H := G₁) (f := f₀) (g := f₁) hCoeff
  · filter_upwards [hPi.prod_right_ae,hQi.prod_right_ae,hAi.prod_right_ae,hBi.prod_right_ae] with t hp hq ha hb
    exact ⟨hp.locallyIntegrable,hq.locallyIntegrable,ha.locallyIntegrable,hb.locallyIntegrable⟩
  · filter_upwards [hf₀i.prod_right_ae,hf₁i.prod_right_ae,hG₀i.prod_right_ae,hG₁i.prod_right_ae] with t hf₀ hf₁ hG₀ hG₁
    exact ⟨hf₀.locallyIntegrable,hf₁.locallyIntegrable,hG₀.locallyIntegrable,hG₁.locallyIntegrable⟩

end ChaplyginBlowup.Acoustic
