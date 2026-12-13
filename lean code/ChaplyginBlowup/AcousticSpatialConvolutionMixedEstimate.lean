import ChaplyginBlowup.AcousticFiniteCompactMixedEstimate
import ChaplyginBlowup.AcousticClosedMixedSourceWork

/-! Apply the finite compact estimate to the actual time traces and
canonical forcing of one pure spatial approximation. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 4800000 in
/-- The original subsonic constants control the same approximate solution
on the fixed physical slab, with its true pressure and potential sources. -/
theorem spatialConvolution_mixed_estimate_of_laws {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {T : ℝ} (hT : 0 < T) (P Ψ : Trace T ScalarL2) (κ : ScalarTest)
      {K : Set Space}, IsCompact K →
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ K → P t x = 0) →
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ K → Ψ t x = 0) →
    ∀ {c G f : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ},
      Measurable c → ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, v (t,-x) = -v (t,x)) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
    ∀ F W : Variables ℝ,
      let τ := timeMeasure T
      F.Sobolev τ → W.Sobolev τ →
      ordinaryNorm τ F.kinetic ≠ ⊤ → sourceNorm τ W.kinetic ≠ ⊤ →
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
        G (t,x) = (F+W).p (t,x) ∧ gradient (fun y => f (t,y)) x = (F+W).q (t,x) ∧
          f (t,x) = (F+W).potential (t,x)) →
      let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le P z.1 y) z.2
      let ψ (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Ψ z.1 y) z.2
      let U := Variables.ofFields p ψ
      let V := Variables.ofFields G f
      let E (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) (U.q (t,x)) (U.p (t,x))
      let rate (t : ℝ) := ∫ x,
        coefficientRate (c (t,x)) (deriv (fun s => c (s,x)) t) (deriv (fun s => v (s,x)) t) (U.q (t,x)) (U.p (t,x)) +
          energyWork c v U V (t,x)
      (∀ t ∈ Icc 0 T, (∫ r in 0..t, rate r) = E t-E 0) →
      (∀ R : ℝ, 0 < R →
        let M (t : ℝ) := ∫ x, radialWeight R x*(p (t,x)*dilation (fun y => ψ (t,y)) x)
        let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p (z.1,x))
          (fun x => ψ (z.1,x)) (fun x => v (z.1,x)) z.2
        bulkMass τ R c U+surfaceMass τ R c U ≤ ‖M 0‖ₑ+‖M T‖ₑ+
          ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R U V (t,x)‖ₑ) ∂volume ∂τ) →
      (⨆ t : Icc 0 T, kineticL2 p ψ t)+localEnergy τ U.size ≤ ENNReal.ofReal C*
        (kineticL2 p ψ 0+(ordinaryNorm τ F.kinetic+sourceNorm τ W.kinetic)) := by
  obtain ⟨δ,C,hδ,hC,hEstimate⟩ := finite_compact_mixed_estimate_from_balances h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T hT P Ψ κ K hK hPs hΨs c G f v B mc hc hv hb ho hDt hDx hm hn hSmall F W τ
    hF hW hFfin hWfin hRep p ψ U V E rate hEnergy hRad
  obtain ⟨hS,hU,hp,hq,hψ,hSupp,hSmooth⟩ := spatialConvolution_acoustic_state_readout hT.le P Ψ κ hK hPs hΨs
  obtain ⟨hEnergy',hRad'⟩ := closed_mixed_laws_of_source_components hT.le F W hRep hEnergy hRad
  exact hEstimate hT mc hc hv hb ho hDt hDx hm hn hSmall F W hU hF hW hFfin hWfin hp hq hψ
    (fun t _ => (hSmooth t).2.2.1) ⟨_,hS,hSupp⟩ hEnergy' hRad'

end ChaplyginBlowup.Acoustic
