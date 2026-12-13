import ChaplyginBlowup.ManuscriptNewtonLowBudget
import ChaplyginBlowup.ManuscriptNewtonOffShellBudget
import ChaplyginBlowup.ClosedSpatialTraceJetIdentity

/-! Enlarge the low physical parameter once and use the same mass and
momentum residual traces in both the Chapter 3 inverse and the Newton bound. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option maxHeartbeats 18000000 in
theorem exists_manuscriptNewtonTrialBackgroundBudget
    (b : ℕ) (hb : 3 ≤ b) (dLow : ℝ) :
    let a₀ := 2*(b+3)+1+⌈dLow⌉₊
    let dBg := 8+2*a₀
    ∃ Cbg : ℝ, 0 < Cbg ∧
      ∀ {T P₀ G B C A : ℝ} (hT : 0 < T), 2 ≤ P₀ → 1 ≤ G →
      Real.log P₀ ≤ B*G → A ≤ Real.exp (C*G) → 1+T+T⁻¹ ≤ P₀^dLow →
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (F : SpaceTime → Space),
      ContDiff ℝ 2 c → ContDiff ℝ 2 v →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => F (t,x))) →
      (∀ (t : Icc (0:ℝ) T) x, F (t,x) = -(soundResidual v c (t,x)).1) →
      (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P₀⁻¹ P₀) →
      ∀ (V V₁ : List Space → Trace T EnergySpace)
        (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V₁ w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Γ w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Ebg w t)) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x)) →
      (∀ t, (V₁ [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0)) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (V w)) (V₁ w t) (Icc 0 T) t) →
      let ρ (z : SpaceTime) := (c z)⁻¹
      let γ := relativeMassResidual ρ v
      let e := momentumResidual ρ v
      (∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T →
        (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
      (∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T →
        (Ebg [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
          fun x => spatialOperatorEntries (velocityJacobian e (t,x))) →
      ENNReal.ofReal (1+angularFourierFactor*‖spatialSobolevTraceSize V (b+6)‖+
        angularFourierFactor*‖residualPairSobolevTraceSize (b+3) Γ Ebg‖)+
        eLpNorm e ⊤ (slabVolume T) ≤ ENNReal.ofReal (P₀^dLow) →
      ‖spatialSobolevTraceSize V (b+2)‖ ≤ A → ‖spatialSobolevTraceSize V₁ b‖ ≤ A →
      ∃ P : ℝ, P₀ ≤ P ∧ Real.log P ≤ max B C*G ∧ A ≤ P^a₀ ∧ Real.sqrt T ≤ P^a₀ ∧
        (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) V Γ Ebg ≤ P^a₀ ∧
        ∀ n, b ≤ n → weightedInverseBackgroundSobolevNorm n V Γ Ebg ≤
          Cbg*P^(dBg*(n+1)^2)*Real.exp (127*((n:ℝ)+1)^3)*
            (1+‖spatialSobolevTraceSize V (n+2)‖+‖spatialSobolevTraceSize V₁ (n+1)‖) := by
  intro a₀ dBg
  obtain ⟨Cbg,hCbg,hTraces⟩ := exists_manuscriptOffShellNewtonTraces_with_order_budget b a₀ hb
  refine ⟨Cbg,hCbg,?_⟩
  intro T P₀ G B C A hT hP₀ hG hLog hA hTime c v F hc hv hcS hvS hFS hForce hRange
    V V₁ Γ Ebg hV hV₁ hΓ hE hVRep hV₁Rep hVt ρ γ e hΓRep hERep hLow hVLow hVRate
  obtain ⟨P,hP₀P,hPLog,hAP,hTP,hFixed⟩ :=
    exists_manuscriptNewton_order_budget hT hP₀ hG hLog hA hTime b V Γ Ebg e hLow
  have hP : 2 ≤ P := hP₀.trans hP₀P
  have hPP : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P := by
    intro t x
    exact ⟨((inv_le_inv₀ (zero_lt_two.trans_le hP) (zero_lt_two.trans_le hP₀)).mpr hP₀P).trans (hRange t x).1,
      (hRange t x).2.trans hP₀P⟩
  have hDiff (t : Icc (0:ℝ) T) x : DifferentiableAt ℝ c (t,x) ∧ DifferentiableAt ℝ v (t,x) :=
    ⟨hc.differentiable (by norm_num) _,hv.differentiable (by norm_num) _⟩
  have hZ (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x)) :=
    energyPairMap.contDiff.comp (((hcS t).sub contDiff_const).prodMk (hvS t))
  have hRes (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => (soundResidual v c (t,x)).1) := by
    have h : (fun x => (soundResidual v c (t,x)).1) = fun x => -F (t,x) :=
      funext fun x => neg_eq_iff_eq_neg.mp (hForce t x).symm
    rw [h]
    exact (hFS t).neg
  have hVLo : ‖spatialSobolevTraceSize V (b+1)‖ ≤ P^a₀ :=
    (norm_spatialSobolevTraceSize_monotone V (by omega)).trans (hVLow.trans hAP)
  obtain ⟨Γ',E',hΓ',hE',hΓRep',hERep',hHigh⟩ :=
    hTraces hT hP c v V V₁ hDiff hcS hZ hRes hPP hV hV₁ hVRep hV₁Rep hVt hVLo (hVRate.trans hAP)
  have hSameΓ : Γ' = Γ := closedSpatialTraceJets_eq_of_interiorRepresentative hT Γ' Γ γ hΓ' hΓ
    (fun t _ => hΓRep' t) hΓRep
  have hSameE : E' = Ebg := closedSpatialTraceJets_eq_of_interiorRepresentative hT E' Ebg
    (fun z => spatialOperatorEntries (velocityJacobian e z)) hE' hE (fun t _ => hERep' t) hERep
  rw [hSameΓ,hSameE] at hHigh
  exact ⟨P,hP₀P,hPLog,hAP,hTP,hFixed,hHigh⟩

end ChaplyginBlowup.Acoustic
