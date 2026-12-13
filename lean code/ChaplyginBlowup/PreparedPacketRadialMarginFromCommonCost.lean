import ChaplyginBlowup.PreparedPacketRadialMarginAtLogGate
import ChaplyginBlowup.PreparedPacketRadialCommonCost

/-! Take the radial remainder frequency from finite coefficient costs of
the same prefix. The leading packet and the parent retain their own reserves. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option synthInstance.maxHeartbeats 750000 in
set_option maxRecDepth 8500 in
set_option maxHeartbeats 18000000 in
set_option linter.unusedVariables false in
theorem ClosedSoundProfilePrefix.preparedRadialMargin_of_commonCost : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead Cmass ε : ℝ}
      {N : ℕ} (hN : 2 ≤ N) {X normal A v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
      {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • A z.1,0)))
      (hT : 0 < T) (ha : 1 < a) (ha' : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 1 ≤ freq)
      (hd : 0 < d) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
      (hV : 0 ≤ V) (hKc : 0 ≤ Kc) (hDₐ : 0 ≤ Dₐ) (hDφ : 0 ≤ Dφ) (hF : 0 ≤ F)
      (hAl : 0 ≤ Alead) (hMass : 0 ≤ Cmass) (hε : 0 < ε)
      {Ξ Vlog UA LradData Λ : ℝ} (hΞ : 1 ≤ Ξ) (hU : 1 ≤ Vlog) (hAU : UA ≤ Vlog)
      (hPeakU : Peak ≤ Real.exp Vlog) (hCommon : P.CommonCostBound Vlog UA)
      (hUcost : Vlog ≤ LradData*Ξ)
      (Y : SpaceTime → Space) (hL : 0 ≤ L) (hr : 0 < (ℓ/2)*L) (hK : K ⊆ Metric.closedBall 0 (ℓ/2))
      (hXY : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x)
      (hX : ∀ (t : Icc (0:ℝ) T) y, ‖X (t,y)‖ ≤ L*‖y‖)
      (c₁ : SpaceTime → ℝ) (v₁ : SpaceTime → Space) (Q : SoundProfile)
      (B : ℝ → ℝ) (hB : Measurable B) (hBM : AntitoneOn B (Ioi 0)) (hB₀ : ∀ y, 0 ≤ B y),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let r := (ℓ/2)*L
      let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
      let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
      let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
      let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
      let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
      let E₀ := 2*(F*Dₐ)+15*C*(1+Dφ)+Cmass/d
      let Gphys := 5+(1+V+Kc)/d+Kc*(1+V)/d^2
      let M₀ := Gphys*H
      let E := E₀*freq⁻¹
      let M := M₀*(freq^2)⁻¹
      let μ := (volume : Measure ℝ).restrict (Ioi 0)
      let W := (ENNReal.ofReal T)^(3/4:ℝ)
      let budget (J : ℝ → ℝ) := eLpNorm J 1 μ+W*eLpNorm J 4 μ
      let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
      let Btail := ENNReal.ofReal (R*(1+(a-1)⁻¹))+W*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
      let χ := (Iio (2*r)).indicator (fun _ : ℝ => (1:ℝ))
      let D := B+((Alead+E) • χ+M • radialPowerEnvelope a R)
      let Spkt := 2*r+T^(3/4:ℝ)*(2*r)^(1/4:ℝ)
      let Stail := R*(1+(a-1)⁻¹)+T^(3/4:ℝ)*(R*(1+(4*a-1)⁻¹))^(1/4:ℝ)
      let G₀ := 3+15*(‖soundFibreEquiv.symm.toContinuousLinearMap‖*N*(1+8*N))+72*C₀*N
      let Crad := 6+(3:ℝ)^16+Real.log G₀
      EqOn (fun z => (v₁ z,c₁ z)) U S →
      (∀ z ∈ S, DifferentiableAt ℝ v₁ z ∧ DifferentiableAt ℝ c₁ z) →
      EqOn (fun z => freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z)) (Q ∘ phaseGraph freq φ) S →
      (∀ z ∈ S, |(Q (phaseGraph freq φ z)).snd| ≤ Cmass) →
      EqOn (soundResidual v c) 0 S →
      (∀ z ∈ S, DifferentiableAt ℝ c z ∧ DifferentiableAt ℝ v z ∧ d ≤ c z ∧ d ≤ c₁ z ∧
        ‖v z‖ ≤ V ∧ ‖v₁ z‖ ≤ V ∧ ‖fderiv ℝ c z‖ ≤ Kc) →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, ‖x‖ ≤ r →
        let z : SpaceTime := (t,x)
        DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ f (freq*φ z) ∧
        ‖fderiv ℝ A z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧ |f (freq*φ z)| ≤ F ∧
        2*(|deriv f (freq*φ z)| * ‖A z‖*‖fderiv ℝ φ z‖) ≤ Alead) →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ B ‖x‖) →
      budget B ≤ ENNReal.ofReal (ε/2) →
      ENNReal.ofReal Alead*Bpkt ≤ ENNReal.ofReal (ε/8) →
      (F*Dₐ ≤ Real.exp Vlog ∧ 1+Dφ ≤ Real.exp Vlog ∧ Cmass/d ≤ Real.exp Vlog ∧
        Gphys ≤ Real.exp Vlog ∧ Spkt ≤ Real.exp Vlog ∧ Stail ≤ Real.exp Vlog) →
      Real.log (ε/8)⁻¹ ≤ Λ*Ξ → (1+Crad*LradData+Λ)*Ξ ≤ Real.log freq →
      Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ y, 0 ≤ D y) ∧
        (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c₁ v₁ (t,x) i ≤ D ‖x‖) ∧
        budget D ≤ ENNReal.ofReal (3*ε/4) := by
  obtain ⟨C₀,hC₀,cover⟩ := ClosedSoundProfilePrefix.preparedRadialMargin_of_logGate
  refine ⟨C₀,hC₀,?_⟩
  intro T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead Cmass ε N hN X normal A v K c φ f amp P hT ha ha' hR hf
    hd hPeak hAmp hV hKc hDₐ hDφ hF hAl hMass hε Ξ Ucost UA LradData Λ hΞ hU hAU hPeakU hCommon hUcost
    Y hL hr hK hXY hX c₁ v₁ Q B hB hBM hB₀ S r U Bword Bflow C H E₀ Gphys M₀ E M μ W budget Bpkt Btail χ D
    Spkt Stail G₀ Crad hAgree hDiff hJet hQ hExact hField hWave hParent hBase hLead hCosts hInv hLog
  rcases hCosts with ⟨hFd,hPhi,hCd,hG,hPkt,hTail⟩
  have ha₁ : 0 ≤ a-1 := sub_nonneg.mpr ha.le
  have ha₄ : 0 ≤ 4*a-1 := by linarith only [ha]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hr₀ : 0 ≤ r := hr.le
  have hT₀ : 0 ≤ T := hT.le
  have hSpkt : 0 ≤ Spkt := by dsimp only [Spkt]; positivity
  have hStail : 0 ≤ Stail := by dsimp only [Stail]; positivity
  have hRad := @ClosedSoundProfilePrefix.radialRemainderCosts_le_exp
    T a R Peak Ucost UA C₀ (F*Dₐ) Dφ (Cmass/d) Gphys Spkt Stail N X normal K (fun z => (v z,c z))
      φ amp (fun z => (f z.2 • A z.1,0)) P hU hAU hPeakU hC₀.le hCommon hDφ hSpkt hStail
      hFd hPhi hCd hG hPkt hTail
  have hG₀ : 1 ≤ G₀ := by
    have hLeft : 0 ≤ 15*(‖soundFibreEquiv.symm.toContinuousLinearMap‖*N*(1+8*N)) := by positivity
    have hRight : 0 ≤ 72*C₀*N := by positivity
    dsimp only [G₀]
    linarith only [hLeft,hRight]
  have hCrad : 0 ≤ Crad := by
    dsimp only [Crad]
    have hLog₀ := Real.log_nonneg hG₀
    positivity
  have hPrice : E₀*Spkt+M₀*Stail ≤ Real.exp ((Crad*LradData)*Ξ) := hRad.trans (Real.exp_le_exp.mpr (by
    rw [mul_assoc]
    simpa only [Crad, G₀, mul_assoc] using mul_le_mul_of_nonneg_left hUcost hCrad))
  exact @cover T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead Cmass ε N hN X normal A v K c φ f amp P
    hT ha ha' hR hf hd hPeak hAmp hV hKc hDₐ hDφ hF hAl hMass hε Ξ (Crad*LradData) Λ hΞ
    Y hL hr hK hXY hX c₁ v₁ Q B hB hBM hB₀ hAgree hDiff hJet hQ hExact hField hWave hParent hBase hLead
    hPrice hInv hLog

end ChaplyginBlowup.Acoustic
