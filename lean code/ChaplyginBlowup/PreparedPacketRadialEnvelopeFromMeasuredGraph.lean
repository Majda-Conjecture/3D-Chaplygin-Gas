import ChaplyginBlowup.PreparedPacketRadialMarginFromCommonCost
import ChaplyginBlowup.PreparedPacketClosedRadialFieldInputs
import ChaplyginBlowup.PreparedPacketClosedResidualReadout

/-! The radial condition for any representative of one completed packet
follows from its measured mass residual and the exact parent's state.
The leading support payment and the parent envelope use the same flow. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option synthInstance.maxHeartbeats 900000 in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 24000000 in
set_option linter.unusedVariables false in
theorem ClosedSoundProfilePrefix.exists_radialEnvelope_of_measuredGraph : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R ℓ L freq d cUpper ν e P₀ Kc Peak Dₐ Dφ F Alead ε : ℝ}
      {N : ℕ} (hN : 2 ≤ N) {X normal A v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
      {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • A z.1,0)))
      (hT : 0 < T) (ha : 1 < a) (ha' : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 1 ≤ freq)
      (hd : 0 < d) (hν : 0 ≤ ν) (he : 0 ≤ e) (hdcap : d⁻¹ ≤ P₀) (hDcap : cUpper ≤ P₀)
      (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
      (hDₐ : 0 ≤ Dₐ) (hDφ : 0 ≤ Dφ) (hF : 0 ≤ F) (hAl : 0 ≤ Alead) (hε : 0 < ε)
      {Ξ Vlog UA LradData Λ : ℝ} (hΞ : 1 ≤ Ξ) (hU : 1 ≤ Vlog) (hAU : UA ≤ Vlog)
      (hPeakU : Peak ≤ Real.exp Vlog) (hCommon : P.CommonCostBound Vlog UA)
      (hUcost : Vlog ≤ LradData*Ξ)
      (Y : SpaceTime → Space) (hL : 0 ≤ L) (hr : 0 < (ℓ/2)*L) (hK : K ⊆ Metric.closedBall 0 (ℓ/2))
      (hXY : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x)
      (hX : ∀ (t : Icc (0:ℝ) T) y, ‖X (t,y)‖ ≤ L*‖y‖)
      (Benv : ℝ → ℝ) (hB : Measurable Benv) (hBM : AntitoneOn Benv (Ioi 0))
      (hB₀ : ∀ y, 0 ≤ Benv y) (C B Hparent : ℕ → ℝ),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let r := (ℓ/2)*L
      let old (z : SpaceTime) : SoundState := (v z,c z)
      let Z (z : SpaceTime) : SoundState := old z+∑ i ∈ Icc 1 N, (freq⁻¹)^i •
        (P.mean i z+P.oscillation i (phaseGraph freq φ z))
      let J (A : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1
        (profileSoundFibre A) j t m
      let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
      let Sc (j : ℕ) := Hparent j+∑ i ∈ Icc 1 N, wt i j
      let Rc (j : ℕ) := ∑ k ∈ Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
      let HC := (∑ j ∈ range 4, Sc j)+(∑ j ∈ range 3, |Rc j|)
      let Cmass := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(HC*weight 1 P.A P.r)
      let Bword := 1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, wt i j
      let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
      let V := ν*cUpper
      let Gphys := 5+(1+V+Kc)/d+Kc*(1+V)/d^2
      let μ := (volume : Measure ℝ).restrict (Ioi 0)
      let W := (ENNReal.ofReal T)^(3/4:ℝ)
      let budget (D : ℝ → ℝ) := eLpNorm D 1 μ+W*eLpNorm D 4 μ
      let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
      let Spkt := 2*r+T^(3/4:ℝ)*(2*r)^(1/4:ℝ)
      let Stail := R*(1+(a-1)⁻¹)+T^(3/4:ℝ)*(R*(1+(4*a-1)⁻¹))^(1/4:ℝ)
      let G₀ := 3+15*(‖soundFibreEquiv.symm.toContinuousLinearMap‖*N*(1+8*N))+72*C₀*N
      let Crad := 6+(3:ℝ)^16+Real.log G₀
      ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S →
      EqOn normal (spatialGradient φ) Si →
      EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
      (∀ j ≤ 2, 0 ≤ C j ∧ 0 ≤ B j) → (∀ j ≤ 3, 0 ≤ Hparent j) →
      (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
      (∀ (t : I) j, j ≤ 2 → ∀ m x,
        ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
          B j*weight (m+j) P.A P.r) →
      ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1)
        ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent →
      (∀ z ∈ S, DifferentiableAt ℝ c z ∧ DifferentiableAt ℝ v z ∧ ‖fderiv ℝ c z‖ ≤ Kc) →
      (∀ z ∈ S, d+2*e ≤ c z ∧ c z ≤ cUpper-2*e ∧ ‖v z‖+2*(1+ν)*e ≤ ν*c z) →
      (N:ℝ)*Bflow*freq⁻¹ ≤ e →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, ‖x‖ ≤ r →
        let z : SpaceTime := (t,x)
        DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ f (freq*φ z) ∧
        ‖fderiv ℝ A z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧ |f (freq*φ z)| ≤ F ∧
        2*(|deriv f (freq*φ z)| * ‖A z‖*‖fderiv ℝ φ z‖) ≤ Alead) →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ Benv ‖x‖) →
      budget Benv ≤ ENNReal.ofReal (ε/2) →
      ENNReal.ofReal Alead*Bpkt ≤ ENNReal.ofReal (ε/8) →
      (F*Dₐ ≤ Real.exp Vlog ∧ 1+Dφ ≤ Real.exp Vlog ∧ Cmass/d ≤ Real.exp Vlog ∧
        Gphys ≤ Real.exp Vlog ∧ Spkt ≤ Real.exp Vlog ∧ Stail ≤ Real.exp Vlog) →
      Real.log (ε/8)⁻¹ ≤ Λ*Ξ → (1+Crad*LradData+Λ)*Ξ ≤ Real.log freq →
      ∀ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space), ContDiff ℝ 2 cNew → ContDiff ℝ 2 vNew →
        EqOn (fun z => (vNew z,cNew z)) Z S →
        ∃ envelope : ℝ → ℝ, Measurable envelope ∧ AntitoneOn envelope (Ioi 0) ∧ (∀ y, 0 ≤ envelope y) ∧
          (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients cNew vNew (t,x) i ≤ envelope ‖x‖) ∧
          budget envelope ≤ ENNReal.ofReal (3*ε/4) := by
  obtain ⟨C₀,hC₀,cover⟩ := ClosedSoundProfilePrefix.preparedRadialMargin_of_commonCost
  refine ⟨C₀,hC₀,?_⟩
  intro T a R ℓ L freq d cUpper ν e P₀ Kc Peak Dₐ Dφ F Alead ε N hN X normal A v K c φ f amp P
    hT ha ha' hR hf hd hν he hdcap hDcap hPeak hAmp hDₐ hDφ hF hAl hε Ξ Vlog UA LradData Λ
    hΞ hU hAU hPeakU hCommon hUcost Y hL hr hK hXY hX Benv hB hBM hB₀ C B Hparent
    I S Si r old Z J wt Sc Rc HC Cmass Bword Bflow V Gphys μ W budget Bpkt Spkt Stail G₀ Crad
    hOld hφ hNormal hGrad hEq hCB hParentCost hOldJet hNormalJet hParentJet hOldDiff hState hClose
    hWave hParent hBase hLead hCosts hInv hLog cNew vNew hcNew hvNew hAgree
  let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ (fun i w => P.mean i w.1+P.oscillation i w)
  have hMeas := P.phaseGraph_normalizedResidualCaps hT hN hf hPeak hAmp C B Hparent
    hOld hφ hNormal hGrad hEq hCB hParentCost hOldJet hNormalJet hParentJet
  obtain ⟨_,_,hJet,hMassPos,_,hMass,_⟩ := hMeas
  obtain ⟨hResidual,hFields⟩ := P.phaseGraph_radialFieldInputs_of_parentMargins hT hf hN hPeak hAmp
    hd hν he hdcap hDcap hOldDiff hEq hState hClose
  have hS₀ : ((0:ℝ),(0:Space)) ∈ S := ⟨⟨le_rfl,hT.le⟩,mem_univ _⟩
  have hV : 0 ≤ V := by
    have hBounds := hState _ hS₀
    have hUpper : 0 ≤ cUpper := by linarith only [hd,he,hBounds.1,hBounds.2.1]
    exact mul_nonneg hν hUpper
  have hKc : 0 ≤ Kc := (norm_nonneg _).trans (hOldDiff _ hS₀).2.2
  have hDiff : ∀ z ∈ S, DifferentiableAt ℝ vNew z ∧ DifferentiableAt ℝ cNew z :=
    fun z _ => ⟨hvNew.differentiable (by norm_num) z,hcNew.differentiable (by norm_num) z⟩
  exact ⟨_, @cover T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead Cmass ε N hN X normal A v K c φ f amp P
    hT ha ha' hR hf hd hPeak hAmp hV hKc hDₐ hDφ hF hAl hMassPos hε Ξ Vlog UA LradData Λ
    hΞ hU hAU hPeakU hCommon hUcost Y hL hr hK hXY hX cNew vNew Q Benv hB hBM hB₀
    hAgree hDiff hJet hMass hResidual (hFields cNew vNew hAgree) hWave hParent hBase hLead hCosts hInv hLog⟩

end ChaplyginBlowup.Acoustic
