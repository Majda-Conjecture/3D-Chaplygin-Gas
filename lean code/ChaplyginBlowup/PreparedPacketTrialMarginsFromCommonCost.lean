import ChaplyginBlowup.PreparedPacketParentSliceSignedCurvature
import ChaplyginBlowup.PreparedPacketRadialEnvelopeFromMeasuredGraph
import ChaplyginBlowup.PreparedPacketVelocityCapFromCommonCost
import ChaplyginBlowup.SoundProfileClosedNewtonResidualCost

/-! The actual finite sum satisfies the three physical margin conditions
of the Newton trial together. The mass coefficient in the radial envelope
is read from this same normalized residual. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight Angle

/-- Bounds from the parent speed, first derivative, window, support, and weight.
The powers are paid before choosing the packet frequency. -/
theorem preparedPacket_radialCoverScales_le_exp {T a R r d V Kc U : ℝ}
    (hU : 1 ≤ U) (hd : 0 < d) (ha : 1 < a) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hV : 0 ≤ V)
    (hdU : d⁻¹ ≤ Real.exp U) (hVU : V ≤ Real.exp U) (hKcU : Kc ≤ Real.exp U)
    (hTU : T ≤ Real.exp U) (hrU : 2*r ≤ Real.exp U) (hRU : R ≤ Real.exp U)
    (haU : 1+(a-1)⁻¹ ≤ Real.exp U) (ha₄U : 1+(4*a-1)⁻¹ ≤ Real.exp U) :
    (5+(1+V+Kc)/d+Kc*(1+V)/d^2 ≤ Real.exp (8*U)) ∧
    (2*r+T^(3/4:ℝ)*(2*r)^(1/4:ℝ) ≤ Real.exp (3*U)) ∧
    (R*(1+(a-1)⁻¹)+T^(3/4:ℝ)*(R*(1+(4*a-1)⁻¹))^(1/4:ℝ) ≤ Real.exp (4*U)) := by
  let E := Real.exp U
  have hE₂ : 2 ≤ E := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have hE : 1 ≤ E := (by norm_num : (1:ℝ) ≤ 2).trans hE₂
  have hE₀ := zero_le_one.trans hE
  have hac : 0 ≤ 1+(a-1)⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr (by linarith))
  have hac₄ : 0 ≤ 1+(4*a-1)⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr (by linarith))
  have hRpow {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y)
      (hp : 0 ≤ p) (hp₁ : p ≤ 1) : x^p ≤ y := by
    calc
      x^p ≤ y^p := Real.rpow_le_rpow hx hxy hp
      _ ≤ y^1 := Real.rpow_le_rpow_of_exponent_le hy hp₁
      _ = y := Real.rpow_one y
  have hTime : T^(3/4:ℝ) ≤ E := hRpow hT hTU hE (by norm_num) (by norm_num)
  have hPacket : (2*r)^(1/4:ℝ) ≤ E := hRpow (by positivity) hrU hE (by norm_num) (by norm_num)
  have hE₁₂ : E ≤ E^2 := le_self_pow₀ hE (by decide)
  have hE₁₄ : E^2 ≤ E^4 := pow_le_pow_right₀ hE (by decide)
  have hTail : (R*(1+(4*a-1)⁻¹))^(1/4:ℝ) ≤ E^2 :=
    hRpow (mul_nonneg hR hac₄) (by simpa only [pow_two] using mul_le_mul hRU ha₄U hac₄ hE₀)
      (hE.trans hE₁₂) (by norm_num) (by norm_num)
  have hinv : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have hmiddle : (1+V+Kc)/d ≤ 3*E^2 := calc
    _ ≤ (E+E+E)*E := by rw [div_eq_mul_inv]; exact mul_le_mul (add_le_add (add_le_add hE hVU) hKcU) hdU hinv (by positivity)
    _ = _ := by ring
  have hlast : Kc*(1+V)/d^2 ≤ 2*E^4 := calc
    _ ≤ (E*(E+E))*E^2 := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul (mul_le_mul hKcU (add_le_add hE hVU) (add_nonneg zero_le_one hV) hE₀)
        (pow_le_pow_left₀ hinv hdU 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring
  have hE4 : 10 ≤ E^4 := (by norm_num : (10:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hE₂ 4)
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 5+3*E^2+2*E^4 := add_le_add (add_le_add le_rfl hmiddle) hlast
      _ ≤ 10*E^4 := by linarith only [hE₁₄,hE4]
      _ ≤ E^4*E^4 := mul_le_mul_of_nonneg_right hE4 (by positivity)
      _ = E^8 := by ring
      _ = _ := (Real.exp_nat_mul U 8).symm
  · calc
      _ ≤ E+E*E := add_le_add hrU (mul_le_mul hTime hPacket (by positivity) hE₀)
      _ ≤ 2*E^2 := by rw [pow_two] at hE₁₂ ⊢; linarith only [hE₁₂]
      _ ≤ E*E^2 := mul_le_mul_of_nonneg_right hE₂ (sq_nonneg _)
      _ = E^3 := by ring
      _ = _ := (Real.exp_nat_mul U 3).symm
  · have hE₁₃ : E^2 ≤ E^3 := pow_le_pow_right₀ hE (by decide)
    calc
      _ ≤ E^2+E*E^2 := add_le_add (by simpa only [pow_two] using mul_le_mul hRU haU hac hE₀)
        (mul_le_mul hTime hTail (by positivity) hE₀)
      _ ≤ 2*E^3 := by
        have hCube : E*E^2 = E^3 := by ring
        rw [hCube,two_mul]
        exact add_le_add hE₁₃ le_rfl
      _ ≤ E*E^3 := mul_le_mul_of_nonneg_right hE₂ (pow_nonneg hE₀ _)
      _ = E^4 := by ring
      _ = _ := (Real.exp_nat_mul U 4).symm

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
/-- Read all three physical reserves from one completed phase graph. The single
logarithmic threshold pays the lower-order terms and the measured residual caps. -/
theorem ClosedSoundProfilePrefix.phaseGraph_trialMargins_of_commonCost : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R freq Peak U UA Ξ Ldata Λ d D ν ε e P₀ Kc ℓ L Dₐ Dφ F F₁ Jold Pfast
      Kparent Klead Dgraph B₀ B₁ B₂ S₀ S₁ S₂ : ℝ} {N : ℕ}
      {X normal A v : SpaceTime → Space} {c φ : SpaceTime → ℝ} {K : Set Space}
      {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v z,c z)) φ amp
        (fun z => (f z.2 • A z.1,0))),
      0 < T → 2 ≤ N → 1 < a → |a| ≤ (3:ℝ)/2 → 1 ≤ R → 1 ≤ freq →
      0 < d → 0 ≤ ν → 0 < e → 0 < ε → d⁻¹ ≤ P₀ → D ≤ P₀ →
      ν*D+1 ≤ P₀ → Jold+Pfast+2 ≤ P₀ →
      0 ≤ Peak → (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
      1 ≤ Ξ → 1 ≤ U → UA ≤ U → Peak ≤ Real.exp U → P.CommonCostBound U UA → U ≤ Ldata*Ξ →
      0 ≤ L → 0 < (ℓ/2)*L → 0 ≤ Dₐ → 0 ≤ Dφ → 0 ≤ F → 0 ≤ Jold → 0 ≤ Pfast →
      (0 ≤ Dgraph ∧ Dgraph ≤ Real.exp U) →
      (0 ≤ B₀ ∧ B₀ ≤ Real.exp U) → (0 ≤ B₁ ∧ B₁ ≤ Real.exp U) → (0 ≤ B₂ ∧ B₂ ≤ Real.exp U) →
      F ≤ Real.exp U → (0 ≤ F₁ ∧ F₁ ≤ Real.exp U) →
      (0 ≤ S₀ ∧ S₀ ≤ Real.exp U) → (0 ≤ S₁ ∧ S₁ ≤ Real.exp U) → (0 ≤ S₂ ∧ S₂ ≤ Real.exp U) →
      ∀ (Y : SpaceTime → Space) (parentEnvelope : ℝ → ℝ) (C B Hparent : ℕ → ℝ),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let old (z : SpaceTime) : SoundState := (v z,c z)
      let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
      let Z (z : SpaceTime) := old z+∑ i ∈ Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
      let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
      let J (G : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1
        (profileSoundFibre G) j t m
      let secondSound (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (A z)⟫/(c z*‖normal z‖^2)
      let lead (z : SpaceTime) := leadingPacketEnthalpyHessian (normal z) 1
        (⟪normal z,velocityJacobian v z (A z)⟫*deriv f (freq*φ z))
      let Lf := soundFibreEquiv.symm.toContinuousLinearMap
      let Cstate := 20+5*(N:ℝ)+‖Lf‖
      let Ccost := 67000+3*((N:ℝ)+1)+‖(snd ℝ Space ℝ).comp Lf‖+‖(fst ℝ Space ℝ).comp Lf‖
      let Ccurv := 17*(20+(2:ℝ)^16+16*‖(snd ℝ Space ℝ).comp Lf‖*(1+8*N)+4*Real.pi+N)
      let Crad := 6+(3:ℝ)^16+Real.log (3+15*(‖Lf‖*N*(1+8*N))+72*C₀*N)
      let Bflow := ‖Lf‖*(1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j))*weight 1 P.A P.r
      let r := (ℓ/2)*L
      let μ := (volume : Measure ℝ).restrict (Ioi 0)
      let W := (ENNReal.ofReal T)^(3/4:ℝ)
      let budget (G : ℝ → ℝ) := eLpNorm G 1 μ+W*eLpNorm G 4 μ
      let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
      let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
      let HC := (∑ j ∈ range 4, (Hparent j+∑ i ∈ Icc 1 N, wt i j))+
        ∑ j ∈ range 3, |∑ k ∈ Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt|
      let Cmass := ‖(snd ℝ Space ℝ).comp Lf‖*(HC*weight 1 P.A P.r)
      let Cmom := ‖(fst ℝ Space ℝ).comp Lf‖*(4*(HC*weight 2 P.A P.r))
      let Jcap := Jold+Pfast+1
      let rem := Real.exp (Ccurv*U)
      let quarter := Real.exp (Real.log freq/4)
      let Lmargins := max (max (4*Cstate) (max (4*Ccurv) (4*Ccost))*Ldata)
        (max ((Cstate+7)*Ldata) (1+Crad*((Ccost+1)*Ldata)+Λ))
      Lmargins*Ξ ≤ Real.log freq → e⁻¹ ≤ quarter →
      ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ A S →
      ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
      EqOn normal (spatialGradient φ) Si →
      (∀ (t : I) x, normal (t,x) = gradient (fun y => φ (t,y)) x) →
      EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
      (∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U)) →
      (∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U) →
      (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
      (∀ (t : I) j, j ≤ 2 → ∀ m x,
        ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
          B j*weight (m+j) P.A P.r) →
      ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent →
      (∀ z ∈ S, d+2*e ≤ c z ∧ c z ≤ D-2*e ∧ ‖v z‖+2*(1+ν)*e ≤ ν*c z) →
      (∀ z ∈ S, normal z ≠ 0) →
      (∀ z ∈ S, DifferentiableAt ℝ c z ∧ DifferentiableAt ℝ v z ∧ ‖fderiv ℝ c z‖ ≤ Kc) →
      (∀ z ∈ Si, ‖velocityJacobian v z‖ ≤ Jold) →
      (∀ z ∈ Si, ‖fderiv ℝ A z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧
        |deriv f (freq*φ z)| *‖A z‖*‖fderiv ℝ φ z‖ ≤ Pfast) →
      Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 →
      (∀ β, |f β| ≤ F) → (∀ β, |deriv f β| ≤ F₁) →
      (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = secondSound z*normalizedPrimitive (2*Real.pi) f β) →
      (∀ (t : I) x, |secondSound (t,x)| ≤ B₀ ∧ ‖gradient (fun y => secondSound (t,y)) x‖ ≤ B₁ ∧
        ‖fderiv ℝ (gradient (fun y => secondSound (t,y))) x‖ ≤ B₂) →
      (∀ (t : I) x i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ (t,y))) x‖ ≤ Dgraph^i) →
      (∀ (t : I) x, |c (t,x)| ≤ S₀ ∧ ‖gradient (fun y => c (t,y)) x‖ ≤ S₁ ∧
        ‖fderiv ℝ (gradient (fun y => c (t,y))) x‖ ≤ S₂) →
      (∀ (t : I) (x q : Space),
        ⟪fderiv ℝ (gradient (fun y : Space => (1-(c (t,y))^2)/2)) x q,q⟫ ≤ Kparent*‖q‖^2) →
      (∀ (t : I) (x q : Space), ⟪lead (t,x) q,q⟫ ≤ Klead*‖q‖^2) →
      K ⊆ Metric.closedBall 0 (ℓ/2) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      (∀ (t : I) y, ‖X (t,y)‖ ≤ L*‖y‖) →
      Measurable parentEnvelope → AntitoneOn parentEnvelope (Ioi 0) → (∀ y, 0 ≤ parentEnvelope y) →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ parentEnvelope ‖x‖) →
      budget parentEnvelope ≤ ENNReal.ofReal (ε/2) → ENNReal.ofReal (2*Pfast)*Bpkt ≤ ENNReal.ofReal (ε/8) →
      (F*Dₐ ≤ Real.exp U ∧ 1+Dφ ≤ Real.exp U ∧ d⁻¹ ≤ Real.exp U ∧
        ν*D ≤ Real.exp U ∧ Kc ≤ Real.exp U ∧ T ≤ Real.exp U ∧ 2*r ≤ Real.exp U ∧ R ≤ Real.exp U ∧
        1+(a-1)⁻¹ ≤ Real.exp U ∧ 1+(4*a-1)⁻¹ ≤ Real.exp U) →
      Real.log (ε/8)⁻¹ ≤ Λ*Ξ →
      ContDiffOn ℝ ∞ Z S ∧ (N:ℝ)*Bflow*freq⁻¹ ≤ e ∧ (∀ z ∈ S, ‖(Z z).fst‖+1 ≤ P₀) ∧
      0 ≤ Jcap ∧ Jcap+1 ≤ P₀ ∧ Jcap ≤ P₀^276 ∧ 0 ≤ rem ∧
      rem ≤ Real.exp ((Ccurv*Ldata)*Ξ) ∧ rem ≤ quarter ∧
      1 ≤ quarter ∧ quarter^4 = freq ∧ Cmass ≤ quarter ∧ Cmom ≤ quarter ∧
      EqOn (fun z => freq^N • soundJetResidual (Z z) (fderivWithin ℝ Z S z)) (Q ∘ phaseGraph freq φ) S ∧
      (∀ z ∈ S, |(Q (phaseGraph freq φ z)).snd| ≤ Cmass) ∧
      (∀ (t : I) (y : Space × ℝ), ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom) ∧
      (∀ vNew : SpaceTime → Space, ContDiff ℝ 2 vNew → EqOn vNew (Prod.fst ∘ Z) S →
        ∀ (t : I) x, ‖velocityJacobian vNew (t,x)‖ ≤ Jcap) ∧
      (∀ cNew : SpaceTime → ℝ, ContDiff ℝ 2 cNew → EqOn cNew (Prod.snd ∘ Z) S →
        ∀ (t : I) (x q : Space),
          ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (cNew z)⁻¹))) (t,x) q,q⟫ ≤
            (Kparent+Klead+rem*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2) ∧
      (∀ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space), ContDiff ℝ 2 cNew → ContDiff ℝ 2 vNew →
        EqOn (fun z => (vNew z,cNew z)) Z S →
        ∃ envelope : ℝ → ℝ, Measurable envelope ∧ AntitoneOn envelope (Ioi 0) ∧ (∀ y, 0 ≤ envelope y) ∧
          (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients cNew vNew (t,x) i ≤ envelope ‖x‖) ∧
          budget envelope ≤ ENNReal.ofReal (3*ε/4)) := by
  obtain ⟨C₀,hC₀,radial⟩ := ClosedSoundProfilePrefix.exists_radialEnvelope_of_measuredGraph
  refine ⟨C₀,hC₀,?_⟩
  intro T a R freq Peak U UA Ξ Ldata Λ d D ν ε e P₀ Kc ℓ L Dₐ Dφ F F₁ Jold Pfast
    Kparent Klead Dgraph B₀ B₁ B₂ S₀ S₁ S₂ N X normal A v c φ K f amp P
    hT hN ha ha' hR hf hd hν he hε hdP hDP hVP hJP hPeak hAmp hΞ hU hAU hPeakU hCommon hData
    hL hr hDₐ hDφ hF hJold hFast
    hDgraph hB₀ hB₁ hB₂ hFbig hF₁ hS₀ hS₁ hS₂ Y parentEnvelope C B Hparent
    I S Si old V Z Q J secondSound lead Lf Cstate Ccost Ccurv Crad Bflow r μ W budget Bpkt wt HC Cmass Cmom
    Jcap rem quarter Lmargins hGate hePay hv hc hA hn hφ hfSmooth hGrad hNormal hExact
    hCB hParent hOldJet hNormalJet hParentJet hState hNonzero hDiff hOldSpeed hWave hPeriod hMean hAngle hAngle'
    hSound hSoundJets hGraphJets hSoundBounds hSigned hLeading hK hXY hX hMeasure hMono hNonneg hParentRad
    hBudget hFastRad hCosts hInverse
  have hOld : ContDiffOn ℝ ∞ old S := hv.prodMk hc
  obtain ⟨hZ,_,hResidual,_,_,hActualMass,hActualMom⟩ := P.phaseGraph_normalizedResidualCaps hT hN hf hPeak hAmp C B Hparent
    hOld hφ hn hGrad hExact (fun j hj => ⟨(hCB j hj).1.1,(hCB j hj).2.1⟩)
    (fun j hj => (hParent j hj).1) hOldJet hNormalJet hParentJet
  have hCstate : 0 ≤ Cstate := by dsimp only [Cstate]; positivity
  have hCcost : 0 ≤ Ccost := by dsimp only [Ccost]; positivity
  have hCcurv : 0 ≤ Ccurv := by
    have hPi := Real.pi_pos.le
    dsimp only [Ccurv]
    positivity
  let M := max (4*Cstate) (max (4*Ccurv) (4*Ccost))
  have hPay {F₀ : ℝ} (nonneg : 0 ≤ F₀) (hF₀ : F₀ ≤ M) : F₀*U ≤ Real.log freq := by
    have hM : 0 ≤ M := nonneg.trans hF₀
    have hGate' : (M*Ldata)*Ξ ≤ Real.log freq :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hΞ)).trans hGate
    exact ((mul_le_mul_of_nonneg_right hF₀ (zero_le_one.trans hU)).trans
      (mul_le_mul_of_nonneg_left hData hM)).trans (by simpa only [mul_assoc] using hGate')
  have hVelocityGate : ((Cstate+7)*Ldata)*Ξ ≤ Real.log freq :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (zero_le_one.trans hΞ)).trans hGate
  have hRadialGate : (1+Crad*((Ccost+1)*Ldata)+Λ)*Ξ ≤ Real.log freq :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hΞ)).trans hGate
  have hStatePay : 4*Cstate*U ≤ Real.log freq := hPay (by positivity) (le_max_left _ _)
  have hResPay : 4*Ccost*U ≤ Real.log freq := hPay (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
  have hCurvPay : 4*Ccurv*U ≤ Real.log freq := hPay (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
  have hY := (P.stateCaps_le_exp_of_commonCost hU hPeak hPeakU hCommon hAU).2.2.2.2 hf hStatePay
  have hClose : (N:ℝ)*Bflow*freq⁻¹ ≤ e :=
    preparedPacket_stateDistance_le_of_quarter_frequency hY.1 hY.2.1 he hY.2.2.2.1 hePay
  have hTrialState := (P.phaseGraph_trialState_from_parentMargins hT hf hN hPeak hAmp
    hd hν he.le hdP hDP (Prod.snd ∘ Z) (Prod.fst ∘ Z) (fun _ _ => rfl) hState hClose).1
  have hSpeed (z : SpaceTime) (hz : z ∈ S) : ‖(Z z).fst‖+1 ≤ P₀ := by
    have hm := hTrialState z hz
    have hVel : ‖(Z z).fst‖ ≤ ν*D :=
      ((le_add_of_nonneg_right (mul_nonneg (by positivity) he.le)).trans hm.2.2).trans
        (mul_le_mul_of_nonneg_left (hm.2.1.trans (sub_le_self _ he.le)) hν)
    exact (add_le_add hVel (le_refl (1:ℝ))).trans hVP
  obtain ⟨hJcap,hJP₀,hJpower,hVelocity⟩ := P.preparedVelocityCap_of_commonCost hN hT hf hPeak hAmp
    hU hAU hPeakU hCommon hData hCosts.1 hCosts.2.1 hJold hFast hJP hVelocityGate
  obtain ⟨hRem,hRemExp,hCurvature⟩ := P.phaseGraph_signedCurvature_of_parentSpatialHessian_of_commonCost
    hT hN hf hU hAU hCommon hData hPeak hPeakU hDgraph hB₀ hB₁ hB₂ ⟨hF,hFbig⟩ hF₁ hS₀ hS₁ hS₂
    hAmp hZ hv hc hA hn hφ hfSmooth
    (fun z hz => ⟨(hd.trans_le ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*e)).trans (hState z hz).1)).ne',hNonzero z hz⟩)
    hNormal hSound hPeriod hMean hAngle hAngle' hSoundJets hGraphJets hSoundBounds hSigned hLeading
  have hRemPay : rem ≤ quarter := Real.exp_le_exp.mpr (by linarith only [hCurvPay])
  have hRes := P.newtonResidualCaps_le_exp_of_commonCost hU hPeak hPeakU hCommon hAU C B Hparent hCB hParent
  obtain ⟨hQuarter,hQuarterPow,hMassQuarter,hMomQuarter⟩ := hRes.2.2.2.2 hf hResPay
  refine ⟨hZ,hClose,hSpeed,hJcap,hJP₀,hJpower,hRem,hRemExp,hRemPay,hQuarter,hQuarterPow,
    hMassQuarter,hMomQuarter,hResidual,hActualMass,hActualMom,?_,hCurvature,?_⟩
  · intro vNew hSmooth hAgree t x
    apply hVelocity vNew hSmooth hAgree ?_ ?_ (t,x) ⟨t.property,mem_univ x⟩
    · exact fun z hz => ⟨(hDiff z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).2.1,hOldSpeed z hz⟩
    · intro z hz
      have openSi : IsOpen Si := isOpen_Ioo.prod isOpen_univ
      have inc : Si ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
      have near := Filter.mem_of_superset (openSi.mem_nhds hz) inc
      obtain ⟨hA₁,hφ₁,hFast₁⟩ := hWave z hz
      exact ⟨(hA.contDiffAt near).differentiableAt (by simp),
        (hφ.contDiffAt near).differentiableAt (by simp),hfSmooth.differentiable (by simp) _,
        hA₁,hφ₁,hAngle _,hFast₁⟩
  · let U' := (Ccost+1)*U
    have hUU' : U ≤ U' := le_mul_of_one_le_left (zero_le_one.trans hU) (by linarith only [hCcost])
    have hExpU := Real.exp_le_exp.mpr hUU'
    obtain ⟨hFD,hDu,hdu,hVu,hKu,hTu,hru,hRu,haU,ha₄U⟩ := hCosts
    have hCenter : ((0:ℝ),(0:Space)) ∈ S := ⟨⟨le_rfl,hT.le⟩,mem_univ _⟩
    have hD : 0 ≤ D := by linarith only [hd,he,(hState _ hCenter).1,(hState _ hCenter).2.1]
    obtain ⟨hGphys,hSpkt,hStail⟩ := preparedPacket_radialCoverScales_le_exp hU hd ha hT.le
      (zero_le_one.trans hR) hr.le (mul_nonneg hν hD) hdu hVu hKu hTu hru hRu haU ha₄U
    have hEight : 8 ≤ Ccost+1 := by
      dsimp only [Ccost]
      have hN₀ : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
      linarith only [hN₀,norm_nonneg ((snd ℝ Space ℝ).comp Lf),norm_nonneg ((fst ℝ Space ℝ).comp Lf)]
    have hSmaller {k : ℝ} (hk : k ≤ 8) : Real.exp (k*U) ≤ Real.exp U' :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hk.trans hEight) (zero_le_one.trans hU))
    have hMass : Cmass/d ≤ Real.exp U' := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ Real.exp (Ccost*U)*Real.exp U := mul_le_mul hRes.2.2.1 hdu (inv_nonneg.mpr hd.le) (by positivity)
        _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [U']; ring
    have hUdata : U' ≤ ((Ccost+1)*Ldata)*Ξ := by
      change (Ccost+1)*U ≤ ((Ccost+1)*Ldata)*Ξ
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hData (by linarith only [hCcost])
    refine radial (Vlog := U') (LradData := (Ccost+1)*Ldata)
      (Λ := Λ) (Alead := 2*Pfast) (Kc := Kc) hN P hT ha ha' hR hf hd hν he.le hdP hDP hPeak hAmp
      hDₐ hDφ hF (mul_nonneg zero_le_two hFast) hε hΞ (hU.trans hUU') (hAU.trans hUU')
      (hPeakU.trans hExpU) (hCommon.mono hUU' le_rfl) hUdata Y hL hr hK hXY hX
      parentEnvelope hMeasure hMono hNonneg C B Hparent hOld hφ hn hGrad hExact
      (fun j hj => ⟨(hCB j hj).1.1,(hCB j hj).2.1⟩) (fun j hj => (hParent j hj).1)
      hOldJet hNormalJet hParentJet hDiff hState hClose ?_ hParentRad hBudget hFastRad ?_ hInverse hRadialGate
    · intro t ht x _
      let z : SpaceTime := (t,x)
      have hz : z ∈ Si := ⟨ht,mem_univ x⟩
      have openSi : IsOpen Si := isOpen_Ioo.prod isOpen_univ
      have inc : Si ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
      have near := Filter.mem_of_superset (openSi.mem_nhds hz) inc
      obtain ⟨hA₁,hφ₁,hFast₁⟩ := hWave z hz
      exact ⟨(hA.contDiffAt near).differentiableAt (by simp),
        (hφ.contDiffAt near).differentiableAt (by simp),hfSmooth.differentiable (by simp) _,
        hA₁,hφ₁,hAngle _,by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hFast₁ zero_le_two⟩
    · exact ⟨hFD.trans hExpU,hDu.trans hExpU,hMass,hGphys.trans (hSmaller le_rfl),
        hSpkt.trans (hSmaller (by norm_num)),hStail.trans (hSmaller (by norm_num))⟩

end ChaplyginBlowup.Acoustic
