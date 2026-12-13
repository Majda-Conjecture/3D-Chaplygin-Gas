import ChaplyginBlowup.PreparedPacketRadialCommonCost
import ChaplyginBlowup.SoundProfileClosedRadialFrequency
import ChaplyginBlowup.SoundProfileClosedStateCost

/-! Pay the actual radial errors of one completed prefix from its common
coefficient cost, using distinct packet and mean radii. -/

noncomputable section
open Set MeasureTheory Finset ContinuousLinearMap
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight Ray

/-- The radial coefficient cost is fixed before the frequency. -/
def preparedPacketRadialCostMultiplier (C₀ : ℝ) (N : ℕ) : ℝ :=
  let L := soundFibreEquiv.symm.toContinuousLinearMap
  let Ls := (snd ℝ Space ℝ).comp L
  let Lv := (fst ℝ Space ℝ).comp L
  100+(20+5*(N:ℝ)+‖L‖)+(67000+3*((N:ℝ)+1)+‖Ls‖+‖Lv‖)+
    (C₀+(N:ℝ)+42+(3:ℝ)^16)

/-- The actual residual cap and finite mean sum pay their two radial
integral factors under one common logarithmic frequency gate. -/
theorem ClosedSoundProfilePrefix.radialErrorThreshold_of_commonCost
    {T a R r Peak freq d V Kc Da Dφ F ε U UA C₀ : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hU : 1 ≤ U) (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hCost : P.CommonCostBound U UA) (hAU : UA ≤ U)
    (Ccoeff Bnormal Hparent : ℕ → ℝ)
    (hCB : ∀ j ≤ 2, (0 ≤ Ccoeff j ∧ Ccoeff j ≤ Real.exp U) ∧
      (0 ≤ Bnormal j ∧ Bnormal j ≤ Real.exp U))
    (hParent : ∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U)
    (hC₀ : 0 ≤ C₀) (ha : 1 < a) (hf : 1 ≤ freq) (hd : 0 < d) (hε : 0 < ε)
    (hT : T ∈ Icc 0 (Real.exp U)) (hR : R ∈ Icc 0 (Real.exp U))
    (hr : r ∈ Icc 0 (Real.exp U)) (haU : (a-1)⁻¹ ≤ Real.exp U)
    (hdU : d⁻¹ ≤ Real.exp U) (hεU : ε⁻¹ ≤ Real.exp U)
    (hF : F ∈ Icc 0 (Real.exp U)) (hDa : Da ∈ Icc 0 (Real.exp U))
    (hDφ : Dφ ∈ Icc 0 (Real.exp U)) (hV : V ∈ Icc 0 (Real.exp U))
    (hKc : Kc ∈ Icc 0 (Real.exp U)) :
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ Finset.Icc 1 N, wt i j
    let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N),
      closedProfileResidualCoefficientCost N k j Ccoeff Bnormal wt wt
    let HC := (∑ j ∈ range 4, Sc j)+(∑ j ∈ range 3, |Rc j|)
    let Ls := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Cmass := ‖Ls‖*(HC*weight 1 P.A P.r)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4, wt i j
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
    let E₀ := 2*(F*Da)+15*C*(1+Dφ)+Cmass/d
    let M₀ := (5+(1+V+Kc)/d+Kc*(1+V)/d^2)*H
    let W := (ENNReal.ofReal T)^(3/4:ℝ)
    let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
    let Btail := ENNReal.ofReal (R*(1+(a-1)⁻¹))+
      W*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
    14*preparedPacketRadialCostMultiplier C₀ N*U ≤ Real.log freq →
      8*(E₀*Bpkt.toReal+M₀*Btail.toReal)/ε ≤ freq := by
  intro wt Sc Rc HC Ls Cmass Bword Bflow C H E₀ M₀ W Bpkt Btail hGate
  have costs : 100 ≤ preparedPacketRadialCostMultiplier C₀ N ∧
      20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖ ≤ preparedPacketRadialCostMultiplier C₀ N ∧
      67000+3*((N:ℝ)+1)+‖Ls‖+‖(fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖ ≤
        preparedPacketRadialCostMultiplier C₀ N ∧
      C₀+(N:ℝ)+42+(3:ℝ)^16 ≤ preparedPacketRadialCostMultiplier C₀ N := by
    dsimp only [preparedPacketRadialCostMultiplier,Ls]
    refine ⟨?_,?_,?_,?_⟩ <;>
      linarith only [hC₀,Nat.cast_nonneg (α := ℝ) N,
        norm_nonneg soundFibreEquiv.symm.toContinuousLinearMap,
        norm_nonneg ((snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap),
        norm_nonneg ((fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap),
        pow_nonneg (by norm_num : (0:ℝ) ≤ 3) 16]
  let E := Real.exp (preparedPacketRadialCostMultiplier C₀ N*U)
  have large : 100 ≤ E := by
    have hdU : 100 ≤ preparedPacketRadialCostMultiplier C₀ N*U := costs.1.trans
      (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 100).trans costs.1) hU)
    exact hdU.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have lift {c : ℝ} (hc : c ≤ preparedPacketRadialCostMultiplier C₀ N) :
      Real.exp (c*U) ≤ E := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hU))
  have base : Real.exp U ≤ E := by
    simpa only [one_mul] using lift ((by norm_num : (1:ℝ) ≤ 100).trans costs.1)
  have tail : C ∈ Icc 0 E := by
    have caps := P.stateCaps_le_exp_of_commonCost hU hPeak hPeakU hCost hAU
    have count : ((Finset.Icc 2 N).card:ℝ) ≤ (N:ℝ) := by
      exact_mod_cast (show (Finset.Icc 2 N).card ≤ N by simp only [Nat.card_Icc]; omega)
    exact ⟨mul_nonneg (Nat.cast_nonneg _) caps.1,
      ((mul_le_mul_of_nonneg_right count caps.1).trans caps.2.2.1).trans (lift costs.2.1)⟩
  have mass : Cmass ∈ Icc 0 E := by
    have caps := P.newtonResidualCaps_le_exp_of_commonCost hU hPeak hPeakU hCost hAU
      Ccoeff Bnormal Hparent hCB hParent
    exact ⟨caps.1,caps.2.2.1.trans (lift costs.2.2.1)⟩
  have constantCap {c : ℝ} (hc : 0 ≤ c) : c ≤ Real.exp (c*U) :=
    (le_mul_of_one_le_right hc hU).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have sumCost : (∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1)) ≤
      Real.exp (((N:ℝ)+3)*U) := by
    have count : ((Finset.Icc 2 N).card:ℝ) ≤ (N:ℝ) := by
      exact_mod_cast (show (Finset.Icc 2 N).card ≤ N by simp only [Nat.card_Icc]; omega)
    calc
      _ ≤ ∑ _i ∈ Finset.Icc 2 N, (Real.exp U+Real.exp U) := sum_le_sum fun i hi =>
        add_le_add (hCost.2.2 i (Finset.mem_Icc.mp hi).2 0).1
          (hCost.2.2 i (Finset.mem_Icc.mp hi).2 1).1
      _ = ((Finset.Icc 2 N).card:ℝ)*(2*Real.exp U) := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ (N:ℝ)*(2*Real.exp U) := mul_le_mul_of_nonneg_right count (by positivity)
      _ ≤ Real.exp ((N:ℝ)*U)*(Real.exp (2*U)*Real.exp U) :=
        mul_le_mul (constantCap (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (constantCap (by norm_num : (0:ℝ) ≤ 2)) (Real.exp_nonneg _))
          (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have meanCost : H ∈ Icc 0 E := by
    have wNonneg : 0 ≤ weight 3 P.A P.r := by
      have := zero_le_one.trans P.radius_one_le
      dsimp only [weight]
      positivity
    have sNonneg : 0 ≤ ∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1) :=
      sum_nonneg fun i _ => add_nonneg (P.caps_nonneg i 0).1 (P.caps_nonneg i 1).1
    have wCap : weight 3 P.A P.r ≤ Real.exp ((39+(3:ℝ)^16)*U) := by
      convert weight_le_exp_of_parameter_bounds hU
        ((le_add_of_nonneg_left zero_le_one).trans (hCost.1.trans hAU))
        (zero_le_one.trans P.radius_one_le) hCost.2.1 3 using 1; norm_num
    refine ⟨mul_nonneg (mul_nonneg hC₀ sNonneg) wNonneg,?_⟩
    calc
      _ ≤ Real.exp (C₀*U)*Real.exp (((N:ℝ)+3)*U)*Real.exp ((39+(3:ℝ)^16)*U) :=
        mul_le_mul (mul_le_mul (constantCap hC₀) sumCost sNonneg (Real.exp_nonneg _))
          wCap wNonneg (by positivity)
      _ = Real.exp ((C₀+(N:ℝ)+42+(3:ℝ)^16)*U) := by
        rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ E := lift costs.2.2.2
  have primitive {x : ℝ} (hx : x ∈ Icc 0 (Real.exp U)) : x ∈ Icc 0 E := ⟨hx.1,hx.2.trans base⟩
  have coeffs := preparedPacket_radialCoefficients_le_of_commonBound large hd
    (primitive hF) (primitive hDa) tail (primitive hDφ) mass (hdU.trans base)
    (primitive hV) (primitive hKc) meanCost
  have frequency : E^14 ≤ freq := calc
    _ = Real.exp (14*preparedPacketRadialCostMultiplier C₀ N*U) := by
      dsimp only [E]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ Real.exp (Real.log freq) := Real.exp_le_exp.mpr hGate
    _ = freq := Real.exp_log (zero_lt_one.trans_le hf)
  exact preparedPacket_radialErrorThreshold_of_commonBound large ha (primitive hT)
    (primitive hR) (primitive hr) (haU.trans base) hε (hεU.trans base)
    coeffs.1.2 coeffs.2.2 frequency

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 18000000 in
/-- The common coefficient cost pays the actual radial envelope of the
same physical field; only parent and leading-wave geometric smallness remain. -/
theorem ClosedSoundProfilePrefix.closedRepresentative_radialMargin_of_commonCost : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead ε Ξ ΞA : ℝ}
      {N : ℕ} (_hN : 2 ≤ N) {X normal A v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
      {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • A z.1,0)))
      (_hΞ : 1 ≤ Ξ) (_hPeakΞ : Peak ≤ Real.exp Ξ)
      (_hCost : P.CommonCostBound Ξ ΞA) (_hΞA : ΞA ≤ Ξ)
      (_hTcost : T ≤ Real.exp Ξ) (_hRcost : R ≤ Real.exp Ξ)
      (_hrcost : (ℓ/2)*L ≤ Real.exp Ξ) (_hacost : (a-1)⁻¹ ≤ Real.exp Ξ)
      (_hdcost : d⁻¹ ≤ Real.exp Ξ) (_hεcost : ε⁻¹ ≤ Real.exp Ξ)
      (_hFcost : F ≤ Real.exp Ξ) (_hDₐcost : Dₐ ≤ Real.exp Ξ) (_hDφcost : Dφ ≤ Real.exp Ξ)
      (_hVcost : V ≤ Real.exp Ξ) (_hKccost : Kc ≤ Real.exp Ξ)
      (_hT : 0 < T) (_ha : 1 < a) (_ha' : |a| ≤ (3:ℝ)/2) (_hR : 1 ≤ R) (_hf : 1 ≤ freq)
      (_hd : 0 < d) (_hPeak : 0 ≤ Peak) (_hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
      (_hV : 0 ≤ V) (_hKc : 0 ≤ Kc) (_hDₐ : 0 ≤ Dₐ) (_hDφ : 0 ≤ Dφ) (_hF : 0 ≤ F)
      (_hAl : 0 ≤ Alead) (_hε : 0 < ε)
      (Y : SpaceTime → Space) (_hL : 0 ≤ L) (_hr : 0 < (ℓ/2)*L) (_hK : K ⊆ Metric.closedBall 0 (ℓ/2))
      (_hXY : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x)
      (_hX : ∀ (t : Icc (0:ℝ) T) y, ‖X (t,y)‖ ≤ L*‖y‖)
      (c₁ : SpaceTime → ℝ) (v₁ : SpaceTime → Space) (Ccoeff Bnormal Hparent : ℕ → ℝ)
      (B : ℝ → ℝ) (_hB : Measurable B) (_hBM : AntitoneOn B (Ioi 0)) (_hB₀ : ∀ y, 0 ≤ B y),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let r := (ℓ/2)*L
      let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
      let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let old (z : SpaceTime) : SoundState := (v z,c z)
      let J (W : SoundProfile) (t : Icc (0:ℝ) T) (j m : ℕ) :=
        Ray.profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre W) j t m
      let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
      let Sc (j : ℕ) := Hparent j+∑ i ∈ Finset.Icc 1 N, wt i j
      let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N),
        closedProfileResidualCoefficientCost N k j Ccoeff Bnormal wt wt
      let HC := (∑ j ∈ Finset.range 4, Sc j)+(∑ j ∈ Finset.range 3, |Rc j|)
      let Ls := (ContinuousLinearMap.snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
      let Cmass := ‖Ls‖*(HC*weight 1 P.A P.r)
      let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
      let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
      let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
      let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
      let E₀ := 2*(F*Dₐ)+15*C*(1+Dφ)+Cmass/d
      let M₀ := (5+(1+V+Kc)/d+Kc*(1+V)/d^2)*H
      let E := E₀*freq⁻¹
      let M := M₀*(freq^2)⁻¹
      let μ := (volume : Measure ℝ).restrict (Ioi 0)
      let W := (ENNReal.ofReal T)^(3/4:ℝ)
      let budget (J : ℝ → ℝ) := eLpNorm J 1 μ+W*eLpNorm J 4 μ
      let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
      let χ := (Iio (2*r)).indicator (fun _ : ℝ => (1:ℝ))
      let D := B+((Alead+E) • χ+M • radialPowerEnvelope a R)
      ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S →
      EqOn normal (spatialGradient φ) Si →
      (∀ j ≤ 2, (0 ≤ Ccoeff j ∧ Ccoeff j ≤ Real.exp Ξ) ∧
        (0 ≤ Bnormal j ∧ Bnormal j ≤ Real.exp Ξ)) →
      (∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp Ξ) →
      (∀ (t : Icc (0:ℝ) T) j, j ≤ 2 → ∀ m x,
        ‖J (old ∘ Prod.fst) t j m x‖ ≤ Ccoeff j*weight (m+j) P.A P.r) →
      (∀ (t : Icc (0:ℝ) T) j, j ≤ 2 → ∀ m x,
        ‖orderedWordJet transverseLabelAngleAxis
          (Ray.profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
            Bnormal j*weight (m+j) P.A P.r) →
      ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1)
        ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent →
      EqOn (fun z => (v₁ z,c₁ z)) U S →
      (∀ z ∈ S, DifferentiableAt ℝ v₁ z ∧ DifferentiableAt ℝ c₁ z) →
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
      14*preparedPacketRadialCostMultiplier C₀ N*Ξ ≤ Real.log freq →
      Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ y, 0 ≤ D y) ∧
        (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c₁ v₁ (t,x) i ≤ D ‖x‖) ∧
        budget D ≤ ENNReal.ofReal (3*ε/4) := by
  let selected := ClosedSoundProfilePrefix.closedRepresentative_radialMargin_of_frequency
  refine ⟨selected.choose,selected.choose_spec.1,?_⟩
  intro T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead ε Ξ ΞA N hN X normal A v K c φ f amp P
    hΞ hPeakΞ hCost hΞA hTcost hRcost hrcost hacost hdcost hεcost
    hFcost hDₐcost hDφcost hVcost hKccost
    hT ha ha' hR hf hd hPeak hAmp hV hKc hDₐ hDφ hF hAl hε Y hL hr hK hXY hX
    c₁ v₁ Ccoeff Bnormal Hparent B hB hBM hB₀
    S r U Si old J wt Sc Rc HC Ls Cmass Bword Bflow C H E₀ M₀ E M μ W budget Bpkt χ D
    hOld hφ hNormal hGrad hCB hParentNonneg hOldJet hNormalJet hParentJet
    hAgree hDiff hExact hField hWave hParent hBase hLead hFrequency
  have threshold := P.radialErrorThreshold_of_commonCost hΞ hPeak hPeakΞ hCost hΞA
    Ccoeff Bnormal Hparent hCB hParentNonneg selected.choose_spec.1.le ha hf hd hε
    ⟨hT.le,hTcost⟩ ⟨zero_le_one.trans hR,hRcost⟩ ⟨hr.le,hrcost⟩ hacost hdcost hεcost
    ⟨hF,hFcost⟩ ⟨hDₐ,hDₐcost⟩ ⟨hDφ,hDφcost⟩ ⟨hV,hVcost⟩ ⟨hKc,hKccost⟩ hFrequency
  exact selected.choose_spec.2 hN P hT ha ha' hR hf hd hPeak hAmp hV hKc hDₐ hDφ hF hAl hε
    Y hL hr hK hXY hX c₁ v₁ Ccoeff Bnormal Hparent B hB hBM hB₀
    hOld hφ hNormal hGrad (fun j hj => ⟨(hCB j hj).1.1,(hCB j hj).2.1⟩)
    (fun j hj => (hParentNonneg j hj).1) hOldJet hNormalJet hParentJet
    hAgree hDiff hExact hField hWave hParent hBase hLead threshold

end ChaplyginBlowup.Acoustic
