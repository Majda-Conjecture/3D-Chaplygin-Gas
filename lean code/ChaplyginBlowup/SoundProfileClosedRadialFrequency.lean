import ChaplyginBlowup.SoundProfileClosedRadialMargin
import ChaplyginBlowup.PreparedPacketRadialFrequencyBudget

/-! The same completed prefix has a radial margin after a concrete
frequency payment, keeping its two exact radial factors separate. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 18000000 in
/-- Only the parent and leading wave use geometric smallness. The
computed finite residual and mean errors use an explicit frequency threshold. -/
theorem ClosedSoundProfilePrefix.closedRepresentative_radialMargin_of_frequency : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead ε : ℝ}
      {N : ℕ} (_hN : 2 ≤ N) {X normal A v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
      {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • A z.1,0)))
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
      let Btail := ENNReal.ofReal (R*(1+(a-1)⁻¹))+W*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
      let χ := (Iio (2*r)).indicator (fun _ : ℝ => (1:ℝ))
      let D := B+((Alead+E) • χ+M • radialPowerEnvelope a R)
      ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S →
      EqOn normal (spatialGradient φ) Si →
      (∀ j ≤ 2, 0 ≤ Ccoeff j ∧ 0 ≤ Bnormal j) → (∀ j ≤ 3, 0 ≤ Hparent j) →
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
      8*(E₀*Bpkt.toReal+M₀*Btail.toReal)/ε ≤ freq →
      Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ y, 0 ≤ D y) ∧
        (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c₁ v₁ (t,x) i ≤ D ‖x‖) ∧
        budget D ≤ ENNReal.ofReal (3*ε/4) := by
  let selected := ClosedSoundProfilePrefix.closedRepresentative_radialMargin_of_completedWords
  refine ⟨selected.choose,selected.choose_spec.1,?_⟩
  intro T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead ε N hN X normal A v K c φ f amp P
    hT ha ha' hR hf hd hPeak hAmp hV hKc hDₐ hDφ hF hAl hε Y hL hr hK hXY hX
    c₁ v₁ Ccoeff Bnormal Hparent B hB hBM hB₀
    S r U Si old J wt Sc Rc HC Ls Cmass Bword Bflow C H E₀ M₀ E M μ W budget Bpkt Btail χ D
    hOld hφ hNormal hGrad hCB hParentNonneg hOldJet hNormalJet hParentJet
    hAgree hDiff hExact hField hWave hParent hBase hLead hFrequency
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (P.preparedLevelReadouts hT hPeak hAmp).2.1
  have hHC : 0 ≤ HC :=
    add_nonneg (Finset.sum_nonneg fun j hj =>
      add_nonneg (hParentNonneg j (by have := Finset.mem_range.mp hj; omega))
        (Finset.sum_nonneg fun i _ =>
          add_nonneg (P.caps_nonneg i j).1 (mul_nonneg hPeak (P.caps_nonneg i j).2)))
      (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hWeight (n : ℕ) : 0 ≤ weight n P.A P.r := by
    have hRadius := zero_le_one.trans P.radius_one_le
    dsimp only [weight]
    positivity
  have hH : 0 ≤ H := mul_nonneg
    (mul_nonneg selected.choose_spec.1.le (Finset.sum_nonneg fun i _ =>
      add_nonneg (P.caps_nonneg i 0).1 (P.caps_nonneg i 1).1)) (hWeight 3)
  have hMass : 0 ≤ Cmass := mul_nonneg (norm_nonneg _) (mul_nonneg hHC (hWeight 1))
  have hErrors : 0 ≤ E₀ ∧ 0 ≤ M₀ :=
    ⟨by dsimp only [E₀]; positivity,by dsimp only [M₀]; positivity⟩
  exact selected.choose_spec.2 hN P hT ha ha' hR hf hd hPeak hAmp hV hKc hDₐ hDφ hF hAl hε.le
    Y hL hr hK hXY hX c₁ v₁ Ccoeff Bnormal Hparent B hB hBM hB₀
    hOld hφ hNormal hGrad hCB hParentNonneg hOldJet hNormalJet hParentJet
    hAgree hDiff hExact hField hWave hParent hBase hLead
    (preparedPacket_radialErrors_of_frequency hErrors.1 hErrors.2 hε hf hFrequency)

end ChaplyginBlowup.Acoustic
