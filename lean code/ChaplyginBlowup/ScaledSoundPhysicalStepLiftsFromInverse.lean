import ChaplyginBlowup.ScaledSoundManuscriptNewtonReadouts
import ChaplyginBlowup.ScaledSoundNewtonStepFromWeakInverse

/-! The actual weak inverse gives one exact physical Newton step
and the tame estimates of its compatible scaled lifts. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 37000000 in
theorem exists_scaledSoundPhysicalStepLifts_of_manuscriptWeakInverse
    {Cbg B₀ : ℝ} (hCbg : 0 ≤ Cbg) (hB₀ : 0 ≤ B₀)
    (dHigh a₀ bLin b dBg : ℕ) (hbLin : 3 ≤ bLin) (hb : bLin+2 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T a R freq P A G : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hR : 1 ≤ R), a ≤ (3:ℝ)/2 → (hf : 1 ≤ freq) →
        2 ≤ P → 0 < A → 1 ≤ G → Real.log freq ≤ G → Real.log P ≤ B₀*G →
        A ≤ P^a₀ → Real.sqrt T ≤ P^a₀ →
      ∀ (c c' f : SpaceTime → ℝ) (v F : SpaceTime → Space)
        (L : SlabEnergy T →L[ℝ] Trace T EnergySpace) (Dsrc : SlabEnergy T),
      let W := jointEnergyTrace hT.le (L Dsrc)
      EqOn c' c (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x)) →
      (∀ t ∈ Icc (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ q, soundTraceReflection T (L q) = L (soundSlabReflection T q)) →
      (∀ (t : Icc (0:ℝ) T) x, (F (t,x),f (t,x)) = -soundResidual v c (t,x)) →
      Continuous f → Continuous F →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
      ContDiff ℝ 2 c → ContDiff ℝ 2 v → ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
      ∀ (d C₀ V₀ Kv : ℝ), 0 < d →
      (∀ t ∈ Ioo 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ C₀ ∧ ‖v (t,x)‖ ≤ V₀) →
      (∀ᵐ y ∂slabVolume T, ‖velocityJacobian v y‖ ≤ Kv) →
      IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
        (fun z => (conjugatingWeight a R z.2)⁻¹*(W z).fst)
        (fun z => (conjugatingWeight a R z.2)⁻¹ • (W z).snd) →
      ∀ (U S S₁ V V₁ : List Space → Trace T EnergySpace),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t)) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S w)) (S₁ w t) (Icc 0 T) t) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V₁ w t)) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x)) →
      (∀ t, (V₁ [] t : Space → AcousticFibre) =ᵐ[volume] fun x => directional (1,0) (soundPerturbation v c) (t,x)) →
      acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0 →
      let χ := conjugatingWeight a R
      let g (z : SpaceTime) := energyPairMap (χ z.2*f z,χ z.2 • F z)
      (Dsrc : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
        (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • F z)) →
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
      AEStronglyMeasurable g ((timeMeasure T).prod (volume : Measure Space)) →
      (∀ᵐ t ∂timeMeasure T, (fun x => g (t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
      (∀ t, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) →
      ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
      (3:ℝ)^(bLin+3)*weightedInverseBackgroundSobolevNorm (bLin+2) V Γ Ebg ≤ P^a₀ →
      ‖spatialSobolevTraceSize V (bLin+2)‖ ≤ A → ‖spatialSobolevTraceSize V₁ bLin‖ ≤ A →
      let src (l : List Space) := traceToLp hT.le (S l)
      (∀ m, HasTimeL2SpatialWeakDerivativesTo m src) →
      let growth (i : ℕ) := P^(dHigh*(i+1)^2)*Real.exp ((dHigh:ℝ)*((i:ℝ)+1)^5)
      (∀ i, bLin ≤ i → angularFourierFactor*‖spatialSobolevTraceSize U i‖ ≤ growth i*
        (angularFourierFactor*weightedInverseSourceSobolevNorm src i+
          manuscriptBackgroundSobolevNorm i V Γ Ebg*(angularFourierFactor*weightedInverseSourceSobolevNorm src bLin))) →
      (∀ j, b ≤ j → weightedInverseBackgroundSobolevNorm j V Γ Ebg ≤
        Cbg*P^(dBg*(j+1)^2)*Real.exp (127*((j:ℝ)+1)^3)*
          (1+‖spatialSobolevTraceSize V (j+2)‖+‖spatialSobolevTraceSize V₁ (j+1)‖)) →
      ∀ (Z : Fin 3 → List Space → Trace T EnergySpace)
        (hZ : ∀ i m t, HasSpatialWeakDerivativesTo m (fun w => Z i w t))
        (hZt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
          (traceExtension hT.le (Z i.castSucc w)) (Z i.succ w t) (Icc 0 T) t),
      (∀ j, b ≤ j → 1+‖spatialSobolevTraceSize V (j+2)‖+‖spatialSobolevTraceSize V₁ (j+1)‖ ≤
        (2:ℝ)^(2*(j+2)+4*(j+3)^3)*
          (1+‖spatialSobolevTraceSize (Z 0) (j+2)‖+‖spatialSobolevTraceSize (Z 1) (j+1)‖)) →
      let p := zero_lt_one.trans_le hf
      let X (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le p (b+m)
      let Y (m : ℕ) : Type := ScaledSoundSourceSpace hT.le p (b+m)
      let E : Type := ScaledSoundCorrectionSpace hT.le p b
      let Ftr : Type := Trace T EnergySpace
      let Pm (m : ℕ) : X m →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      let Qm (m : ℕ) : Y m →L[ℝ] Ftr := scaledSoundSourceNewtonReadout hT.le p (b+m)
      let Arest := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hR)
      let B := weightedSoundBilinear hT.le p ha (zero_lt_one.trans_le hR) b (by omega)
      let Zm (m : ℕ) : X m := scaledSoundCorrectionOfTimeLayers hT.le p (b+m) Z hZ hZt
      ∀ (u : E),
      (∀ t : Icc (0:ℝ) T, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b u t : Space → AcousticFibre)
        =ᵐ[volume] fun x => χ x • soundPerturbation v c (t,x)) →
      ∃ (w : E) (H : ∀ m, X m) (Fj : ∀ m, Y m),
        angularFourierFactor • (Arest w+B u w+B w u) = -(angularFourierFactor • (Arest u+B u u)) ∧
        scaledSoundCorrectionConstraint hT.le p b w = 0 ∧
        (∀ m, Pm m (H m) = w) ∧ (∀ m, Qm m (Fj m) = angularFourierFactor • S []) ∧
        (∀ m, scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) (H m) = U []) ∧
        ∀ m, ‖H m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
          (‖Fj m‖+(1+‖Zm (m+2)‖)*‖Fj 0‖) := by
  let q := exists_scaledSoundManuscriptNewtonReadouts hCbg hB₀ dHigh a₀ bLin b dBg hbLin hb
  let C := q.choose
  have hReadData := q.choose_spec
  rcases hReadData with ⟨hC,hRead⟩
  refine Exists.intro C (And.intro hC ?_)
  intro T a R freq P A G hT ha hR hUpper hf hP hA hG hLog hLogP hAL hTa
    c c' f v F L Dsrc W hExt hEven hOdd hL hSource hfc hFC hcS hvS hc hv Pc Pv d C₀ V₀ Kv hd hRange hJac hPair
    U S S₁ V V₁ hU hS hS₁ hSt hV hV₁ hV₀ hV₁₀ hInit χ g hDsrc hURep hg hGS hGS₀
    Γ Ebg hFixed hVLow hVRateLow src hSrc growth hSpatial hBg Z hZ hZt hWeight p X Y E Ftr Pm Qm
    Arest B Zm u hTrial
  have hUOrig := manuscriptNewtonCorrectionTrace_ae_of_eqOn hT.le c c' W (U []) hExt hURep
  have hReadouts := @hRead T a R freq P A G hT ha hR hUpper hf hP hA hG hLog hLogP hAL hTa
    c f v F W hc hv Pc Pv d C₀ V₀ hd hRange hPair U S S₁ V V₁ hU hS hS₁ hSt hV hV₁ hV₀ hV₁₀
    hUOrig hg hGS hGS₀ Γ Ebg hFixed hVLow hVRateLow hSrc hSpatial hBg Z hZ hZt hWeight
  let I := hReadouts.choose
  let Fj := hReadouts.choose_spec.choose
  have hData := hReadouts.choose_spec.choose_spec
  let bnd (m : ℕ) := Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
    (‖Fj m‖+(1+‖Zm (m+2)‖)*‖Fj 0‖)
  have hLift (m : ℕ) : ∃ Wm : X m,
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) Wm = U [] ∧ ‖Wm‖ ≤ bnd m :=
    ⟨I m,hData.1 m,hData.2.2 m⟩
  have hb₃ : 3 ≤ b := by omega
  have hStep := exists_scaledSoundNewtonStep_of_weakInverseLifts hT p ha (zero_lt_one.trans_le hR) b hb₃ u
    c c' f v F hExt hc hv Pc Pv hEven hOdd hvS hcS hd hRange hJac hSource hfc hFC L Dsrc hL
    U S S₁ hU hS hS₁ hSt hInit hDsrc hPair hURep hGS hGS₀ hTrial bnd hLift
  let w := hStep.choose
  let H := hStep.choose_spec.choose
  have hStepAt := hStep.choose_spec.choose_spec
  exact ⟨w,H,Fj,hStepAt.1,hStepAt.2.1,hStepAt.2.2.1,hData.2.1,hStepAt.2.2.2.1,hStepAt.2.2.2.2⟩

end ChaplyginBlowup.Acoustic
