import ChaplyginBlowup.ScaledSoundPhysicalStepLiftsFromInverse
import ChaplyginBlowup.ScaledSoundTrialTimeLayers
import ChaplyginBlowup.NewtonFirstRadiusFromPhysicalStep

/-! Apply the scheduled first-radius bound to the exact weak
inverse and its original negative residual. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 37000000 in
theorem exists_scaledSoundScheduledStep_of_manuscriptWeakInverse
    {Cbg B₀ : ℝ} (hCbg : 0 ≤ Cbg) (hB₀ : 0 ≤ B₀)
    (dHigh a₀ bLin b dBg : ℕ) (hbLin : 3 ≤ bLin) (hb : bLin+2 ≤ b) :
    ∃ K : ℝ, 0 < K ∧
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
      let _Zm (m : ℕ) : X m := scaledSoundCorrectionOfTimeLayers hT.le p (b+m) Z hZ hZt
      let AL : E →L[ℝ] Ftr := angularFourierFactor • Arest
      let BB : E →L[ℝ] E →L[ℝ] Ftr := angularFourierFactor • B
      let J := scaledSoundCorrectionConstraint hT.le p b
      let eNorm (r : ℝ) (u : E) := carlemanOrderNorm (r*G) freq Pm u
      let fNorm (r : ℝ) (f : Ftr) := carlemanOrderNorm (r*G) freq Qm f
      ∀ (n : ℕ) (base z : E),
      let u := base+z
      let r := iterationRadius 1 n
      let δ := radiusLoss n
      let N : Ftr := AL u+BB u u
      let D (w : E) : Ftr := AL w+BB u w+BB w u
      carlemanOrderNorm G freq Pm base ≤ ENNReal.ofReal (Real.exp (B₀*G)) → eNorm r z ≤ 1 →
      S [] = -(Arest u+B u u) →
      Z 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b u →
      (∀ t : Icc (0:ℝ) T, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b u t : Space → AcousticFibre)
        =ᵐ[volume] fun x => χ x • soundPerturbation v c (t,x)) →
      ∃ w : E, D w = -N ∧ J w = 0 ∧
        eNorm (r+δ) w ≤ ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15))*fNorm r N := by
  let q := exists_scaledSoundPhysicalStepLifts_of_manuscriptWeakInverse hCbg hB₀ dHigh a₀ bLin b dBg hbLin hb
  let C := q.choose
  have hData := q.choose_spec
  rcases hData with ⟨hC,hPhysical⟩
  let step := exists_normalizedNewtonFirstRadius_of_physical_step (zero_le_one.trans hC) hB₀
  let K := step.choose
  have hStepData := step.choose_spec
  rcases hStepData with ⟨hK,hSchedule⟩
  refine Exists.intro K (And.intro hK ?_)
  intro T a R freq P A G hT ha hR hUpper hf hP hA hG hLog hLogP hAL hTa
    c c' f v F L Dsrc W hExt hEven hOdd hL hSource hfc hFC hcS hvS hc hv Pc Pv d C₀ V₀ Kv hd hRange hJac hPair
    U S S₁ V V₁ hU hS hS₁ hSt hV hV₁ hV₀ hV₁₀ hInit χ g hDsrc hURep hg hGS hGS₀
    Γ Ebg hFixed hVLow hVRateLow src hSrc growth hSpatial hBg Z hZ hZt hWeight p X Y E Ftr Pm Qm
    Arest B Zm AL BB J eNorm fNorm n base z u r δ N D hBase hz hNeg hZBase hTrial
  have hAt := @hPhysical T a R freq P A G hT ha hR hUpper hf hP hA hG hLog hLogP hAL hTa
    c c' f v F L Dsrc hExt hEven hOdd hL hSource hfc hFC hcS hvS hc hv Pc Pv d C₀ V₀ Kv hd hRange hJac hPair
    U S S₁ V V₁ hU hS hS₁ hSt hV hV₁ hV₀ hV₁₀ hInit hDsrc hURep hg hGS hGS₀ Γ Ebg hFixed hVLow hVRateLow
    hSrc hSpatial hBg Z hZ hZt hWeight u hTrial
  let w := hAt.choose
  let H := hAt.choose_spec.choose
  let Fj := hAt.choose_spec.choose_spec.choose
  have hAt' := hAt.choose_spec.choose_spec.choose_spec
  have hZlow (m : ℕ) : Pm m (Zm m) = u :=
    lowerScaledSoundCorrectionOfTimeLayers_eq_of_baseTrace hT p b m u Z hZ hZt hZBase
  have hPgood (m : ℕ) : Function.Injective (Pm m) :=
    lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT p 2 (Nat.le_add_right b m)
  have hQgood (m : ℕ) : Function.Injective (Qm m) := scaledSoundSourceNewtonReadout_injective hT p (b+m)
  have hForceNeg : angularFourierFactor • S [] = -(angularFourierFactor • (Arest u+B u u)) :=
    (congrArg (fun f : Ftr => angularFourierFactor • f) hNeg).trans (smul_neg _ _)
  have hQneg (m : ℕ) : Qm m (Fj m) = -(angularFourierFactor • (Arest u+B u u)) :=
    (hAt'.2.2.2.1 m).trans hForceNeg
  have hSolve : ∃ (w : E) (H : ∀ m, X m),
      angularFourierFactor • (Arest w+B u w+B w u) = -(angularFourierFactor • (Arest u+B u u)) ∧
      J w = 0 ∧ (∀ m, Pm m (H m) = w) ∧
      ∀ m, ‖H m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
        (‖Fj m‖+(1+‖Zm (m+2)‖)*‖Fj 0‖) :=
    ⟨w,H,hAt'.1,hAt'.2.1,hAt'.2.2.1,hAt'.2.2.2.2.2⟩
  let G₀ := Trace T EnergySpace × HilbertSpatialL2 ℝ
  exact @hSchedule G freq hG hf hLog E Ftr G₀
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    (inferInstanceAs (NormedAddCommGroup Ftr)) (inferInstanceAs (NormedSpace ℝ Ftr))
    (inferInstanceAs (Zero G₀)) X Y
    (fun m => inferInstanceAs (NormedAddCommGroup (X m))) (fun m => inferInstanceAs (NormedSpace ℝ (X m)))
    (fun m => inferInstanceAs (NormedAddCommGroup (Y m))) (fun m => inferInstanceAs (NormedSpace ℝ (Y m)))
    Pm Qm hPgood hQgood angularFourierFactor Arest B J n base z Zm Fj hBase hz hZlow hQneg hSolve

end ChaplyginBlowup.Acoustic
