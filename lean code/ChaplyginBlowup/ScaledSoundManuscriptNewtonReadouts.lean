import ChaplyginBlowup.ScaledSoundCorrectionFromManuscriptInverse
import ChaplyginBlowup.WeightedNewtonBackgroundCost
import ChaplyginBlowup.NewtonPhysicalInverseOrderCost
import ChaplyginBlowup.ScaledSoundCoherentLinearCost
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalReadout

/-! The spatial and time estimates of one manuscript inverse give the
scaled Newton tame bound on the same source, background and increment. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 28000000 in
theorem exists_scaledSoundManuscriptNewtonReadouts
    {Cbg B₀ : ℝ} (hCbg : 0 ≤ Cbg) (hB₀ : 0 ≤ B₀)
    (dHigh a₀ bLin b dBg : ℕ) (hbLin : 3 ≤ bLin) (hb : bLin+2 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T a R freq P A G : ℝ} (hT : 0 < T), 0 ≤ a → 1 ≤ R → a ≤ (3:ℝ)/2 → (hf : 1 ≤ freq) →
        2 ≤ P → 0 < A → 1 ≤ G → Real.log freq ≤ G → Real.log P ≤ B₀*G →
        A ≤ P^a₀ → Real.sqrt T ≤ P^a₀ →
      ∀ (c f : SpaceTime → ℝ) (v F : SpaceTime → Space) (W : SlabEnergy T),
      ContDiff ℝ 2 c → ContDiff ℝ 2 v → ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
      ∀ (d C₀ V₀ : ℝ), 0 < d →
      (∀ t ∈ Ioo 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ C₀ ∧ ‖v (t,x)‖ ≤ V₀) →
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
      let χ := conjugatingWeight a R
      let g (z : SpaceTime) := energyPairMap (χ z.2*f z,χ z.2 • F z)
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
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
      let Zm (m : ℕ) := scaledSoundCorrectionOfTimeLayers hT.le p (b+m) Z hZ hZt
      ∃ (Y : ∀ m, ScaledSoundCorrectionSpace hT.le p (b+m))
        (Fj : ∀ m, ScaledSoundSourceSpace hT.le p (b+m)),
        (∀ m, scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) (Y m) = U []) ∧
        (∀ m, scaledSoundSourceNewtonReadout hT.le p (b+m) (Fj m) = angularFourierFactor • S []) ∧
        ∀ m, ‖Y m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
          (‖Fj m‖+(1+‖Zm (m+2)‖)*‖Fj 0‖) := by
  let q := exists_scaledSoundCorrection_of_manuscriptInverseSpatialBounds
  let D := q.choose
  have hRates := q.choose_spec
  rcases hRates with ⟨hD,hLifts⟩
  apply Exists.imp _ (exists_weightedNewtonLinearCost_of_manuscriptGrowth hD hCbg hB₀ dHigh a₀ bLin b dBg hb)
  intro C hC
  rcases hC with ⟨hC₁,hCost⟩
  constructor
  · exact hC₁
  intro T a R freq P A G hT ha hR hUpper hf hP hA hG hLog hLogP hAL hTa
    c f v F W hc hv Pc Pv d C₀ V₀ hd hRange hPair U S S₁ V V₁ hU hS hS₁ hSt hV hV₁ hV₀ hV₁₀
    χ g hURep hg hGS hGS₀ Γ Ebg hFixed hVLow hVRateLow src hSrc growth hSpatial hBg Z hZ hZt hWeight p Zm
  let K (j : ℕ) := growth j*Real.sqrt T
  let Klo := growth (bLin+2)*Real.sqrt T*(2+angularFourierFactor*P^a₀)
  let H (j : ℕ) := 6*(D*(2:ℝ)^(9*j^2))^2*(1+A)^2
  let B (j : ℕ) := manuscriptBackgroundSobolevNorm j V Γ Ebg+
    (‖spatialSobolevTraceSize V j‖+‖spatialSobolevTraceSize V₁ (j-1)‖)
  let Dbg (j : ℕ) := (1+angularFourierFactor*Cbg)*P^(dBg*(j+1)^2)*Real.exp (239*((j:ℝ)+1)^3)
  let bound (j : ℕ) := angularFourierFactor*H j*(2+K j+Klo)*(‖spatialSobolevTraceSize S j‖+
    ‖spatialSobolevTraceSize S₁ (j-1)‖+B j*‖spatialSobolevTraceSize S (bLin+2)‖)
  have hAt (m : ℕ) : ∃ Y : ScaledSoundCorrectionSpace hT.le p (b+m),
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) Y = U [] ∧ ‖Y‖ ≤ bound (b+m) :=
    hLifts hT ha hR hUpper hf hP hA (dHigh := dHigh) hbLin (hb.trans (Nat.le_add_right b m))
      c f v F W hc hv Pc Pv d C₀ V₀ hd hRange hPair U S S₁ V V₁
      hU hS hS₁ hSt hV hV₁ hV₀ hV₁₀ hURep hg hGS hGS₀ Γ Ebg hFixed hVLow hVRateLow hSrc hSpatial
  let Y (m : ℕ) := (hAt m).choose
  have hY (m : ℕ) : scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) (Y m) = U [] :=
    (hAt m).choose_spec.1
  have hValue (m : ℕ) (t : Icc (0:ℝ) T) :
      scaledSlabSobolevValue (K := AcousticFibre) hT.le p 2 (b+m) t (Y m) = U [] t :=
    (scaledSlabSobolevBaseTrace_apply (E := AcousticFibre) hT.le p 2 (b+m) (Y m) t).symm.trans
      (congrArg (fun W : Trace T EnergySpace => W t) (hY m))
  have hPhysical (m : ℕ) :
      let j := b+m
      ∃ K₁ D₁ B₁ : ℝ, 0 ≤ K₁ ∧ 0 ≤ D₁ ∧ 0 ≤ B₁ ∧
        B₁ ≤ D₁*(1+‖spatialSobolevTraceSize (Z 0) (j+2)‖+‖spatialSobolevTraceSize (Z 1) (j+1)‖) ∧
        ‖Y m‖ ≤ angularFourierFactor*K₁*(‖spatialSobolevTraceSize S j‖+
          ‖spatialSobolevTraceSize S₁ (j-1)‖+B₁*‖spatialSobolevTraceSize S (bLin+2)‖) ∧
        K₁*max 2 (D₁*(1+2/angularFourierFactor))*freq^(j+b+2) ≤
          Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6) := by
    intro j
    have hP₁ : 1 ≤ P := one_le_two.trans hP
    have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
    have hD₀ : 0 ≤ D := zero_le_one.trans hD
    have hα : 0 ≤ angularFourierFactor := angularFourierFactor_pos.le
    have hj : b ≤ j := Nat.le_add_right b m
    refine ⟨H j*(2+K j+Klo),Dbg j,B j,?_,?_,?_,?_,?_,?_⟩
    · dsimp only [H,K,Klo,growth]; positivity
    · dsimp only [Dbg]; positivity
    · dsimp only [B,manuscriptBackgroundSobolevNorm]; positivity
    · exact weightedNewtonBackgroundCoefficient_le_of_offShellBound hP₁ hCbg dBg j V V₁ (Z 0) (Z 1)
        Γ Ebg (hBg j hj) (hWeight j hj)
    · exact (hAt m).choose_spec.2.trans_eq (by dsimp only [bound]; ring)
    · exact hCost hG hf hP₁ hLog hLogP hA.le hAL hTa m
  obtain ⟨Fj,hFj,hBound⟩ := exists_coherentScaledSoundLinearCost_of_physicalBounds (G := G) (C := C)
    hT hf (show 1 ≤ b by omega) hb U S S₁ hS hS₁ hSt Z hZ hZt Y hValue hPhysical
  exact ⟨Y,Fj,hY,hFj,hBound⟩

end ChaplyginBlowup.Acoustic
