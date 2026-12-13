import ChaplyginBlowup.ScaledSoundCorrectionFromSpatialBounds
import ChaplyginBlowup.WeightedInverseConservativeRows
import ChaplyginBlowup.SoundPhysicalCoefficientFamily
import ChaplyginBlowup.ClosedBackgroundPhysicalTimeWords
import ChaplyginBlowup.PhysicalClosedSlabEssentialBounds
import ChaplyginBlowup.ScaledSlabSobolevBaseTrace

/-! The spatial trace of the Chapter 3 weak inverse, with its given
source and background, supplies the same correction in the scaled space. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 30000000 in
theorem exists_scaledSoundCorrection_of_weakInverseSpatialBounds :
    ∃ D : ℝ, 1 ≤ D ∧
    ∀ {T a R freq : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hR : 1 ≤ R) (hUpper : a ≤ (3:ℝ)/2)
      (hFreq : 1 ≤ freq) {b j : ℕ}, 3 ≤ b → b+2 ≤ j →
    ∀ (c f : SpaceTime → ℝ) (v F : SpaceTime → Space) (W : SlabEnergy T)
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (d C₀ V₀ : ℝ), 0 < d →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ C₀ ∧ ‖v (t,x)‖ ≤ V₀) →
    IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
      (fun z => (conjugatingWeight a R z.2)⁻¹*(W z).fst)
      (fun z => (conjugatingWeight a R z.2)⁻¹ • (W z).snd) →
    ∀ (U S S₁ Z Z₁ : List Space → Trace T EnergySpace),
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t)) →
    (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S w)) (S₁ w t) (Icc 0 T) t) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z₁ w t)) →
    (∀ t, (Z [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x)) →
    (∀ t, (Z₁ [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => directional (1,0) (soundPerturbation v c) (t,x)) →
    let χ := conjugatingWeight a R
    let g (z : SpaceTime) := energyPairMap (χ z.2*f z,χ z.2 • F z)
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    AEStronglyMeasurable g ((timeMeasure T).prod (volume : Measure Space)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => g (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    (∀ t, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) →
    ∀ {A B K Klo : ℝ}, 0 < A → 0 ≤ B → 0 ≤ K → 0 ≤ Klo →
    ‖spatialSobolevTraceSize Z (b+2)‖ ≤ A → ‖spatialSobolevTraceSize Z₁ b‖ ≤ A →
    ‖spatialSobolevTraceSize U j‖ ≤ K*(‖spatialSobolevTraceSize S j‖+B*‖spatialSobolevTraceSize S (b+2)‖) →
    ‖spatialSobolevTraceSize U (b+2)‖ ≤ Klo*‖spatialSobolevTraceSize S (b+2)‖ →
    let p := zero_lt_one.trans_le hFreq
    let H := 6*(D*(2:ℝ)^(9*j^2))^2*(1+A)^2
    let Bt := ‖spatialSobolevTraceSize Z j‖+‖spatialSobolevTraceSize Z₁ (j-1)‖
    ∃ h : ScaledSoundCorrectionSpace hT.le p j,
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 j h = U [] ∧
      ‖h‖ ≤ angularFourierFactor*H*(2+K+Klo)*(‖spatialSobolevTraceSize S j‖+
        ‖spatialSobolevTraceSize S₁ (j-1)‖+(B+Bt)*‖spatialSobolevTraceSize S (b+2)‖) := by
  obtain ⟨D,hD,hRates⟩ := exists_scaledSoundCorrection_of_physicalSpatialBounds
  refine ⟨D,hD,?_⟩
  intro T a R freq hT ha hR hUpper hFreq b j hb hj c f v F W hc hv Pc Pv
    d C₀ V₀ hd hRange hPair U S S₁ Z Z₁ hU hS hS₁ hSt hZ hZ₁ hZ₀ hZ₁₀
    χ g hURep hg hGS hGS₀ A B K Klo hA hB hK hKlo hZLow hZRateLow hSpace hLow p H Bt
  let I := Icc (0:ℝ) T
  let c₀ (t : I) (x : Space) := c (t,x)
  let v₀ (t : I) (x : Space) := v (t,x)
  let c₁ (t : I) (x : Space) := directional (1,0) c (t,x)
  let v₁ (t : I) (x : Space) := directional (1,0) v (t,x)
  have hSub : I ×ˢ (univ : Set Space) ⊆ univ := subset_univ _
  have hcData := Pc.physical_coefficients isOpen_univ hc.contDiffOn hSub
  have hvData := Pv.physical_coefficients isOpen_univ hv.contDiffOn hSub
  have hcDiff (t : I) (x : Space) : DifferentiableAt ℝ c (t,x) := hc.differentiable (by norm_num) _
  have hvDiff (t : I) (x : Space) : DifferentiableAt ℝ v (t,x) := hv.differentiable (by norm_num) _
  have hcS (t : I) : ContDiff ℝ ∞ (c₀ t) := hcData.1 t
  have hvS (t : I) : ContDiff ℝ ∞ (v₀ t) := hvData.1 t
  have hcS₁ (t : I) : ContDiff ℝ ∞ (c₁ t) := hcData.2.1 t
  have hvS₁ (t : I) : ContDiff ℝ ∞ (v₁ t) := hvData.2.1 t
  have hcW (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m c₀ := hcData.2.2.2.1 m
  have hvW (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m v₀ := hvData.2.2.2.1 m
  let hR₀ := zero_lt_one.trans_le hR
  let z (y : SpaceTime) := energyPairMap (c y,v y)
  let z₀ (t : I) (x : Space) := soundPerturbation v c (t,x)
  let z₁ (t : I) (x : Space) := energyPairMap (c₁ t x,v₁ t x)
  let C (y : SpaceTime) := soundPhysicalConservativeCoefficient (conjugatingLogGradient a R)
    (fun x => c (y.1,x)) (fun x => v (y.1,x)) none y.2
  let u (y : SpaceTime) := energyPairMap (χ y.2*(c y^2*((χ y.2)⁻¹*(W y).fst)),
    χ y.2 • ((χ y.2)⁻¹ • (W y).snd))
  have hZrate (t : I) : (Z₁ [] t : Space → AcousticFibre) =ᵐ[volume] z₁ t := by
    filter_upwards [hZ₁₀ t] with x hx
    have hD := energyPairMap.hasFDerivAt.comp ((t:ℝ),x)
      (((hcDiff t x).hasFDerivAt.sub_const (1:ℝ)).prodMk (hvDiff t x).hasFDerivAt)
    have h := congrArg (fun q : SpaceTime →L[ℝ] AcousticFibre => q (1,0)) hD.fderiv
    exact hx.trans h
  have hzS (t : I) : ContDiff ℝ ∞ (fun x => z (t,x)) :=
    energyPairMap.contDiff.comp ((hcS t).prodMk (hvS t))
  have hz₀S (t : I) : ContDiff ℝ ∞ (z₀ t) :=
    energyPairMap.contDiff.comp (((hcS t).sub contDiff_const).prodMk (hvS t))
  have hz₁S (t : I) : ContDiff ℝ ∞ (z₁ t) :=
    energyPairMap.contDiff.comp ((hcS₁ t).prodMk (hvS₁ t))
  have hz₀W (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m z₀ :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl Z z₀ hz₀S (hZ (m+2)) hZ₀
  have hz₁W (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m z₁ :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl Z₁ z₁ hz₁S (hZ₁ (m+2)) hZrate
  let base : AcousticFibre := energyPairMap (1,0)
  have hBase : ‖base‖ ≤ 1 := by
    change ‖WithLp.toLp 2 ((1:ℝ),(0:Space))‖ ≤ 1
    rw [WithLp.prod_norm_eq_of_L2]
    simp
  have hzEq (t : I) : (fun x => z (t,x)) = fun x => base+z₀ t x := by
    funext x
    change energyPairMap (c (t,x),v (t,x)) = energyPairMap (1,0)+energyPairMap (c (t,x)-1,v (t,x))
    rw [← map_add]
    congr 1
    exact Prod.ext (by change c (t,x) = 1+(c (t,x)-1); ring) (zero_add _).symm
  have hzW (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => z (t,x)) := by
    rw [show (fun (t : I) x => z (t,x)) = (fun t x => base+z₀ t x) from funext hzEq]
    exact (HasContinuousBoundedSpatialDerivativesTo.const base).add (hz₀W m)
      (fun _ => contDiff_const) hz₀S
  have hCData (m : ℕ) := soundPhysicalConservativeCoefficient_spatial_path a hR₀
    c₀ v₀ hcS hvS hcW hvW none m
  have hCS (t : I) : ContDiff ℝ ∞ (fun x => C (t,x)) := (hCData 0).1 t
  have hCW (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => C (t,x)) :=
    (hCData m).2
  have hCm : AEStronglyMeasurable C ((timeMeasure T).prod (volume : Measure Space)) := by
    rw [← slabVolume_eq_prod]
    exact ((hCW 0).norm_le_slab_lpNorm hT).1.aestronglyMeasurable
  have hzm : AEStronglyMeasurable z ((timeMeasure T).prod (volume : Measure Space)) :=
    (energyPairMap.continuous.comp (hc.continuous.prodMk hv.continuous)).aestronglyMeasurable
  have hvJac (m : ℕ) :
      HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => velocityJacobian v (t,x)) :=
    (hvW (m+1)).fderiv hvS
  have hJac := ((hvJac 0).norm_le_slab_lpNorm hT).2
  have hJac₀ : ∀ᵐ y ∂slabVolume T, ‖velocityJacobian v y‖ ≤ lpNorm (velocityJacobian v) ⊤ (slabVolume T) := by
    filter_upwards [ae_restrict_mem (slabInterior T).isOpen.measurableSet] with y hy
    exact hJac y ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hcHi (y : SpaceTime) (hy : y ∈ slabInterior T) : ‖c y‖ ≤ C₀ := by
    rw [Real.norm_eq_abs,abs_of_pos (hd.trans_le (hRange y.1 hy.1 y.2).1)]
    exact (hRange y.1 hy.1 y.2).2.1
  obtain ⟨hum,hu,hRows⟩ :=
    weightedInverseOutput_weakFibreConservativeBalance_on_slab (a := a) (R := R)
      hT.le ha c f v F W hc.continuous.measurable hv.continuous.measurable hd
      (fun y hy => (hRange y.1 hy.1 y.2).1) hcHi (fun y hy => (hRange y.1 hy.1 y.2).2.2)
      hJac₀ hc.contDiffOn hv.contDiffOn hPair (U []) (S []) hURep hg hGS
  obtain ⟨M,M₁,hMRep,hMRep₁,hMt,hM,hM₁⟩ :=
    exists_soundPhysicalConservativeMultipliers hT a hR₀ c₀ c₁ v₀ v₁ hcS hvS hcS₁ hvS₁
      hcW hvW hcData.2.2.2.2.1 hvData.2.2.2.2.1
      (Pc.hasDerivWithinAt_physical_word hcDiff hcS) (Pv.hasDerivWithinAt_physical_word hvDiff hvS)
  obtain ⟨Y,hY,hYS⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives U hU
  obtain ⟨w,hValue,_,hBound⟩ := hRates hT hR (by simpa only [abs_of_nonneg ha] using hUpper) hFreq
    hb hj U S S₁ hU hS hS₁ hSt z u g C hzS hCS hzW hCW hzm hum hg hCm hu hGS hRows
    M M₁ hM hM₁ hMt (hMRep none []) (fun i => hMRep (some i) []) base hBase
    (fun t x => Y [] t x) (fun t x => g (t,x)) (hYS []) (hY []) hGS₀ (fun _ _ => rfl)
    z₀ z₁ Z Z₁ hz₀S hz₁S hz₀W hz₁W hZ hZ₁ hZ₀ hZrate hzEq
    (hMRep₁ none []) (fun i => hMRep₁ (some i) []) hA hB hK hKlo hZLow hZRateLow hSpace hLow
  refine ⟨w,ContinuousMap.ext (fun t => ?_),hBound⟩
  exact (scaledSlabSobolevBaseTrace_apply (E := AcousticFibre) hT.le p 2 j w t).trans (hValue t)

end ChaplyginBlowup.Acoustic
