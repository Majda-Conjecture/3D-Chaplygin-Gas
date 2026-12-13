import ChaplyginBlowup.WeightedSoundRestLinearTrace
import ChaplyginBlowup.WeightedSoundResidualPhysicalRate
import ChaplyginBlowup.UnweightedSoundTimeLayers
import ChaplyginBlowup.ClosedSoundSobolevSmoothness
import ChaplyginBlowup.OrderedPhysicalSobolevTimeDerivative

/-! The zero trace of the true weighted nonlinear residual yields a joint
smooth solution on the closed slab with the same weighted values and the
original pointwise sound equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 17000000 in
theorem exists_smoothSoundSolution_of_weightedResidual_zero
    {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (b : ℕ) (hb : 2 ≤ b)
    (B : ScaledSoundCorrectionSpace hT.le hf b →L[ℝ]
      ScaledSoundCorrectionSpace hT.le hf b →L[ℝ] Trace T EnergySpace)
    (hB : ∀ (U V : ScaledSoundCorrectionSpace hT.le hf b) (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre),
      Continuous u → ContDiff ℝ ∞ v →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre) =ᵐ[volume] u →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b V t : Space → AcousticFibre) =ᵐ[volume] v →
      (B U V t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R u v)
    (U : ScaledSoundCorrectionSpace hT.le hf b)
    (Z : Fin 3 → List Space → Trace T EnergySpace)
    (hZ : ∀ i m t, HasSpatialWeakDerivativesTo m (fun w => Z i w t))
    (hZt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (Z i.castSucc w)) (Z i.succ w t) (Icc 0 T) t)
    (hBase : Z 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U)
    (hZero : weightedSoundRestLinear hT.le hf b a (zero_lt_one.trans_le hR) U+B U U = 0) :
    ∃ u : Icc (0:ℝ) T → Space → AcousticFibre,
      (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre)
        =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime => u (projIcc 0 T hT.le z.1) z.2)
        (Icc 0 T ×ˢ (univ : Set Space)) ∧
      ∀ (t : Icc (0:ℝ) T) (x : Space),
        HasDerivWithinAt (fun s => u (projIcc 0 T hT.le s) x)
          (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u t x) (directional (axis i) (u t) x))
          (Icc 0 T) (t:ℝ) := by
  let χ := conjugatingWeight a R
  let g := conjugatingLogGradient a R
  have hχ : ContDiff ℝ ∞ χ := conjugatingWeight_contDiff a R
  have hPos (x : Space) := (conjugatingWeight_pos a R x).ne'
  have hInv : ContDiff ℝ ∞ (fun x => (χ x)⁻¹) := hχ.inv hPos
  obtain ⟨A,hA,hAs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives (Z 0) (hZ 0)
  obtain ⟨C,hC,hCs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives (Z 1) (hZ 1)
  let U₀ (t : Icc (0:ℝ) T) : Space → AcousticFibre := A [] t
  let U₁ (t : Icc (0:ℝ) T) : Space → AcousticFibre := C [] t
  have h0 (t : Icc (0:ℝ) T) :
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre)
        =ᵐ[volume] U₀ t := by
    rw [← hBase]
    exact hA [] t
  have h1 (t : Icc (0:ℝ) T) :
      scaledSlabSobolevWordTrace (E := AcousticFibre) hT.le hf 2 b 1 [] U t = Z 1 [] t := by
    have hLow : ([] : List Space).length ≤ b-((0:Fin 2).succ.val) := by simp
    have h := scaledSlabSobolevWordTrace_hasDerivWithinAt hT.le hf 2 b U (0:Fin 2) [] hLow t
    change HasDerivWithinAt (traceExtension hT.le
      (scaledSlabSobolevWordTrace (E := AcousticFibre) hT.le hf 2 b 0 [] U))
      (scaledSlabSobolevWordTrace (E := AcousticFibre) hT.le hf 2 b 1 [] U t) (Icc 0 T) t at h
    rw [scaledSlabSobolevWordTrace_zero_nil,← hBase] at h
    have hRate : HasDerivWithinAt (traceExtension hT.le (Z 0 [])) (Z 1 [] t) (Icc 0 T) t := hZt 0 [] t
    have hUnique := uniqueDiffOn_Icc hT (t:ℝ) t.property
    exact (h.derivWithin hUnique).symm.trans (hRate.derivWithin hUnique)
  have hEq (t : Icc (0:ℝ) T) (x : Space) :
      U₁ t x-(∑ i : Fin 3, soundPrincipal (axis i) soundRest
        (directional (axis i) (U₀ t) x-(g x i) • U₀ t x))+
        weightedSoundBilinearValue a R (U₀ t) (U₀ t) x = 0 := by
    let L := weightedSoundRestLinear hT.le hf b a (zero_lt_one.trans_le hR) U t
    let Q := B U U t
    let p (x : Space) := U₁ t x-(∑ i : Fin 3, soundPrincipal (axis i) soundRest
      (directional (axis i) (U₀ t) x-(g x i) • U₀ t x))+
        weightedSoundBilinearValue a R (U₀ t) (U₀ t) x
    have hL : (L : Space → AcousticFibre) =ᵐ[volume] fun x => U₁ t x-
        (∑ i : Fin 3, soundPrincipal (axis i) soundRest
          (directional (axis i) (U₀ t) x-(g x i) • U₀ t x)) :=
      weightedSoundRestLinear_ae hT.le hf _ b (by omega) U t (U₀ t) (U₁ t) (hAs [] t)
        (h0 t) (by rw [h1]; exact hC [] t)
    have hQ := hB U U t (U₀ t) (U₀ t) (hAs [] t).continuous (hAs [] t) (h0 t) (h0 t)
    have hState : L+Q = 0 := by
      have h := congrArg (fun J : Trace T EnergySpace => J t) hZero
      exact h
    have hLp : (L+Q : EnergySpace) =ᵐ[volume] p := by
      filter_upwards [hL,hQ,Lp.coeFn_add L Q] with y hl hq hadd
      change _ = L y+Q y at hadd
      rw [hadd,hl]
      change Q y = weightedSoundBilinearValue a R (U₀ t) (U₀ t) y at hq
      rw [hq]
    have hGrad (i : Fin 3) : Continuous (fun y => directional (axis i) (U₀ t) y-(g y i) • U₀ t y) :=
      ((contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ (hAs [] t).contDiffOn)).continuous).sub
        (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
          (conjugatingLogGradient_contDiff a (zero_lt_one.trans_le hR)).continuous).smul (hAs [] t).continuous)
    have hQCont : Continuous (weightedSoundBilinearValue a R (U₀ t) (U₀ t)) := by
      unfold weightedSoundBilinearValue
      apply Continuous.neg
      exact continuous_finsetSum _ fun i _ => hInv.continuous.smul
        (((soundPrincipal (axis i)).continuous.comp (hAs [] t).continuous).clm_apply (hGrad i))
    have hp : Continuous p := ((hCs [] t).continuous.sub
      (continuous_finsetSum _ fun i _ => (soundPrincipal (axis i) soundRest).continuous.comp (hGrad i))).add hQCont
    rw [hState] at hLp
    have hAE : (fun _ : Space => (0:AcousticFibre)) =ᵐ[volume] p :=
      (Lp.coeFn_zero (E := AcousticFibre) (p := 2) (μ := (volume : Measure Space))).symm.trans hLp
    exact (congrFun (Measure.eq_of_ae_eq hAE continuous_const hp) x).symm
  let u (t : Icc (0:ℝ) T) (x : Space) := (χ x)⁻¹ • U₀ t x
  let v (t : Icc (0:ℝ) T) (x : Space) := (χ x)⁻¹ • U₁ t x
  obtain ⟨Y,hY,hY₀,hYt,_⟩ := exists_unweightedSoundTimeLayers hT.le ha ha' hR 2 Z hZ hZt
  have hu (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (u t) := hInv.smul (hAs [] t)
  have hv (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (v t) := hInv.smul (hCs [] t)
  have hY0 (t : Icc (0:ℝ) T) : (Y 0 [] t : Space → AcousticFibre) =ᵐ[volume] u t := by
    filter_upwards [hY₀ 0 t, hA [] t] with x h₀ h₁
    change Z 0 [] t x = U₀ t x at h₁
    simpa only [u,h₁] using h₀
  have hY1 (t : Icc (0:ℝ) T) : (Y 1 [] t : Space → AcousticFibre) =ᵐ[volume] v t := by
    filter_upwards [hY₀ 1 t, hC [] t] with x h₀ h₁
    change Z 1 [] t x = U₁ t x at h₁
    simpa only [v,h₁] using h₀
  have hVeq (t : Icc (0:ℝ) T) (x : Space) :
      v t x = ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u t x) (directional (axis i) (u t) x) :=
    soundPhysicalRate_of_weightedPerturbationResidual a R (U₀ t) (U₁ t) (hAs [] t) (hEq t) x
  have hRaw (w : List Space) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT.le (Y 0 w)) (Y 1 w t) (Icc 0 T) t := hYt 0 w t
  refine ⟨u,?_,contDiffOn_soundSolution_of_sobolevTimePaths hT (Y 0) (Y 1)
    (hY 0) (hY 1) hRaw u hu hY0 (fun t => (hY1 t).trans (Eventually.of_forall (hVeq t))),?_⟩
  · intro t
    filter_upwards [h0 t] with x hx
    change _ = χ x • ((χ x)⁻¹ • U₀ t x)
    rw [smul_smul,mul_inv_cancel₀ (hPos x),one_smul]
    exact hx
  · intro t x
    have h := hasDerivWithinAt_orderedPhysicalSobolevWords hT (Y 0) (Y 1) (hY 0) (hY 1)
      hRaw u v hu hv hY0 hY1 [] t x
    simpa only [orderedDerivative,hVeq t x] using h

end ChaplyginBlowup.Acoustic
