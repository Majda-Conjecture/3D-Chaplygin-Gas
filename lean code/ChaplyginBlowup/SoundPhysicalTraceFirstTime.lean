import ChaplyginBlowup.SoundConservativeStrongTimePhysical
import ChaplyginBlowup.SpatialMultiplierTraceProduct
import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! Build the actual conservative source and flux traces from the
weighted physical solution and its background. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 16500000 in
theorem exists_soundPhysicalTrace_strongFirstTime {T : ℝ} (hT : 0 < T)
    (U G : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hG : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => G w t))
    (z u g : SpaceTime → AcousticFibre) (C : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (hz : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => z (t,x)))
    (hC : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => C (t,x)))
    (hzW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => z (t,x)))
    (hCW : ∀ m, HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => C (t,x)))
    (hzm : AEStronglyMeasurable z ((timeMeasure T).prod (volume : Measure Space)))
    (hum : AEStronglyMeasurable u ((timeMeasure T).prod (volume : Measure Space)))
    (hgm : AEStronglyMeasurable g ((timeMeasure T).prod (volume : Measure Space)))
    (hCm : AEStronglyMeasurable C ((timeMeasure T).prod (volume : Measure Space)))
    (hu : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (U []) t : Space → AcousticFibre))
    (hg : ∀ᵐ t ∂timeMeasure T, (fun x => g (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (G []) t : Space → AcousticFibre))
    (hEq : ∀ i, WeakBalanceOn (Ioo 0 T) (fun y => soundFibreCoordinate i (u y))
      (fun y => weightedSoundConservativeFluxRow i (z y) (u y))
      (fun y => soundFibreCoordinate i (g y+C y (u y)))) :
    ∃ (B : List Space → Trace T EnergySpace) (A : Fin 3 → List Space → Trace T EnergySpace),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => B w t)) ∧
      (∀ i m t, HasSpatialWeakDerivativesTo m (fun w => A i w t)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => g (t,x)+C (t,x) (u (t,x))) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT.le (B []) t : Space → AcousticFibre)) ∧
      (∀ j, ∀ᵐ t ∂timeMeasure T, (fun x => soundPrincipal (axis j) (z (t,x)) (u (t,x))) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT.le (A j []) t : Space → AcousticFibre)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => soundConservativeRateTrace B A w t)) ∧
      ∀ (w : List Space) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w))
        (soundConservativeRateTrace B A w t) (Icc 0 T) t := by
  let I := Icc (0:ℝ) T
  let P (j : Fin 3) (t : I) (x : Space) := soundPrincipal (axis j) (z (t,x))
  have hP (j : Fin 3) (t : I) : ContDiff ℝ ∞ (P j t) :=
    (soundPrincipal (axis j)).contDiff.comp (hz t)
  have hPW (j : Fin 3) (m : ℕ) : HasContinuousBoundedSpatialDerivativesTo m (P j) :=
    (hzW m).map (soundPrincipal (axis j)) hz
  choose A hA₀ hA using fun j => exists_spatialMultiplierTraceProduct_of_boundedWords
    hT.le (P j) (hP j) (hPW j) U hU
  obtain ⟨L,hL₀,hL⟩ := exists_spatialMultiplierTraceProduct_of_boundedWords hT.le
    (fun (t : I) x => C (t,x)) hC hCW U hU
  let B (w : List Space) := G w+L w
  have hB (m : ℕ) (t : I) : HasSpatialWeakDerivativesTo m (fun w => B w t) :=
    fun w e hw => (hG m t w e hw).add (hL m t w e hw)
  have hB₀ : ∀ᵐ t ∂timeMeasure T, (fun x => g (t,x)+C (t,x) (u (t,x))) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (B []) t : Space → AcousticFibre) := by
    have hI : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hu,hg,hI] with t ht hGt hTI
    let s : I := ⟨t,⟨hTI.1.le,hTI.2⟩⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    simp only [traceExtension,hs] at ht hGt ⊢
    filter_upwards [ht,hGt,hL₀ s,Lp.coeFn_add (G [] s) (L [] s)] with x hx hGx hLx hAdd
    change g (t,x)+C (t,x) (u (t,x)) = (G [] s+L [] s) x
    exact (congrArg₂ (·+·) hGx ((congrArg (C (t,x)) hx).trans hLx.symm)).trans hAdd.symm
  have hA₀' (j : Fin 3) : ∀ᵐ t ∂timeMeasure T, (fun x => soundPrincipal (axis j) (z (t,x)) (u (t,x))) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (A j []) t : Space → AcousticFibre) := by
    have hI : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hu,hI] with t ht hTI
    let s : I := ⟨t,⟨hTI.1.le,hTI.2⟩⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    simp only [traceExtension,hs] at ht ⊢
    filter_upwards [ht,hA₀ j s] with x hx hAx
    exact (congrArg (soundPrincipal (axis j) (z (t,x))) hx).trans hAx.symm
  have hApply : Continuous (fun p : (AcousticFibre →L[ℝ] AcousticFibre) × AcousticFibre => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm (j : Fin 3) : AEStronglyMeasurable (fun y => soundPrincipal (axis j) (z y) (u y))
      ((timeMeasure T).prod (volume : Measure Space)) :=
    hApply.comp_aestronglyMeasurable
      (((soundPrincipal (axis j)).continuous.comp_aestronglyMeasurable hzm).prodMk hum)
  have hRowm (i : Option (Fin 3)) :
      AEStronglyMeasurable (fun y => ∑ j : Fin 3,
        soundFibreCoordinate i (soundPrincipal (axis j) (z y) (u y)) • axis j)
        ((timeMeasure T).prod (volume : Measure Space)) :=
    Finset.aestronglyMeasurable_fun_sum _ (fun j _ =>
      ((soundFibreCoordinate i).continuous.comp_aestronglyMeasurable (hm j)).smul
        aestronglyMeasurable_const)
  refine ⟨B,A,hB,hA,hB₀,hA₀',fun m t => hasSpatialWeakDerivativesTo_soundConservativeRateTrace B A t
    (hB m t) (fun i => hA i (m+1) t),?_⟩
  exact soundConservativeRateTrace_hasDerivWithinAt_of_physical hT U B A hU hB hA u
    (fun y => g y+C y (u y)) (fun j y => soundPrincipal (axis j) (z y) (u y)) hEq
    hum (hgm.add (hApply.comp_aestronglyMeasurable (hCm.prodMk hum))) hRowm hu hB₀ hA₀'

end ChaplyginBlowup.Acoustic
