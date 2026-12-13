import ChaplyginBlowup.SoundConservativeSpatialTraceRate

/-! Put the spatial weight on the correction inside the actual
linearized products. The rest state contributes a constant operator. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14000000 in
theorem soundSpatialRate_eq_weightedProducts {x : Space}
    {Z U : Space → AcousticFibre} (hZ : DifferentiableAt ℝ Z x)
    (F base : AcousticFibre) (g : Space) :
    let P (i : Fin 3) := soundPrincipal (axis i)
    let B (y : Space) := Z y-base
    let J (i : Fin 3) := fderiv ℝ U x (axis i)-g i • U x
    F+(∑ i : Fin 3, P i (Z x) (fderiv ℝ U x (axis i)))+
      linearSoundLowerFromSpatialDerivative (fderiv ℝ Z x) (U x)-
      (∑ i : Fin 3, g i • P i (Z x) (U x)) =
      F+∑ i : Fin 3, (P i base (J i)+P i (B x) (J i)+P i (U x) (fderiv ℝ B x (axis i))) := by
  intro P B J
  have hB : fderiv ℝ B x = fderiv ℝ Z x := (hZ.hasFDerivAt.sub_const base).fderiv
  have hD : linearSoundLowerFromSpatialDerivative (fderiv ℝ Z x) (U x) =
      ∑ i : Fin 3, P i (U x) (fderiv ℝ Z x (axis i)) := by
    simp only [P,linearSoundLowerFromSpatialDerivative,sum_apply,comp_apply,apply_apply,flip_apply]
  have hJ (i : Fin 3) : P i (Z x) (J i) =
      P i (Z x) (fderiv ℝ U x (axis i))-g i • P i (Z x) (U x) := by
    simp only [J,map_sub,map_smul]
  have hRest (i : Fin 3) : P i base (J i)+P i (B x) (J i) = P i (Z x) (J i) := by
    change P i base (J i)+P i (Z x-base) (J i) = _
    simp only [map_sub,sub_apply]
    abel
  rw [hB,hD]
  simp_rw [hRest,hJ]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 13000000 in
theorem soundConservativeRateTrace_base_ae_weightedProducts {T : ℝ} (t : Icc (0:ℝ) T)
    (B : List Space → Trace T EnergySpace) (A : Fin 3 → List Space → Trace T EnergySpace)
    (Z U F : Space → AcousticFibre) (g : Space → Space)
    (hZ : ContDiff ℝ ∞ Z) (hU : ContDiff ℝ ∞ U)
    (hA : ∀ i, HasSpatialWeakDerivativesTo 1 (fun w => A i w t))
    (hA₀ : ∀ i, (A i [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal (axis i) (Z x) (U x))
    (hB₀ : (B [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => F x+weightedSoundConservativeLower (g x) (Z x)
        (fderiv ℝ (fun y => (Z y).fst) x) (fderiv ℝ (fun y => (Z y).snd) x) (U x)) :
    let J (i : Fin 3) (x : Space) := fderiv ℝ U x (axis i)-g x i • U x
    (soundConservativeRateTrace B A [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      F x+∑ i : Fin 3, (soundPrincipal (axis i) soundRest (J i x)+
        soundPrincipal (axis i) (Z x-soundRest) (J i x)+
        soundPrincipal (axis i) (U x) (fderiv ℝ (fun y => Z y-soundRest) x (axis i))) := by
  intro J
  filter_upwards [soundConservativeRateTrace_base_ae_symmetric t B A Z U F g hZ hU hA hA₀ hB₀]
    with x hx
  exact hx.trans (soundSpatialRate_eq_weightedProducts (hZ.differentiable (by simp) x) (F x) soundRest (g x))

end ChaplyginBlowup.Acoustic
