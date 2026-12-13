import ChaplyginBlowup.SoundConservativeSpatialRate
import ChaplyginBlowup.SoundConservativeFluxTrace
import ChaplyginBlowup.SmoothFourierCoefficientWords

/-! Identify the strong time rate using the true smooth spatial slice of
the same solution. Its original source and both principal products remain. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem HasSpatialWeakDerivativesTo.ae_eq_orderedDerivative_of_smoothBase
    {m : ℕ} {U : List Space → HilbertSpatialL2 K} {u : Space → K}
    (hU : HasSpatialWeakDerivativesTo m U) (hu : ContDiff ℝ ∞ u)
    (h₀ : (U [] : Space → K) =ᵐ[volume] u)
    (w : List Space) (hw : w.length ≤ m) :
    (U w : Space → K) =ᵐ[volume] orderedDerivative w u := by
  induction w with
  | nil => exact h₀
  | cons e w ih =>
    have h : w.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hw
    have hs := contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ w hu.contDiffOn)
    exact (hU w e h).ae_eq_fderiv_of_contDiff hs (ih h.le)

namespace Acoustic

open TimeSobolev

set_option maxHeartbeats 17000000 in
theorem soundConservativeRateTrace_base_ae_symmetric {T : ℝ} (t : Icc (0:ℝ) T)
    (B : List Space → Trace T EnergySpace) (A : Fin 3 → List Space → Trace T EnergySpace)
    (Z U F : Space → AcousticFibre) (g : Space → Space)
    (hZ : ContDiff ℝ ∞ Z) (hU : ContDiff ℝ ∞ U)
    (hA : ∀ i, HasSpatialWeakDerivativesTo 1 (fun w => A i w t))
    (hA₀ : ∀ i, (A i [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal (axis i) (Z x) (U x))
    (hB₀ : (B [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => F x+weightedSoundConservativeLower (g x) (Z x)
        (fderiv ℝ (fun y => (Z y).fst) x) (fderiv ℝ (fun y => (Z y).snd) x) (U x)) :
    (soundConservativeRateTrace B A [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      F x+(∑ i : Fin 3, soundPrincipal (axis i) (Z x) (fderiv ℝ U x (axis i)))+
        linearSoundLowerFromSpatialDerivative (fderiv ℝ Z x) (U x)-
        ∑ i : Fin 3, g x i • soundPrincipal (axis i) (Z x) (U x) := by
  let a (i : Fin 3) (x : Space) := soundPrincipal (axis i) (Z x) (U x)
  let Q (i : Fin 3) := A i [axis i] t
  have hWord (i : Fin 3) : (Q i : Space → AcousticFibre) =ᵐ[volume] fun x => fderiv ℝ (a i) x (axis i) := by
    have hSmooth : ContDiff ℝ ∞ (a i) := ((soundPrincipal (axis i)).contDiff.comp hZ).clm_apply hU
    exact (hA i).ae_eq_orderedDerivative_of_smoothBase hSmooth (hA₀ i) [axis i] (by simp)
  have hRt : soundConservativeRateTrace B A [] t = B [] t+∑ i, Q i := by
    simp only [soundConservativeRateTrace,ContinuousMap.add_apply,ContinuousMap.sum_apply,Q]
  rw [hRt]
  filter_upwards [hB₀,ae_all_iff.mpr hWord,Lp.coeFn_add (B [] t) (∑ i : Fin 3, Q i),
    Lp.coeFn_fun_finsetSum Finset.univ Q] with x hBx hWx hAdd hSum
  rw [show (B [] t+(∑ i : Fin 3, Q i)) x = B [] t x+(∑ i : Fin 3, Q i) x from hAdd,
    show (∑ i : Fin 3, Q i) x = ∑ i : Fin 3, Q i x from hSum,hBx]
  simp only [hWx,a]
  exact soundConservativeSpatialRate_eq_symmetric
    (hZ.differentiable (by simp) x) (hU.differentiable (by simp) x) (F x) (g x)

end Acoustic
end ChaplyginBlowup
