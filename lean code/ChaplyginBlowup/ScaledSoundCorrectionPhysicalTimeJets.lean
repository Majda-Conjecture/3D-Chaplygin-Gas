import ChaplyginBlowup.ClosedSobolevSpaceTimeExtensionWithWords
import ChaplyginBlowup.UnweightedSoundTimeLayers

/-! The weighted correction's three time layers represent the actual
physical correction and its first two time derivatives on the same slab. -/

noncomputable section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12500000 in
theorem exists_physicalTimeJets_of_weightedCorrectionLayers {T a R : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t))
    (hUt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) :
    ∃ z : Fin 3 → ℝ → Space → AcousticFibre,
      ContDiff ℝ 2 (fun y : SpaceTime => z 0 y.1 y.2) ∧
      (∀ i t, Continuous (z i t)) ∧
      (∀ (i : Fin 2) t x, HasDerivAt (fun s => z i.castSucc s x) (z i.succ t x) t) ∧
      ∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • z i t x := by
  obtain ⟨V,hV,hUV,hVt,_⟩ := exists_unweightedSoundTimeLayers hT.le ha hUpper hR 2 U hU hUt
  obtain ⟨F,G,H,hRep,hDeriv,_,hC₂,_⟩ :=
    exists_joint_contDiffTwo_extension_with_spatialWords_of_sobolevTimePaths (E := AcousticFibre)
      hT (V 0) (V 1) (V 2) (hV 0) (hV 1) (hV 2) (hVt 0) (hVt 1)
  let z : Fin 3 → ℝ → Space → AcousticFibre := ![fun t x => F [] t x,fun t x => G [] t x,fun t x => H [] t x]
  have hz₀ (t : ℝ) : z 0 t = (F [] t : Space → AcousticFibre) := rfl
  have hz₁ (t : ℝ) : z 1 t = (G [] t : Space → AcousticFibre) := rfl
  have hz₂ (t : ℝ) : z 2 t = (H [] t : Space → AcousticFibre) := rfl
  have hContinuous (i : Fin 3) (t : ℝ) : Continuous (z i t) := by
    fin_cases i
    · exact (F [] t).continuous
    · exact (G [] t).continuous
    · exact (H [] t).continuous
  have hTime (i : Fin 2) (t : ℝ) (x : Space) :
      HasDerivAt (fun s => z i.castSucc s x) (z i.succ t x) t := by
    let ev : (Space →ᵇ AcousticFibre) →L[ℝ] AcousticFibre := BoundedContinuousFunction.evalCLM ℝ x
    fin_cases i
    · exact ev.hasFDerivAt.comp_hasDerivAt t (hDeriv [] t).1
    · exact ev.hasFDerivAt.comp_hasDerivAt t (hDeriv [] t).2
  refine ⟨z,hC₂ [],hContinuous,hTime,?_⟩
  intro i t
  have hVRep : (V i [] t : Space → AcousticFibre) =ᵐ[volume] z i t := by
    fin_cases i
    · exact (hRep [] t).1
    · exact (hRep [] t).2.1
    · exact (hRep [] t).2.2
  filter_upwards [hVRep,hUV i t] with x hx hW
  have h := congrArg (fun w : AcousticFibre => conjugatingWeight a R x • w) (hW.symm.trans hx)
  simpa only [smul_smul,mul_inv_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul] using h

end ChaplyginBlowup.Acoustic
