import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity
import ChaplyginBlowup.SoundConservativeSpatialTraceRate
import ChaplyginBlowup.SoundPhysicalSpatialRateWords

/-! The exact nonlinear sound equation upgrades the same closed-slab
Sobolev solution to joint smoothness. Only one strong time derivative of
each spatial word is needed to start the bootstrap. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 13000000 in
theorem contDiffOn_soundSolution_of_sobolevTimePaths
    {T : ℝ} (hT : 0 < T)
    (U V : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t))
    (hRate : ∀ (w : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U w)) (V w t) (Icc 0 T) (t : ℝ))
    (u : Icc (0:ℝ) T → Space → AcousticFibre)
    (hu : ∀ t, ContDiff ℝ ∞ (u t))
    (hu₀ : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t)
    (hEquation : ∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      ∑ i : Fin 3, soundPrincipal (axis i) (soundRest + u t x) (directional (axis i) (u t) x)) :
    ContDiffOn ℝ ∞ (fun z : SpaceTime => u (projIcc 0 T hT.le z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Space)) := by
  obtain ⟨B, hB, _⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives U hU
  obtain ⟨C, hC, _⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives V hV
  let J (l : List (Fin 3)) (t : ℝ) (x : Space) := B (l.map axis) (projIcc 0 T hT.le t) x
  let Z (l : List (Fin 3)) : SpaceTime → AcousticFibre := Function.uncurry (J l)
  let S := Icc 0 T ×ˢ (univ : Set Space)
  have hZ (l : List (Fin 3)) : Continuous (Z l) :=
    continuous_eval.comp (((B (l.map axis)).continuous.comp
      (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  have hWord (l : List (Fin 3)) (t : Icc (0:ℝ) T) :
      (B (l.map axis) t : Space → AcousticFibre) = orderedDerivative (l.map axis) (u t) := by
    have h := (hU (l.map axis).length t).ae_eq_orderedDerivative_of_smoothBase
      (hu t) (hu₀ t) (l.map axis) le_rfl
    exact Measure.eq_of_ae_eq ((hB (l.map axis) t).symm.trans h)
      (B (l.map axis) t).continuous
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ (hu t).contDiffOn)).continuous
  have hEquationPoint (t : Icc (0:ℝ) T) (x : Space) :
      C [] t x = ∑ i : Fin 3, soundPrincipal (axis i) (soundRest + u t x)
        (directional (axis i) (u t) x) := by
    have hContinuous : Continuous (fun y => ∑ i : Fin 3,
        soundPrincipal (axis i) (soundRest + u t y) (directional (axis i) (u t) y)) :=
      continuous_finsetSum _ fun i _ =>
        ((soundPrincipal (axis i)).continuous.comp ((hu t).continuous.const_add _)).clm_apply
          (contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ (hu t).contDiffOn)).continuous
    exact congrFun (Measure.eq_of_ae_eq ((hC [] t).symm.trans (hEquation t))
      (C [] t).continuous hContinuous) x
  have hCWord (l : List (Fin 3)) (t : Icc (0:ℝ) T) :
      (C (l.map axis) t : Space → AcousticFibre) =
        orderedDerivative (l.map axis) (C [] t : Space → AcousticFibre) := by
    have hSmooth : ContDiff ℝ ∞ (C [] t : Space → AcousticFibre) := by
      rw [show (C [] t : Space → AcousticFibre) = _ from funext (hEquationPoint t)]
      exact ContDiff.sum fun i _ =>
        ((soundPrincipal (axis i)).contDiff.comp (contDiff_const.add (hu t))).clm_apply
          (contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ (hu t).contDiffOn))
    have h := (hV (l.map axis).length t).ae_eq_orderedDerivative_of_smoothBase
      hSmooth (hC [] t) (l.map axis) le_rfl
    exact Measure.eq_of_ae_eq ((hC (l.map axis) t).symm.trans h) (C (l.map axis) t).continuous
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hSmooth.contDiffOn)).continuous
  have hTime (l : List (Fin 3)) (s : ℝ) (hs : s ∈ Icc 0 T) (x : Space) :
      HasDerivWithinAt (fun r => J l r x)
        (soundPhysicalRHS l (fun j => Z j (s,x))) (Icc 0 T) s := by
    let t : Icc (0:ℝ) T := ⟨s,hs⟩
    have h := hasDerivWithinAt_boundedSpatialRepresentative_of_closedTrace hT (U (l.map axis))
      (V (l.map axis)) (B (l.map axis)) (C (l.map axis)) (hRate (l.map axis))
      (hB (l.map axis)) (hC (l.map axis)) t
    have he := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt s h
    change HasDerivWithinAt (fun r => J l r x) (C (l.map axis) t x) (Icc 0 T) s at he
    have hJet (j : List (Fin 3)) : Z j (s,x) = orderedDerivative (j.map axis) (u t) x := by
      change B (j.map axis) (projIcc 0 T hT.le s) x = _
      rw [projIcc_of_mem hT.le hs]
      exact congrFun (hWord j t) x
    rw [show C (l.map axis) t x = orderedDerivative (l.map axis) (C [] t : Space → AcousticFibre) x
      from congrFun (hCWord l t) x, orderedDerivative_soundPhysicalRate (hu t) (hEquationPoint t),
      ← funext hJet] at he
    exact he
  have hJoint (l : List (Fin 3)) (z : SpaceTime) (hz : z ∈ S) :
      HasFDerivWithinAt (Z l) (soundJetDifferential l (fun j => Z j z)) S z := by
    let t : Icc (0:ℝ) T := ⟨z.1,hz.1⟩
    have hDiff := hasFDerivAt_finiteSobolev_boundedSpatialWord
      (fun k => U k t) (hU ((l.map axis).length+3) t) (fun k => B k t)
      (fun k _ => hB k t) (l.map axis) le_rfl z.2
    have hFun : J l z.1 = (B (l.map axis) t : Space → AcousticFibre) := by
      funext x
      simp only [J, projIcc_of_mem hT.le hz.1, t]
    rw [← hFun] at hDiff
    have hDX : HasFDerivAt (J l z.1)
        (soundSpatialDifferential (fun i => Z (i :: l) z)) z.2 := by
      simpa only [soundSpatialDifferential, Z, Function.uncurry, J, List.map_cons,
        projIcc_of_mem hT.le hz.1, t] using hDiff
    exact hasFDerivWithinAt_of_time_and_space (convex_Icc (0:ℝ) T)
      (continuous_soundPhysicalRHS Z hZ l).continuousOn (hTime l) hz.1 hDX
  apply (soundPhysical_contDiffOn_of_joint_derivatives Z (fun l => (hZ l).continuousOn)
    hJoint []).congr
  intro z _
  exact (congrFun (hWord [] (projIcc 0 T hT.le z.1)) z.2).symm

end ChaplyginBlowup.Acoustic
