import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.SoundMeanJointRegularity
import ChaplyginBlowup.SoundPhysicalRHSUniformTrace

/-! The prepared Cauchy solution has zero actual sound residual on
the closed slab, including both time faces. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 14400000 in
theorem soundJetResidualWithin_zero_of_preparedTrace {T : ℝ} (hT : 0 < T)
    {W : SpaceTime → SoundState} (Z : Word → Trace T Cᵇ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    DifferentiableOn ℝ W S →
    (∀ (t : I) x, soundFibreEquiv (W (t,x)) = soundRest+Z [] t x) →
    (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
    (∀ l, ∃ F : I → Cᵇ, (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
      ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
    EqOn (fun z => soundJetResidual (W z) (fderivWithin ℝ W S z)) 0 S := by
  intro I S hW hZW hSpace hTime
  choose D hD using fun l => exists_soundPhysicalRHS_uniformTrace Z l
  have hDt (l : Word) (t : I) : HasDerivWithinAt (traceExtension hT.le (Z l)) (D l t) I t := by
    obtain ⟨F,hF,hFt⟩ := hTime l
    have he : F t = D l t := BoundedContinuousFunction.ext fun x => (hF t x).trans (hD l t x).symm
    exact he ▸ hFt t
  let U (z : SpaceTime) : AcousticFibre := traceExtension hT.le (Z []) z.1 z.2
  have hEquiv : EqOn (soundFibreEquiv ∘ W) (fun z => soundRest+U z) S := by
    rintro ⟨s,x⟩ hs
    let t : I := ⟨s,hs.1⟩
    change soundFibreEquiv (W (s,x)) = soundRest+Z [] (projIcc 0 T hT.le s) x
    rw [show projIcc 0 T hT.le s = t from projIcc_of_mem hT.le hs.1]
    exact hZW t x
  have hRead := soundMean_trace_contDiffOn_one hT Z D hSpace hDt []
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  rintro ⟨s,x⟩ hs
  let t : I := ⟨s,hs.1⟩
  have hDer :
      fderivWithin ℝ (soundFibreEquiv ∘ W) S (s,x) = fderivWithin ℝ U S (s,x) := by
    rw [← fderivWithin_congr hEquiv.symm ((hEquiv hs).symm)]
    exact (((hRead.1.differentiableOn one_ne_zero _ hs).hasFDerivWithinAt).const_add
      soundRest).fderivWithin (hS _ hs)
  apply soundFibreEquiv.injective
  change soundFibreEquiv (soundJetResidual (W (s,x)) (fderivWithin ℝ W S (s,x))) =
    soundFibreEquiv (0:SoundState)
  rw [map_zero soundFibreEquiv]
  have hSpatial := soundSpaceOperator_eq_closedSlabPrincipal hS (U := W) hW hs
  change soundFibreEquiv (soundSpaceOperator (W (s,x)) (fderivWithin ℝ W S (s,x))) =
    -(∑ i : Fin 3, soundPrincipal (axis i) (soundFibreEquiv (W (s,x)))
      (fderivWithin ℝ (soundFibreEquiv ∘ W) S (s,x) (0,axis i))) at hSpatial
  have hDall := (soundFibreEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt
    (s,x) (hW (s,x) hs).hasFDerivWithinAt).fderivWithin (hS (s,x) hs)
  have hTime :
      soundFibreEquiv (fderivWithin ℝ W S (s,x) (1,0)) =
        fderivWithin ℝ (soundFibreEquiv ∘ W) S (s,x) (1,0) :=
    congrArg (fun A : SpaceTime →L[ℝ] AcousticFibre => A (1,0)) hDall.symm
  have hT₀ : fderivWithin ℝ U S (s,x) (1,0) = D [] t x := (hRead.2 t x).1
  have hX (i : Fin 3) : fderivWithin ℝ U S (s,x) (0,axis i) = Z [i] t x := (hRead.2 t x).2 i
  have hWread : soundFibreEquiv (W (s,x)) = soundRest+Z [] t x := hZW t x
  simp only [soundJetResidual,map_add,hTime,hSpatial,hDer,hT₀,hX,hWread,hD,
    soundPhysicalRHS_nil,add_neg_cancel]

end ChaplyginBlowup.Acoustic
