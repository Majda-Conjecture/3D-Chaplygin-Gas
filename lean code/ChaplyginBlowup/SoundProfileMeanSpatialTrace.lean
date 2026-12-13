import ChaplyginBlowup.SoundProfileMeanFromPhysicalInverse
import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity

/-! The actual mean returned by the physical inverse has all its
weighted spatial words on the same continuous time trace. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5800000 in
theorem profileMean_weighted_spatialWords_of_physicalTrace {T a R : ℝ} (hT : 0 < T)
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) (M : SpaceTime → SoundState)
    (hM : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => M (t,x))) :
    let I := Icc (0:ℝ) T
    let Z (t : I) (x : Space) := conjugatingWeight a R x • energyPairMap ((M (t,x)).snd,(M (t,x)).fst)
    (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume] Z t) →
    ∃ B : List Space → Trace T (Space →ᵇ AcousticFibre),
      (∀ l t, (U l t : Space → AcousticFibre) =ᵐ[volume] (B l t : Space → AcousticFibre)) ∧
      (∀ l t x, B l t x = orderedDerivative l (Z t) x) ∧
      ∀ l, ContinuousOn (fun z : SpaceTime => orderedDerivative l (Z (projIcc 0 T hT.le z.1)) z.2)
        (I ×ˢ (univ : Set Space)) := by
  intro I Z hRead
  obtain ⟨B,hB,_⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives U hU
  have hZ (t : I) : ContDiff ℝ ∞ (Z t) :=
    (conjugatingWeight_contDiff a R).smul (energyPairMap.contDiff.comp ((hM t).snd.prodMk (hM t).fst))
  have hWord (l : List Space) (t : I) : (B l t : Space → AcousticFibre) = orderedDerivative l (Z t) := by
    have he := (hU l.length t).ae_eq_orderedDerivative_of_smoothBase (hZ t) (hRead t) l le_rfl
    exact Measure.eq_of_ae_eq ((hB l t).symm.trans he) (B l t).continuous
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hZ t).contDiffOn)).continuous
  refine ⟨B,hB,fun l t x => congrFun (hWord l t) x,fun l => ?_⟩
  have hContinuous : Continuous (fun z : SpaceTime => B l (projIcc 0 T hT.le z.1) z.2) :=
    continuous_eval.comp (((B l).continuous.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  exact hContinuous.continuousOn.congr (fun z _ => (congrFun (hWord l (projIcc 0 T hT.le z.1)) z.2).symm)

end ChaplyginBlowup.Acoustic
