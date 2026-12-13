import ChaplyginBlowup.SoundMeanTraceSupport
import ChaplyginBlowup.SoundMeanHigherRegularity
import ChaplyginBlowup.SoundPhysicalSmooth
import ChaplyginBlowup.SoundPhysicalRHSUniformTrace

/-! Joint smoothness and finite propagation hold for the same physical
mean solve on the prepared base with its original compact forcing. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)
local notation "Op" => (AcousticFibre →L[ℝ] AcousticFibre)

set_option maxHeartbeats 17000000 in
theorem soundMean_preparedTrace_smooth_and_supported {T : ℝ} (hT : 0 < T)
    {K : Set Space} (hK : IsCompact K) {F : SpaceTime → AcousticFibre} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ F S → (∀ t ∈ I, ∀ x ∉ K, F (t,x) = 0) →
    ∀ (Z U D : Word → Trace T Cᵇ),
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
      (∀ l, ∃ G : I → Cᵇ,
        (∀ t x, G t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (G t) I t) →
      (∀ l t x, HasFDerivAt (U l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => U (i::l) t x)) x) →
      (∀ l t x, HasFDerivAt (D l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => D (i::l) t x)) x) →
      (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (U l)) (D l t) I t) →
      U [] (leftEndpoint hT.le) = 0 →
      (∀ (t : I) x, D [] t x =
        (∑ i, soundPrincipal (axis i) (soundRest+Z [] t x) (U [i] t x))+
        linearSoundLowerFromSpatialDerivative (soundSpatialDifferential (fun i => Z [i] t x))
          (U [] t x)+F (t,x)) →
      (∀ l, ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (U l) z.1 z.2) S) ∧
      ∃ R speed : ℝ, 0 < R ∧ 0 ≤ speed ∧
        ∀ t : I, tsupport (U [] t : Space → AcousticFibre) ⊆
          Metric.closedBall 0 (R+speed*t) := by
  intro I S hF hF₀ Z U D hZ hTime hU hD hUt hU₀ hEq
  have hTimeData := hTime
  choose G hG hGt using hTimeData
  choose Zd hZd using fun l => exists_soundPhysicalRHS_uniformTrace Z l
  have hZdt (l : Word) (t : I) :
      HasDerivWithinAt (traceExtension hT.le (Z l)) (Zd l t) I t := by
    have he : G l t = Zd l t := BoundedContinuousFunction.ext fun x =>
      (hG l t x).trans (hZd l t x).symm
    rw [← he]
    exact hGt l t
  refine ⟨?_,exists_compactSupport_soundMean_traceEquation hT hK hF₀
    Z Zd U D hZ hU hZdt hUt hU₀ hEq⟩
  let W (z : SpaceTime) := soundRest+traceExtension hT.le (Z []) z.1 z.2
  have hW : ContDiffOn ℝ ∞ W S :=
    contDiffOn_const.add (soundPhysical_jet_smoothOn hT.le Z hZ hTime [])
  let A (i : Fin 3) := soundPrincipal (axis i) ∘ W
  let B (z : SpaceTime) := linearSoundLowerFromSpatialDerivative
    ((fderivWithin ℝ W S z).comp (inr ℝ ℝ Space))
  have hA (i : Fin 3) : ContDiffOn ℝ ∞ (A i) S :=
    (soundPrincipal (axis i)).contDiff.comp_contDiffOn hW
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hB : ContDiffOn ℝ ∞ B S :=
    linearSoundLowerFromSpatialDerivative.contDiff.comp_contDiffOn
      ((hW.fderivWithin hS (m := ∞) (by simp)).clm_comp contDiffOn_const)
  refine soundMean_trace_smoothOn_of_equation hT U D A B F hA hB hF hU hD hUt ?_
  intro t x
  have hRep : (fun y => W (t,y)) = fun y => soundRest+Z [] t y := by
    funext y
    simp only [W,traceExtension,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
  have hA₀ (i : Fin 3) : A i (t,x) = soundPrincipal (axis i) (soundRest+Z [] t x) :=
    congrArg (soundPrincipal (axis i)) (congrFun hRep x)
  have hB₀ : B (t,x) = linearSoundLowerFromSpatialDerivative
      (soundSpatialDifferential (fun i => Z [i] t x)) := by
    change linearSoundLowerFromSpatialDerivative
      ((fderivWithin ℝ W S (t,x)).comp (inr ℝ ℝ Space)) = _
    rw [← fderiv_spaceSlice (hW.differentiableOn (by simp)) t.property,hRep,
      ((hZ [] t x).const_add soundRest).fderiv]
  simp only [hA₀,hB₀]
  exact hEq t x

end ChaplyginBlowup.Acoustic
