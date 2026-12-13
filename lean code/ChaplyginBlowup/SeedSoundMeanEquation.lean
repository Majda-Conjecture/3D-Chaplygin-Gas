import ChaplyginBlowup.SeedMeanSmoothOnPreparedBase
import ChaplyginBlowup.SoundSlabCorrectionReflection
import ChaplyginBlowup.SoundWeightedQuadratic

/-! The actual zero-data mean, read in the velocity/sound variables of
the profile hierarchy. Its equation holds on the entire closed slab. -/

noncomputable section

open Set ContinuousLinearMap MeasureTheory
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 18500000 in
theorem exists_seedSoundMean_of_smoothSource (b : ℕ) {r M A : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A)
    {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∀ (w : SpaceTime → SoundState), ContDiffOn ℝ ∞ w S →
    ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
      (∀ (t : I) x, soundFibreEquiv (w (t,x)) = soundRest+Z [] t x) →
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
      (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
      (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPhysicalRHS l (fun j => Z j t x)) →
      (∀ l, ∃ F : I → Cᵇ,
        (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
      (∀ (t : I) N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
        gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
      ∀ {K : Set Space}, IsCompact K → ∀ (F : SpaceTime → SoundState),
        ContDiffOn ℝ ∞ F S → (∀ t ∈ I, ∀ x ∉ K, F (t,x) = 0) →
        ∃ L : SpaceTime → SoundState, ContDiffOn ℝ ∞ L S ∧
          (∀ x, L (0,x) = 0) ∧ EqOn (soundJetLinearizationWithin S w L) F S ∧
          ∃ B : ℝ, 0 < B ∧ ∀ t ∈ I, tsupport (fun x => L (t,x)) ⊆ Metric.closedBall 0 B := by
  intro I S w hw Z V D hwZ hSpace hV hD hTime hGev K hK F hF hFK
  let E := soundFibreEquiv
  obtain ⟨U,Ud,h₀,hUx,hUdx,hUt,hEq,hSmooth,B,hB,hSupp⟩ :=
    exists_seedMean_smoothOnPreparedBase b hr hM hA hT hμ Z V D hSpace hV hD hTime hGev
      hK (E ∘ F) (E.contDiff.comp_contDiffOn hF)
      (fun t ht x h => (congrArg E (hFK t ht x h)).trans (map_zero E))
  let P (z : SpaceTime) : AcousticFibre := traceExtension hT.le (U []) z.1 z.2
  let L := E.symm ∘ P
  have hLP : E ∘ L = P := by
    funext z
    exact E.apply_symm_apply _
  have hLs : ContDiffOn ℝ ∞ L S := E.symm.contDiff.comp_contDiffOn (hSmooth [])
  have hLeft : ∀ x, L (0,x) = 0 := by
    intro x
    have ht : projIcc 0 T hT.le 0 = leftEndpoint hT.le :=
      projIcc_of_mem hT.le (leftEndpoint hT.le).property
    simp only [L,P,Function.comp_apply,traceExtension,ht,h₀]
    exact map_zero E.symm
  have hKOut (t : ℝ) (ht : t ∈ I) : tsupport (fun x => L (t,x)) ⊆ Metric.closedBall 0 B := by
    let s : I := ⟨t,ht⟩
    have hP (x : Space) : P (t,x) = U [] s x := by
      simp only [P,traceExtension,show projIcc 0 T hT.le t = s from projIcc_of_mem hT.le ht]
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply hSupp s
    apply subset_tsupport _
    intro hz
    apply hx
    change E.symm (P (t,x)) = 0
    rw [hP x,hz,map_zero]
  have hRead := (soundMean_trace_contDiffOn_one hT U Ud hUx hUt []).2
  choose Zt hZt using fun l => exists_soundPhysicalRHS_uniformTrace Z l
  have hZdt (l : Word) (t : I) :
      HasDerivWithinAt (traceExtension hT.le (Z l)) (Zt l t) I t := by
    obtain ⟨Q,hQ,hQt⟩ := hTime l
    have he : Q t = Zt l t := BoundedContinuousFunction.ext fun x =>
      (hQ t x).trans (hZt l t x).symm
    exact he ▸ hQt t
  let C (z : SpaceTime) := soundRest+traceExtension hT.le (Z []) z.1 z.2
  have hC : EqOn (E ∘ w) C S := by
    rintro ⟨t,x⟩ ht
    let s : I := ⟨t,ht.1⟩
    change E (w (t,x)) = soundRest+traceExtension hT.le (Z []) t x
    rw [show traceExtension hT.le (Z []) t x = Z [] s x by
      simp only [traceExtension,show projIcc 0 T hT.le t = s from projIcc_of_mem hT.le ht.1]]
    exact hwZ s x
  have hZRead (t : I) (x : Space) (i : Fin 3) :
      fderivWithin ℝ (E ∘ w) S (t,x) (0,axis i) = Z [i] t x := by
    have ht : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    rw [← fderivWithin_congr hC.symm ((hC ht).symm)]
    have hc := (soundMean_trace_contDiffOn_one hT Z Zt hSpace hZdt []).1
    have hj := (soundMean_trace_contDiffOn_one hT Z Zt hSpace hZdt []).2 t x
    have hdc := (((hc.differentiableOn one_ne_zero) (t,x) ht).hasFDerivWithinAt.const_add soundRest)
    rw [hdc.fderivWithin (((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) (t,x) ht)]
    exact hj.2 i
  refine ⟨L,hLs,hLeft,?_,B,hB,hKOut⟩
  rintro ⟨t,x⟩ hz
  let s : I := ⟨t,hz.1⟩
  apply E.injective
  have he := soundLinearizationWithin_eq_fibre_coordinates
    ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) (hw.differentiableOn (by simp))
    (hLs.differentiableOn (by simp)) hz
  change E (soundJetLinearizationWithin S w L (t,x)) = _
  change E (soundJetLinearizationWithin S w L (t,x)) = _ at he
  rw [hLP] at he
  have hP (y : Space) : P (t,y) = U [] s y := by
    simp only [P,traceExtension,show projIcc 0 T hT.le t = s from projIcc_of_mem hT.le hz.1]
  have hZCoeff :
      linearSoundLowerFromSpatialDerivative (fderiv ℝ (fun y => soundRest+Z [] s y) x)
        (U [] s x) = ∑ i : Fin 3, soundPrincipal (axis i) (U [] s x) (Z [i] s x) := by
    rw [((hSpace [] s x).const_add soundRest).fderiv]
    simp only [linearSoundLowerFromSpatialDerivative,sum_apply,comp_apply,apply_apply,flip_apply,
      soundSpatialDifferential_axis]
  rw [he]
  change fderivWithin ℝ P S (t,x) (1,0) -
    ((∑ i : Fin 3, soundPrincipal (axis i) (E (w (t,x)))
        (fderivWithin ℝ P S (t,x) (0,axis i)))+
      ∑ i : Fin 3, soundPrincipal (axis i) (P (t,x))
        (fderivWithin ℝ (E ∘ w) S (t,x) (0,axis i))) = E (F (t,x))
  rw [(hRead s x).1,hP x,hwZ s x]
  have hUi (i : Fin 3) : fderivWithin ℝ P S (t,x) (0,axis i) = U [i] s x := (hRead s x).2 i
  have hSum₁ :
      (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+Z [] s x)
        (fderivWithin ℝ P S (t,x) (0,axis i))) =
        ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+Z [] s x) (U [i] s x) := by
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (soundPrincipal (axis i) (soundRest+Z [] s x)) (hUi i)
  have hSum₂ :
      (∑ i : Fin 3, soundPrincipal (axis i) (U [] s x)
        (fderivWithin ℝ (E ∘ w) S (t,x) (0,axis i))) =
        ∑ i : Fin 3, soundPrincipal (axis i) (U [] s x) (Z [i] s x) := by
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (soundPrincipal (axis i) (U [] s x)) (hZRead s x i)
  rw [hSum₁,hSum₂,hEq s x,hZCoeff]
  exact add_sub_cancel_left _ _

end ChaplyginBlowup.Seed
