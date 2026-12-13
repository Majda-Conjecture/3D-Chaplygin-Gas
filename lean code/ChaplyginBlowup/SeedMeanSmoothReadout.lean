import ChaplyginBlowup.SoundMeanPreparedReadout
import ChaplyginBlowup.SoundMeanPhysicalEquation
import ChaplyginBlowup.CompactSlabBoundedTraces

/-! Read the physical smooth mean from an existing Hilbert solution.
The spatial traces and time derivative are representatives of that
same solution, so its quantitative estimates transfer to the mean. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 20500000 in
theorem exists_seedMean_smoothReadout {T : ℝ} (hT : 0 < T) {K : Set Space} (hK : IsCompact K)
    (Z : Word → Trace T Cᵇ) (S₀ : SymmetricSlabCoefficients T AcousticFibre)
    (U Ut : Word → Trace T H) (F₀ : Trace T H) (F : SpaceTime → AcousticFibre) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (t : ℝ) (x : Space) := soundRest+Z [] (projIcc 0 T hT.le t) x
    (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
    (∀ l, ∃ G : I → Cᵇ, (∀ t x, G t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
      ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (G t) I t) →
    (∀ t i x, S₀.principal t i x = soundPrincipal (axis i) (W t x)) →
    (∀ t (u : H), (S₀.lower t u : Space → AcousticFibre) =ᵐ[volume]
      fun x => linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (u x)) →
    (∀ (t : I), (F₀ t : Space → AcousticFibre) =ᵐ[volume] fun x => F (t,x)) →
    ContDiffOn ℝ ∞ F S → (∀ t ∈ I, ∀ x ∉ K, F (t,x) = 0) →
    U [] (leftEndpoint hT.le) = 0 →
    (∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t)) →
    (∀ t l i, IsSpatialWeakDerivative (axis i) (Ut l t) (Ut (i::l) t)) →
    (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (U l)) (Ut l t) I t) →
    (∀ t : I, Ut [] t = (∑ i, S₀.principalOperator t i (U [i] t))+S₀.lower t (U [] t)+F₀ t) →
    ∃ P Pt : Word → Trace T Cᵇ,
      (∀ l t, (U l t : Space → AcousticFibre) =ᵐ[volume] P l t) ∧
      (∀ l t, (Ut l t : Space → AcousticFibre) =ᵐ[volume] Pt l t) ∧
      P [] (leftEndpoint hT.le) = 0 ∧
      (∀ l t x, HasFDerivAt (P l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => P (i::l) t x)) x) ∧
      (∀ l t x, HasFDerivAt (Pt l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Pt (i::l) t x)) x) ∧
      (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (P l)) (Pt l t) I t) ∧
      (∀ (t : I) x, Pt [] t x = (∑ i, soundPrincipal (axis i) (W t x) (P [i] t x))+
        linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (P [] t x)+F (t,x)) ∧
      (∀ l, ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (P l) z.1 z.2) S) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ t : I, tsupport (P [] t : Space → AcousticFibre) ⊆ Metric.closedBall 0 B := by
  intro I S W hSpace hTime hPrincipal hLower hF₀ hF hSupport hStart hU hUt hTimeU hEq
  have hW (t : ℝ) : ContDiff ℝ 1 (W t) := (contDiff_const.add
    (soundSpatialJets_contDiff _ (fun l x => hSpace l (projIcc 0 T hT.le t) x) [])).of_le (by simp)
  obtain ⟨Fphys,hFr⟩ := exists_compactSlab_boundedTrace hK hF.continuousOn hSupport
  have hFsame (t : I) : (F₀ t : Space → AcousticFibre) =ᵐ[volume] Fphys t :=
    (hF₀ t).trans (Eventually.of_forall (fun x => (hFr t x).symm))
  obtain ⟨P,Pt,hP,hPt,hPx,hPtx,hPTime,hLeft,hPE⟩ := exists_soundMean_physicalEquation hT.le
    S₀ W hW hPrincipal hLower U Ut F₀ Fphys hFsame hStart hU hUt hTimeU hEq
  have hP₀ : P [] (leftEndpoint hT.le) = 0 := BoundedContinuousFunction.ext hLeft
  have hPr (t : I) (x : Space) : Pt [] t x =
      (∑ i, soundPrincipal (axis i) (W t x) (P [i] t x))+
      linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (P [] t x)+F (t,x) := by
    rw [hPE,hFr]
  obtain ⟨hSmooth,B₀,s,hB,hs,hSupp⟩ := soundMean_preparedTrace_smooth_and_supported hT hK hF hSupport
    Z P Pt hSpace hTime hPx hPtx hPTime hP₀ (fun t x => by
      have he : fderiv ℝ (W t) x = soundSpatialDifferential (fun i => Z [i] t x) := by
        have hw : W t = fun x => soundRest+Z [] t x := by
          simp only [W,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
        rw [hw]
        exact ((hSpace [] t x).const_add soundRest).fderiv
      have hValue (y : Space) : W t y = soundRest+Z [] t y := by
        simp only [W,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
      simpa only [hValue,he] using hPr t x)
  refine ⟨P,Pt,hP,hPt,hP₀,hPx,hPtx,hPTime,hPr,hSmooth,⟨B₀+s*T,by positivity,?_⟩⟩
  intro t
  exact (hSupp t).trans (Metric.closedBall_subset_closedBall
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left t.property.2 hs)))

end ChaplyginBlowup.Seed
