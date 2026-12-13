import ChaplyginBlowup.SoundMeanPreparedGevreySlab
import ChaplyginBlowup.SoundMeanOperatorPaths
import ChaplyginBlowup.SlabLinearSmoothSourceTraces
import ChaplyginBlowup.SeedMeanPhysicalSource
import ChaplyginBlowup.SoundMeanPhysicalEquation
import ChaplyginBlowup.SoundMeanPreparedReadout

/-! The closed-slab linear mean equation with zero initial data on a
fixed prepared base, constructed for smooth compactly supported sources. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 22000000 in
theorem exists_seedMean_smoothOnPreparedBase (b : ℕ) {r M A : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A)
    {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∀ (Z : Word → Trace T Cᵇ) (V D : Word → Trace T H),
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
      ∀ {K : Set Space}, IsCompact K → ∀ (F : SpaceTime → AcousticFibre),
        ContDiffOn ℝ ∞ F S → (∀ t ∈ I, ∀ x ∉ K, F (t,x) = 0) →
        let W (t : I) (x : Space) := soundRest+Z [] t x
        ∃ U Ud : Word → Trace T Cᵇ,
          U [] (leftEndpoint hT.le) = 0 ∧
          (∀ l t x, HasFDerivAt (U l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => U (i::l) t x)) x) ∧
          (∀ l t x, HasFDerivAt (Ud l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Ud (i::l) t x)) x) ∧
          (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (U l)) (Ud l t) I t) ∧
          (∀ (t : I) x, Ud [] t x = (∑ i, soundPrincipal (axis i) (W t x) (U [i] t x))+
            linearSoundLowerFromSpatialDerivative (fderiv ℝ (W t) x) (U [] t x)+F (t,x)) ∧
          (∀ l, ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (U l) z.1 z.2) S) ∧
          (∃ B, 0 < B ∧ ∀ t : I, tsupport (U [] t : Space → AcousticFibre) ⊆
            Metric.closedBall 0 B) := by
  intro I S Z V D hSpace hV hD hTime hGevrey K hK F hF hF₀ Wphys
  obtain ⟨L,E,C,R,hL,hE,hC,hR,hCoeff⟩ := exists_meanSoundSlab_of_preparedGevrey b hr hM hA
  obtain ⟨Q,SL,hQ,hQt,hQGe,hAs,hBs,hGrowth⟩ := hCoeff hT hμ Z V D hSpace hV hD hTime hGevrey
  obtain ⟨P,B,_,_,hP₀,hB₁,hPc,hBc,hPw,hBw,_,_,_,_,_,_,_,_⟩ :=
    exists_meanSoundOperatorPaths hT SL Z Q hSpace hQt hAs hBs
  obtain ⟨G,Gd,hG,hGd,hGw,hGdw,hGt⟩ := exists_slabSource_coordinateTraces hT hK hF hF₀
  obtain ⟨U,Ud,hU₀,hUw,hUdw,hUt,hUEq⟩ :=
    SL.exists_smoothZeroData_with_actual_timeTraces hT.le P B hP₀ hB₁ hPc hBc hPw hBw G hGw
  let W (t : ℝ) (x : Space) := soundRest+Z [] (projIcc 0 T hT.le t) x
  have hW (t : ℝ) : ContDiff ℝ 1 (W t) :=
    (contDiff_const.add (soundSpatialJets_contDiff _ (fun l x => hSpace l (projIcc 0 T hT.le t) x) [])).of_le (by simp)
  obtain ⟨Gphys,hGP,hGPx,_⟩ := exists_soundSlab_physicalJets G hGw
  have hFsame (t : I) : (Gphys [] t : Space → AcousticFibre) = fun x => F (t,x) := by
    have hG0 := hG [] t
    change (G [] t : Space → AcousticFibre) =ᵐ[volume] (fun x => F (t,x)) at hG0
    exact Measure.eq_of_ae_eq ((hGP [] t).symm.trans hG0) (Gphys [] t).continuous
      (continuousOn_univ.mp (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨t.property,mem_univ x⟩)))
  obtain ⟨Uphys,Dphys,hPR,hPdR,hPx,hPdx,hPt,hUphys₀,hPE⟩ := exists_soundMean_physicalEquation hT.le
    SL W hW hAs hBs U Ud (G []) (Gphys []) (hGP []) (hU₀ []) hUw hUdw hUt hUEq
  have h0 : Uphys [] (leftEndpoint hT.le) = 0 :=
    BoundedContinuousFunction.ext (fun x => hUphys₀ x)
  have hEq (t : I) (x : Space) :
      Dphys [] t x = (∑ i, soundPrincipal (axis i) (Wphys t x) (Uphys [i] t x))+
        linearSoundLowerFromSpatialDerivative (fderiv ℝ (Wphys t) x) (Uphys [] t x)+F (t,x) := by
    have hWiso : W t = Wphys t := by
      funext y
      simp only [W,Wphys,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
    simpa only [hWiso,congrFun (hFsame t) x] using hPE t x
  obtain ⟨hSmooth,B₀,s,hB,hs,hSupp⟩ := soundMean_preparedTrace_smooth_and_supported
    hT hK hF hF₀ Z Uphys Dphys hSpace hTime hPx hPdx hPt h0 (fun t x => by
      have he : fderiv ℝ (Wphys t) x = soundSpatialDifferential (fun i => Z [i] t x) :=
        ((hSpace [] t x).const_add soundRest).fderiv
      simpa only [he,Wphys] using hEq t x)
  refine ⟨Uphys,Dphys,h0,hPx,hPdx,hPt,hEq,hSmooth,⟨B₀+s*T,by positivity,?_⟩⟩
  intro t
  exact (hSupp t).trans (Metric.closedBall_subset_closedBall
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left t.property.2 hs)))

end ChaplyginBlowup.Seed
