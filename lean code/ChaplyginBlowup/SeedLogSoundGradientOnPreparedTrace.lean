import ChaplyginBlowup.SeedPreparedLogSoundGradient
import ChaplyginBlowup.SoundMeanPreparedGevreySlab
import ChaplyginBlowup.SoundMeanJointRegularity

/-! The logarithmic sound gradient bounds read the same Cauchy
solution and its actual prepared time jet up to both time faces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 17000000 in
theorem exists_preparedTrace_logSoundGradient (b : ℕ) {r M A : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧
      ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ ≤ 1 →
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
          ∀ (c : SpaceTime → ℝ), ContDiffOn ℝ ∞ c S →
          (∀ (t : I) x, c (t,x) = 1+(Z [] t x).fst) →
          (∀ z ∈ S, c z ∈ Icc ((2:ℝ)⁻¹) 2) →
          let q := seedLogSoundGradient c
          ∀ t : I, SpatialGevreySup (fun x => q (t,x)) (C*μ^2) Q ∧
            SpatialGevreySup (fun x => fderivWithin ℝ q S (t,x) (1,0)) (C*μ^2) Q := by
  obtain ⟨C,Q,hC,hQ,hBound⟩ := exists_preparedLogSoundGradient_machGevrey hM.le hA.le (inv_pos.mpr hr)
  obtain ⟨_,_,_,_,_,_,_,_,hTrace⟩ := exists_meanSoundSlab_of_preparedGevrey b hr hM hA
  refine ⟨C,Q,hC,hQ,?_⟩
  intro T μ hT hμ hμ₁ I S Z V D hSpace hV hD hTime hGe c hc hcZ hcRange q
  obtain ⟨U,_,hU,hUt,_,_,_,_⟩ := hTrace hT hμ Z V D hSpace hV hD hTime hGe
  let P := WithLp.fstL 2 ℝ ℝ Space
  let A₀ (z : SpaceTime) := traceExtension hT.le (Z []) z.1 z.2
  let B₀ (z : SpaceTime) := 1+P (A₀ z)
  have hEq : EqOn c B₀ S := by
    rintro ⟨s,x⟩ hs
    let t : I := ⟨s,hs.1⟩
    have ht : projIcc 0 T hT.le s = t := projIcc_of_mem hT.le hs.1
    change c (s,x) = 1+P (Z [] (projIcc 0 T hT.le s) x)
    rw [ht]
    exact hcZ t x
  have hRead := soundMean_trace_contDiffOn_one hT Z U hSpace hUt []
  intro t
  let f (x : Space) := Z [] t x
  let d (x : Space) := U [] t x
  have hUs (l : Word) (x : Space) :=
    hasFDerivAt_soundTimeJet_spatial hT Z (fun j s => U j s) hSpace hUt l t x
  have hf : ContDiff ℝ ∞ f := soundSpatialJets_contDiff _ (fun l x => hSpace l t x) []
  have hd : ContDiff ℝ ∞ d := soundSpatialJets_contDiff _ hUs []
  have hZGe : SpatialGevreyL2 f (M*μ) r⁻¹ := by
    apply spatialGevreyL2_of_physicalWords b hr f (fun l => V l t) _ (fun N => (hGe t N).1)
    intro l
    exact (hV l t).trans (Eventually.of_forall fun x =>
      congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j y => hSpace j t y) l) x)
  have hDGe : SpatialGevreyL2 d (A*μ^2) r⁻¹ := by
    apply spatialGevreyL2_of_physicalWords b hr d (fun l => D l t) _ (fun N => (hGe t N).2)
    intro l
    exact (hD l t).trans (Eventually.of_forall fun x => (hU l t x).symm.trans
      (congrFun (soundSpatialJets_eq_orderedDerivative _ hUs l) x))
  have hPDE (x : Space) : d x = ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+f x)
      (fderiv ℝ f x (axis i)) := by
    change U [] t x = _
    rw [hU,soundPhysicalRHS_nil]
    exact Finset.sum_congr rfl fun i _ => by
      have he : fderiv ℝ f x (axis i) = Z [i] t x := by
        change fderiv ℝ (Z [] t : Space → AcousticFibre) x (axis i) = _
        rw [(hSpace [] t x).fderiv,soundSpatialDifferential_axis]
      rw [he]
  have hcDt (x : Space) : fderivWithin ℝ c S (t,x) (1,0) = (d x).fst := by
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have hu := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) _ hz
    have hA : HasFDerivWithinAt A₀ (fderivWithin ℝ A₀ S (t,x)) S (t,x) :=
      (hRead.1.differentiableOn one_ne_zero _ hz).hasFDerivWithinAt
    have hB : HasFDerivWithinAt B₀ (P.comp (fderivWithin ℝ A₀ S (t,x))) S (t,x) :=
      (P.hasFDerivAt.comp_hasFDerivWithinAt ((t:ℝ),x) hA).const_add 1
    rw [← fderivWithin_congr hEq.symm ((hEq hz).symm),hB.fderivWithin hu]
    change P (fderivWithin ℝ A₀ S (t,x) (1,0)) = _
    exact congrArg P (hRead.2 t x).1
  exact (hBound hT t.property hμ.le hμ₁ c f d hc hcRange hf hd (hcZ t) hcDt hPDE hZGe hDGe).2

end ChaplyginBlowup.Seed
