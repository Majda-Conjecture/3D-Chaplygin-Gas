import ChaplyginBlowup.SeedLogSoundGradientOnPreparedTrace
import ChaplyginBlowup.SeedAmplitudeCoefficientTraces

/-! On the same prepared trace, bound sound speed, its logarithmic
gradient and the velocity Jacobian with Mach powers zero, two and one. -/
noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 17000000 in
theorem exists_preparedTrace_firstAcoustic_coefficients (b : ℕ) {r M A : ℝ}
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
          ∀ v : SpaceTime → Space, (∀ (t : I) x, v (t,x) = (Z [] t x).snd) →
          ∀ t : I, SpatialGevreySup (fun x => c (t,x)) C Q ∧
            SpatialGevreySup (fun x => seedLogSoundGradient c (t,x)) (C*μ^2) Q ∧
            SpatialGevreySup (fderiv ℝ (fun x => v (t,x))) (C*μ) Q := by
  obtain ⟨Cq,Rq,hCq,hRq,hq⟩ := exists_preparedTrace_logSoundGradient b hr hM hA
  obtain ⟨L,_,_,R,hL,_,_,hR,hBase⟩ := exists_meanSoundSlab_of_preparedGevrey b hr hM hA
  let U := WithLp.sndL 2 ℝ ℝ Space
  let P := WithLp.fstL 2 ℝ ℝ Space
  let C := 1+‖P‖*L+Cq+12*R*(‖U‖*L)
  let Q := max Rq (4*R)
  have hCj : 0 ≤ 12*R*(‖U‖*L) := by positivity
  have hCp : 0 ≤ ‖P‖*L := by positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hQ : 0 < Q := hRq.trans_le (le_max_left _ _)
  have hR₄ : 4*R ≤ Q := le_max_right _ _
  have hRQ : R ≤ Q := (by linarith only [hR.le] : R ≤ 4*R).trans hR₄
  refine ⟨C,Q,hC,hQ,?_⟩
  intro T μ hT hμ hμ₁ I S Z G D hSpace hG hD hTime hSize c hc hcZ hRange v hvZ t
  obtain ⟨_,_,_,_,hJets,_,_,_⟩ := hBase hT hμ Z G D hSpace hG hD hTime hSize
  have hLog := (hq hT hμ hμ₁ Z G D hSpace hG hD hTime hSize c hc hcZ hRange t).1
  let z := (Z [] t : Space → AcousticFibre)
  have hz : ContDiff ℝ ∞ z := soundSpatialJets_contDiff _ (fun l x => hSpace l t x) []
  have hzG : SpatialGevreySup z (L*μ) R := (hJets t).1
  have hCbase := (hzG.postcomp hz P).add_const (P.contDiff.comp hz) hR.le (1:ℝ)
  have hcEq : (fun x => c (t,x)) = (fun x => 1+(P ∘ z) x) := funext (hcZ t)
  have hvEq : (fun x => v (t,x)) = U ∘ z := funext (hvZ t)
  have hJac := (hzG.postcomp hz U).of_fderiv (U.contDiff.comp hz) (by positivity) hR.le
  refine ⟨?_,spatialGevreySup_mono (by positivity) hRq.le
    (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hCp,hCj]) (sq_nonneg μ))
    (le_max_left _ _) hLog,?_⟩
  · rw [hcEq]
    apply spatialGevreySup_mono (by positivity) hR.le _ hRQ hCbase
    rw [norm_one]
    have hp₀ : ‖P‖*(L*μ) ≤ ‖P‖*L := by
      rw [← mul_assoc]; exact mul_le_of_le_one_right hCp hμ₁
    dsimp only [C]
    linarith only [hp₀,hCq.le,hCj]
  · rw [hvEq]
    apply spatialGevreySup_mono (by positivity) (by positivity) _ hR₄ hJac
    have h : 12*R*(‖U‖*L) ≤ C := by dsimp only [C]; linarith only [hCp,hCq.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h hμ.le

end ChaplyginBlowup.Seed
