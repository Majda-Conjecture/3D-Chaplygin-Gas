import ChaplyginBlowup.SpatialMollifierRepresentative
import ChaplyginBlowup.SpatialCoefficientTimeContinuity
import ChaplyginBlowup.ExteriorCutoff

/-! The original spatial coefficient can be localized on a fixed
neighborhood of the compact input and its regularly smoothed supports. -/

noncomputable section

open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Pointwise Convolution ENNReal ContDiff

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

theorem spatialMollifier_ae_zero_off_support_add (n : ℕ) {S : Set Space}
    (u : L²) (hU : ∀ᵐ x ∂volume, x ∉ S → u x = 0) :
    ∀ᵐ x ∂volume, x ∉ closedBall (0 : Space) 1 + S → spatialMollifier n u x = 0 := by
  let κ := spatialSmoothingKernel n
  let w := S.indicator (u : Space → K)
  have hEq : (u : Space → K) =ᵐ[volume] w := by
    filter_upwards [hU] with x hx
    by_cases hm : x ∈ S
    · exact (indicator_of_mem hm _).symm
    · rw [hx hm,show w x = 0 from indicator_of_notMem hm _]
  have hW : Function.support w ⊆ S := by
    intro x h
    by_contra hn
    exact h (indicator_of_notMem hn _)
  have hε : smoothingRadius n ≤ 1 := by
    unfold smoothingRadius
    rw [div_le_iff₀ (show 0 < ((n:ℝ)+1) by positivity),one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hκ : Function.support κ ⊆ closedBall (0 : Space) 1 :=
    (spatialSmoothingKernel_support n).trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hε))
  have hC : Function.support (spatialConvolution κ w) ⊆ closedBall (0 : Space) 1 + S := by
    change Function.support ((w ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] K →L[ℝ] K).flip,volume] κ)) ⊆ _
    exact (support_convolution_subset_swap (lsmul ℝ ℝ : ℝ →L[ℝ] K →L[ℝ] K).flip).trans (add_subset_add hκ hW)
  filter_upwards [spatialMollifier_ae_spatialConvolution n u] with x hx
  intro hxS
  have hconv : spatialConvolution κ (u : Space → K) x = spatialConvolution κ w x :=
    integral_congr_ae (hEq.mono fun y hy => congrArg (fun v : K => κ (x-y) • v) hy)
  rw [hx,hconv]
  exact Function.notMem_support.mp (fun h => hxS (hC h))

/-- A coefficient agreeing on a fixed neighborhood of the original support
gives exactly the same convolution commutator. -/
theorem spatialMollifier_coefficientError_eq_of_support (n : ℕ) {S : Set Space}
    {A B : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (hB : MemLp B ∞ (volume : Measure Space))
    (hAB : EqOn A B (closedBall (0 : Space) 1 + S))
    (u : L²) (hU : ∀ᵐ x ∂volume, x ∉ S → u x = 0) :
    spatialMollifier n (spatialCoefficientL2 hA u) - spatialCoefficientL2 hA (spatialMollifier n u) =
    spatialMollifier n (spatialCoefficientL2 hB u) - spatialCoefficientL2 hB (spatialMollifier n u) := by
  have hEq (z : L²) (hz : ∀ᵐ x ∂volume, x ∉ closedBall (0 : Space) 1 + S → z x = 0) :
      spatialCoefficientL2 hA z = spatialCoefficientL2 hB z := by
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae hA z,spatialCoefficientL2_ae hB z,hz] with x ha hb hz
    rw [ha,hb]
    by_cases hx : x ∈ closedBall (0 : Space) 1 + S
    · rw [hAB hx]
    · rw [hz hx,map_zero,map_zero]
  have hs : S ⊆ closedBall (0 : Space) 1 + S := by
    intro x hx
    exact ⟨0,mem_closedBall_self zero_le_one,x,hx,zero_add x⟩
  rw [hEq u (hU.mono fun _ hx hn => hx (fun h => hn (hs h))),
    hEq (spatialMollifier n u) (spatialMollifier_ae_zero_off_support_add n u hU)]

/-- One compact cutoff accommodates the support growth of every spatial
mollifier in the chosen approximation. -/
theorem exists_spatialMollifierCoefficientCutoff {S : Set Space} (hS : IsCompact S) :
    ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ closedBall (0 : Space) 1 + S, χ x = 1 := by
  obtain ⟨R,hR⟩ := hS.isBounded.exists_norm_le
  let d := max 1 (1+R)
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨outerCutoff d,outerCutoff_smooth d,outerCutoff_compact hd,?_⟩
  rintro x ⟨y,hy,z,hz,rfl⟩
  apply outerCutoff_inner hd
  have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hy
  exact (norm_add_le y z).trans ((add_le_add hy' (hR z hz)).trans (le_max_right _ _))

end ChaplyginBlowup
