import ChaplyginBlowup.SoundProfileClosedResidual
import ChaplyginBlowup.SeedPeriodicSourceSliceSum
import ChaplyginBlowup.SeedCompletedStateFixedAngle

/-! On the closed slab the normalized residual is the finite sum of the
uncancelled coefficients. At frequencies at least one the rescaling of
each coefficient is a contraction, in every time and angle slice. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem normalized_closed_residual_mixed {T r R : ℝ} (ht : 0 < T) (hr : 0 ≤ r)
    (unit : r ≤ 1) (hR : 0 ≤ R) (N : ℕ) (W : SpaceTime → SoundState)
    (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) (t : Icc (0:ℝ) T)
    (i j : ℕ) (θ : ℝ) (B : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let C (k : ℕ) := soundProfileCoefficientWithin S N k W φ V
    let I := Finset.Icc N (2*N)
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ φ S →
    (∀ k ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V k) Ω) →
    (∀ k ∈ I, 0 ≤ B k ∧ SpatialGevreyL2 (profileTimeAngleSlice T (C k) t i j θ) (B k) R) →
    SpatialGevreyL2 (profileTimeAngleSlice T (normalizedProfileRemainderWithin S N r W φ V) t i j θ)
      (∑ k ∈ I, B k) R := by
  intro S Ω C I sw sφ sv bounds
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have sc (k : ℕ) : ContDiffOn ℝ ∞ (C k) Ω := soundProfileCoefficientWithin_contDiffOn unique N k sw sφ sv
  let scale (k : ℕ) : SoundState →L[ℝ] SoundState := r^(k-N) • ContinuousLinearMap.id ℝ SoundState
  apply profileTimeAngleSlice_finset_sum ht I (fun k => scale k ∘ C k) B t i j θ
  · intro k _
    exact (scale k).contDiff.comp_contDiffOn (sc k)
  · intro k hk
    obtain ⟨positive,original⟩ := bounds k hk
    obtain ⟨smooth,eq⟩ := profileTimeAngleSlice_map ht t i j θ (C k) (scale k) (sc k)
    rw [eq]
    have contraction : ‖scale k‖ ≤ 1 := by
      simpa only [scale,norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_of_nonneg (pow_nonneg hr _)]
        using (pow_le_one₀ hr unit (n := k-N))
    exact spatialGevreyL2_mono (mul_nonneg (norm_nonneg _) positive) hR
      (mul_le_of_le_one_left positive contraction) le_rfl (original.postcomp smooth (scale k))

end ChaplyginBlowup.Seed
