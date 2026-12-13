import ChaplyginBlowup.SeedTransverseMeanFieldsFromProfiles

/-! The time jets of the physical mean force and mean velocity used by
the transverse equation, from the graded mean energy estimates. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem mean_transport_time_inputs {T μ H : ℝ} (hT : 0 < T) (hμ : 0 ≤ μ) (hu : μ ≤ 1) (hH : 0 ≤ H)
    (b : ℕ) (t : Icc (0:ℝ) T) (F L : SpaceTime → SoundState) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let π := WithLp.sndL 2 ℝ ℝ Space
    ContDiffOn ℝ ∞ F S →
    SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (H*μ) H →
    SpatialGevreyL2 (fun x => (F (t,x)).fst) (H*μ^2) H →
    (∀ i, 0 < i → i ≤ b → SpatialGevreyL2
      (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) i (t,x)) (H*μ^3) H) →
    (∀ i, 0 < i → i ≤ b → SpatialGevreyL2
      (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (H*μ^2) H) →
    ∀ i, i ≤ b →
      SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (H*μ) H ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime))
        (fun z => (F z).fst) (t,x)) (((1+‖π‖)*H)*μ^2) H := by
  intro S π sf low force ftime ltime i hi
  have wc : H ≤ (1+‖π‖)*H := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_add_of_nonneg_right π.opNorm_nonneg : 1 ≤ 1+‖π‖) hH
  cases i with
  | zero =>
    exact ⟨low,spatialGevreyL2_mono (by positivity) hH (mul_le_mul_of_nonneg_right wc (sq_nonneg μ)) le_rfl force⟩
  | succ k =>
    have small : μ^2 ≤ μ := by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ
    have small₃ : μ^3 ≤ μ^2 := by simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left hu (sq_nonneg μ)
    have j := mean_velocity_physical_time_grade hT t (k+1) F sf (ftime (k+1) (Nat.succ_pos k) hi)
    have pay : ‖π‖*(H*μ^3) ≤ ((1+‖π‖)*H)*μ^2 := calc
      _ = (‖π‖*H)*μ^3 := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hH) small₃
        (pow_nonneg hμ _) (mul_nonneg (by positivity) hH)
    exact ⟨spatialGevreyL2_mono (by positivity) hH (mul_le_mul_of_nonneg_left small hH) le_rfl
      (ltime (k+1) (Nat.succ_pos k) hi),spatialGevreyL2_mono (by positivity) hH pay le_rfl j⟩

end ChaplyginBlowup.Seed
