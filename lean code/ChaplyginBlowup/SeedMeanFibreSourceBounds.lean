import ChaplyginBlowup.SeedMeanFibreTimeGrades
import ChaplyginBlowup.SeedGevreySpatialShift

/-! The zeroth and first time grades in the Hilbert fibre use the same
source. The constants in the energy estimate are independent of Mach. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem meanFibre_source_and_time {T R A B μ : ℝ} (hT : 0 < T)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hμ : 0 ≤ μ) (hu : μ ≤ 1)
    (F : SpaceTime → SoundState) (t : Icc (0:ℝ) T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let e := ((1,0):SpaceTime)
    let c := ‖soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)‖+
      ‖soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)‖
    ContDiffOn ℝ ∞ F S →
    SpatialGevreyL2 (fun x => (F (t,x)).fst) (A*μ^2) R →
    SpatialGevreyL2 (fun x => (F (t,x)).snd) (A*μ^3) R →
    SpatialGevreyL2 (fun x => fderivWithin ℝ (fun z => (F z).fst) S (t,x) e) (B*μ^3) R →
    SpatialGevreyL2 (fun x => fderivWithin ℝ (fun z => (F z).snd) S (t,x) e) (B*μ^3) R →
    SpatialGevreyL2 (fun x => soundFibreEquiv (F (t,x))) ((c*A)*μ^2) R ∧
    SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) 1 (t,x)) ((c*B)*μ^3) R := by
  intro S e c sm gu gc gt ht
  have lift : A*μ^3 ≤ A*μ^2 := mul_le_mul_of_nonneg_left (by
    calc
      μ^3 = μ^2*μ := pow_succ μ 2
      _ ≤ μ^2*1 := mul_le_mul_of_nonneg_left hu (sq_nonneg μ)
      _ = μ^2 := mul_one _) hA
  have gs := spatialGevreyL2_mono (mul_nonneg hA (pow_nonneg hμ _)) hR lift le_rfl gc
  have h₀ := meanFibre_time_grade_of_components hT 0 t F sm gu gs
  have h₁ := meanFibre_time_grade_of_components hT 1 t F sm gt ht
  constructor
  · simpa only [c,add_mul,mul_assoc,soundSlabTimeJet_zero,Function.comp_apply] using h₀
  · simpa only [c,add_mul,mul_assoc] using h₁

end ChaplyginBlowup.Seed
