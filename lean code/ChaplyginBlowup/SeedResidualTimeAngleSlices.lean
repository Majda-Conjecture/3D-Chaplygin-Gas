import ChaplyginBlowup.SeedPeriodicSourceDerivativeSlices

/-! Identifications of the physical mixed slices used for the genuine
closed residual, including slices at both end times. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem profileTimeAngleSlice_congr {T : ℝ} (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ)
    {F G : SpaceTime × ℝ → E}
    (h : EqOn F G ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    profileTimeAngleSlice T F t i j θ = profileTimeAngleSlice T G t i j θ := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  have angle : EqOn (fun z => orderedDerivativeWithin Ω α F (z,θ))
      (fun z => orderedDerivativeWithin Ω α G (z,θ)) S :=
    fun z hz => orderedDerivativeWithin_congr_eqOn h α (show (z,θ) ∈ Ω from ⟨hz,mem_univ _⟩)
  funext x
  exact orderedDerivativeWithin_congr_eqOn angle (List.replicate i ((1,0):SpaceTime))
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)

theorem profileTimeAngleSlice_time {T : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T)
    (U : SpaceTime × ℝ → E) (i j : ℕ) (θ : ℝ) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let e := (((1,0):SpaceTime),(0:ℝ))
    let Dt (y : SpaceTime × ℝ) := fderivWithin ℝ U Ω y e
    ContDiffOn ℝ ∞ U Ω →
    profileTimeAngleSlice T Dt t i j θ = profileTimeAngleSlice T U t (i+1) j θ := by
  intro Ω e Dt hu
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have unique : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have smooth : ContDiffOn ℝ ∞ Dt Ω :=
    (hu.fderivWithin unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have shift (k : ℕ) : orderedDerivativeWithin Ω (List.replicate k e) Dt =
      orderedDerivativeWithin Ω (List.replicate (k+1) e) U := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun F : SpaceTime × ℝ → E => fun y => fderivWithin ℝ F Ω y e) ih
  funext x
  have hx : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
  change orderedDerivativeWithin S _ _ (t,x) = orderedDerivativeWithin S _ _ (t,x)
  rw [profile_time_angle_exchange hT i j smooth (t,x) hx θ,
    profile_time_angle_exchange hT (i+1) j hu (t,x) hx θ]
  exact congrArg (fun F => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) F
    ((t,x),θ)) (shift i)

end ChaplyginBlowup.Seed
