import ChaplyginBlowup.SeedCompletedStateFixedAngle
import ChaplyginBlowup.SeedTransverseMixedSoundGradient

/-! Read the spatial and angular derivatives in the original periodic
source using mixed slices of the same profile on the closed time slab. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem profileTimeAngleSlice_angle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T t : ℝ) (U : SpaceTime × ℝ → E) (i j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    profileTimeAngleSlice T (fun y => fderivWithin ℝ U Ω y (0,1)) t i j θ =
      profileTimeAngleSlice T U t i (j+1) θ := by
  intro S Ω
  let e : SpaceTime × ℝ := (0,1)
  have shift (k : ℕ) : orderedDerivativeWithin Ω (List.replicate k e)
      (fun y => fderivWithin ℝ U Ω y e) = orderedDerivativeWithin Ω (List.replicate (k+1) e) U := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun F : SpaceTime × ℝ → E => fun y => fderivWithin ℝ F Ω y e) ih
  exact congrArg (fun F : SpaceTime × ℝ → E => fun x : Space =>
    orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) (fun z => F (z,θ)) (t,x)) (shift j)

theorem profileTimeAngleSlice_directional {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) (U : SpaceTime × ℝ → E)
    (i j : ℕ) (θ : ℝ) (a : Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let J (y : SpaceTime × ℝ) := fderiv ℝ (fun x => U ((y.1.1,x),y.2)) y.1.2
    ContDiffOn ℝ ∞ U Ω →
      profileTimeAngleSlice T (fun y => J y a) t i j θ =
        directional a (profileTimeAngleSlice T U t i j θ) := by
  intro S Ω J smooth
  let d := List.replicate i ((1,0):SpaceTime)
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  let f (z : SpaceTime) := orderedDerivativeWithin Ω α U (z,θ)
  let Jf (z : SpaceTime) := fderiv ℝ (fun x => f (z.1,x)) z.2
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  let ev := ContinuousLinearMap.apply ℝ E a
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (E := ℝ))
  have sJ : ContDiffOn ℝ ∞ J Ω := ((smooth.fderivWithin ho (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := inc))).congr (profile_spatial_fderiv_within (I := Icc (0:ℝ) T)
      (smooth.differentiableOn (by simp)))
  have sf : ContDiffOn ℝ ∞ f S := (orderedDerivativeWithin_contDiffOn ho smooth α).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  have angle : EqOn (fun z => orderedDerivativeWithin Ω α (ev ∘ J) (z,θ)) (ev ∘ Jf) S := by
    intro z hz
    have here : (z,θ) ∈ Ω := ⟨hz,mem_univ θ⟩
    exact (orderedDerivativeWithin_map ho sJ ev α here).trans
      (congrArg (fun K => ev K) (profile_spatial_derivative_word hT α smooth here))
  obtain ⟨sJf,commute⟩ := spatialJacobian_time_jet hT f sf
  funext x
  have here : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
  exact (orderedDerivativeWithin_congr_eqOn angle d here).trans
    ((orderedDerivativeWithin_map hs sJf ev d here).trans
      (congrArg (fun K : Space →L[ℝ] E => K a) (commute i here)))

theorem profile_source_derivative_slice_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A D R : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (t : Icc (0:ℝ) T) (U : SpaceTime × ℝ → E) (i j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let J (y : SpaceTime × ℝ) := fderiv ℝ (fun x => U ((y.1.1,x),y.2)) y.1.2
    ContDiffOn ℝ ∞ U Ω →
    (∀ k, SpatialGevreyL2 (profileTimeAngleSlice T U t i k θ) (A*D^k*(k.factorial:ℝ)^2) R) →
    (∀ h : Fin 3, SpatialGevreyL2 (profileTimeAngleSlice T (fun y => J y (axis h)) t i j θ)
      (4*R*(A*D^j*(j.factorial:ℝ)^2)) (4*R)) ∧
    SpatialGevreyL2 (profileTimeAngleSlice T (fun y => fderivWithin ℝ U Ω y (0,1)) t i j θ)
      (4*D*A*(4*D)^j*(j.factorial:ℝ)^2) R := by
  intro S Ω J smooth bounds
  constructor
  · intro h
    rw [profileTimeAngleSlice_directional hT t U i j θ (axis h) smooth]
    have fixed := (profileTimeAngleSlice_map hT t i j θ U (ContinuousLinearMap.id ℝ E) smooth).1
    exact (bounds j).directional fixed (by positivity) hR h
  · rw [profileTimeAngleSlice_angle]
    apply spatialGevreyL2_mono (by positivity) hR _ le_rfl (bounds (j+1))
    have fac := factorial_add_sq_le j 1
    simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] at fac
    refine (mul_le_mul_of_nonneg_left fac (mul_nonneg hA (pow_nonneg hD _))).trans_eq ?_
    rw [pow_succ,mul_pow]
    ring

end ChaplyginBlowup.Seed
