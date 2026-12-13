import ChaplyginBlowup.SeedResidualBackgroundColumns
import ChaplyginBlowup.SeedResidualTimeAngleSlices
import ChaplyginBlowup.SeedPeriodicSourceSliceSum
import ChaplyginBlowup.SeedCompletedSourceFactorSlices
import ChaplyginBlowup.SeedSlowProductComponentGrades
import ChaplyginBlowup.SeedPeriodicFastProductForm
import ChaplyginBlowup.SeedClosedMixedSliceSum

/-! Linear terms left at the last retained profile order. The physical
time derivative costs one available time order and the two spatial
terms use derivatives of the profile and of its own background. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

def residualLinearProfileWithin (S : Set SpaceTime) (W : SpaceTime → SoundState)
    (U : SoundProfile) : SoundProfile := fun y =>
  soundJetResidual (W y.1) ((fderivWithin ℝ U (S ×ˢ (univ : Set ℝ)) y).comp (inl ℝ SpaceTime ℝ))+
    soundSpaceOperator (U y) (fderivWithin ℝ W S y.1)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
theorem residual_tail_linear_mixed {T X μ H D₀ : ℝ} (ht : 0 < T) (hx : 0 ≤ X)
    (hm : 0 ≤ μ) (hu : μ ≤ 1) (hH : 0 ≤ H) (hD : 0 ≤ D₀)
    {b q : ℕ} (W : SpaceTime → SoundState) (U : SoundProfile) (t : Icc (0:ℝ) T)
    (i j : ℕ) (hi : i+1 ≤ b) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let C (h : Fin 3) (z : SpaceTime) := fderiv ℝ (fun x => W (z.1,x)) z.2 (axis h)
    let Z := X^q
    let D := 4*(4*Z)
    let R := max D D₀
    let c := ‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖
    let B₀ := c*(μ*Z*(4*Z)^j*(j.factorial:ℝ)^2)
    let B₁ := ((D*(c*Z))*μ)*(D^j*(j.factorial:ℝ)^2)
    let g (h : Fin 3) := profileFastProductAtNormal (axis h)
    let A (h : Fin 3) := (2:ℝ)^i*(‖g h‖*H*B₁)
    let B (h : Fin 3) := (2:ℝ)^i*(‖(g h).flip‖*H*B₀)
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ U Ω → CompletedProfileMixedGrades T X μ b q U →
    (∀ h, ContDiffOn ℝ ∞ (C h) S) →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) W (t,x)) H D₀ ∧
      ∀ h, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (C h) (t,x)) H D₀) →
    SpatialGevreyL2 (profileTimeAngleSlice T (residualLinearProfileWithin S W U) t i j θ)
      ((B₀+∑ h : Fin 3, A h)+∑ h : Fin 3, B h) (2*R) := by
  intro S Ω d C Z D R c B₀ B₁ g A B sw su grades sc coeffs
  have unique : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have zpos : 0 ≤ Z := pow_nonneg hx _
  have dpos : 0 ≤ D := by dsimp only [D]; positivity
  have rpos : 0 ≤ R := dpos.trans (le_max_left _ _)
  have cpos : 0 ≤ c := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have b₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have b₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  let G (h : Fin 3) (y : SpaceTime × ℝ) := fderiv ℝ (fun x => U ((y.1.1,x),y.2)) y.1.2 (axis h)
  let Dt (y : SpaceTime × ℝ) := fderivWithin ℝ U Ω y (((1,0):SpaceTime),(0:ℝ))
  let L (h : Fin 3) (y : SpaceTime × ℝ) := g h (W y.1) (G h y)
  let L' (h : Fin 3) (y : SpaceTime × ℝ) := (g h).flip (C h y.1) (U y)
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have sG (h : Fin 3) : ContDiffOn ℝ ∞ (G h) Ω := by
    have sj : ContDiffOn ℝ ∞ (fun y : SpaceTime × ℝ => fderiv ℝ (fun x => U ((y.1.1,x),y.2)) y.1.2) Ω :=
      ((su.fderivWithin unique (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := inc))).congr
        (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) (su.differentiableOn (by simp)))
    exact sj.clm_apply (contDiffOn_const (c := axis h))
  have sd : ContDiffOn ℝ ∞ Dt Ω := (su.fderivWithin unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have sL (h : Fin 3) : ContDiffOn ℝ ∞ (L h) Ω :=
    ((g h).contDiff.comp_contDiffOn (sw.comp contDiff_fst.contDiffOn (fun _ hy => hy.1))).clm_apply (sG h)
  have sL' (h : Fin 3) : ContDiffOn ℝ ∞ (L' h) Ω :=
    ((g h).flip.contDiff.comp_contDiffOn ((sc h).comp contDiff_fst.contDiffOn (fun _ hy => hy.1))).clm_apply su
  have state (k : ℕ) (hk : k ≤ b) : SpatialGevreyL2 (profileTimeAngleSlice T U t k j θ) B₀ R :=
    spatialGevreyL2_mono b₀ (by positivity : 0 ≤ 4*Z) le_rfl
      ((show 4*Z ≤ D by dsimp only [D]; linarith only [zpos]).trans (le_max_left _ _))
      (grades.fixed_angle_state ht hx hm hu t k hk j θ su).1
  have product (P : SoundState →L[ℝ] SoundState →L[ℝ] SoundState) (F : SpaceTime → SoundState)
      (E : SoundProfile) {B : ℝ} (hb : 0 ≤ B) (sf : ContDiffOn ℝ ∞ F S) (se : ContDiffOn ℝ ∞ E Ω)
      (left : ∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) F (t,x)) H D₀)
      (right : ∀ k ≤ i, SpatialGevreyL2 (profileTimeAngleSlice T E t k j θ) B R) :
      SpatialGevreyL2 (profileTimeAngleSlice T (fun y => P (F y.1) (E y)) t i j θ)
        ((2:ℝ)^i*(‖P‖*H*B)) (2*R) := by
    unfold profileTimeAngleSlice
    simpa only [one_pow,mul_one] using
      (profile_coefficient_mixed_time_grade P ht rpos hH hb (μ := 1) zero_le_one le_rfl 0 0 i j t θ F E sf se
        (fun k hk => by simpa only [one_pow,mul_one] using
          spatialGevreySup_mono hH hD le_rfl (le_max_right D D₀) (left k hk))
        (fun k hk => by
          simp only [one_pow,mul_one]
          change SpatialGevreyL2 (profileTimeAngleSlice T E t k j θ) B R
          exact right k hk))
  have l (h : Fin 3) : SpatialGevreyL2 (profileTimeAngleSlice T (L h) t i j θ) (A h) (2*R) :=
    product (g h) W (G h) b₁ sw (sG h) (fun k hk => (coeffs k hk).1)
      (fun k hk => spatialGevreyL2_mono b₁ dpos le_rfl (le_max_left _ _)
        ((grades.source_factor_slices ht hx hm hu t k (by omega) j θ su).2.1 h))
  have l' (h : Fin 3) : SpatialGevreyL2 (profileTimeAngleSlice T (L' h) t i j θ) (B h) (2*R) :=
    product (g h).flip (C h) U b₀ (sc h) su (fun k hk => (coeffs k hk).2 h)
      (fun k hk => state k (by omega))
  have trace : SpatialGevreyL2 (profileTimeAngleSlice T Dt t i j θ) B₀ (2*R) := by
    dsimp only [Dt]
    rw [profileTimeAngleSlice_time ht t U i j θ su]
    exact spatialGevreyL2_mono b₀ rpos le_rfl (by linarith only [rpos]) (state (i+1) hi)
  have sumL := profileTimeAngleSlice_finset_sum ht Finset.univ L A t i j θ (fun h _ => sL h) (fun h _ => l h)
  have sumL' := profileTimeAngleSlice_finset_sum ht Finset.univ L' B t i j θ (fun h _ => sL' h) (fun h _ => l' h)
  have smoothL := ContDiffOn.sum (fun h (_ : h ∈ (Finset.univ : Finset (Fin 3))) => sL h)
  have smoothL' := ContDiffOn.sum (fun h (_ : h ∈ (Finset.univ : Finset (Fin 3))) => sL' h)
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  have timeSpace := (closed_profile_mixed_add_sub ht t (d i) α θ Dt (fun y => ∑ h, L h y) sd smoothL trace sumL).1
  have full := (closed_profile_mixed_add_sub ht t (d i) α θ (fun y => Dt y+∑ h, L h y)
    (fun y => ∑ h, L' h y) (sd.add smoothL) smoothL' timeSpace sumL').1
  have eq : EqOn (residualLinearProfileWithin S W U) (fun y => (Dt y+∑ h, L h y)+∑ h, L' h y) Ω := by
    intro y hy
    unfold residualLinearProfileWithin soundJetResidual
    rw [slow_product_as_coordinate_products,slow_product_as_coordinate_products]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro h _
      exact congrArg (g h (W y.1)) (congrArg (fun J : Space →L[ℝ] SoundState => J (axis h))
        (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) (su.differentiableOn (by simp)) y hy).symm)
    · apply Finset.sum_congr rfl
      intro h _
      exact congrArg (g h (U y)) (congrArg (fun J : Space →L[ℝ] SoundState => J (axis h))
        (fderiv_spaceSlice (sw.differentiableOn (by simp)) hy.1.1 y.1.2).symm)
  rw [profileTimeAngleSlice_congr t i j θ eq]
  exact full

end ChaplyginBlowup.Seed
