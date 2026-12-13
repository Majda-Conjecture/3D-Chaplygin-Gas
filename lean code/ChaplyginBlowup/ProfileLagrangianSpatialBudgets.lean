import ChaplyginBlowup.ProfileLagrangianTotalBudgets
import ChaplyginBlowup.DerivativeWeightComposition

/-! Spatial estimates on the original particle maps supply the initial
data for their closed-time Lagrangian derivative recurrence. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight

set_option maxHeartbeats 5000000 in
/-- One spatial derivative and composition with the original forward
map put all four Lagrangian coefficients in the same spatial class. -/
theorem lagrangian_spatial_budgets {T H r A cShift : ℝ}
    (X Y v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A) (hcShift : 0 ≤ cShift)
    (hShift : ∀ n, weight (n+1) A r ≤
      (r*Real.exp (cShift*(1+A)))*weight n (A+(1+A)) r) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S →
    (∀ n, 0 < n → ∀ (t : Icc (0:ℝ) T) x,
      ‖iteratedFDeriv ℝ n (fun y => X (t,y)) x‖ ≤ H*weight n A r ∧
      ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ H*weight n A r) →
    ProfileMixedJetBound T v 0 A r H → ProfileMixedJetBound T c 0 A r H →
    let B := A+(1+A)
    let D := H*(r*Real.exp (cShift*(1+A)))
    let R := r*(H*r+2)*Real.exp B
    ProfileMixedJetBound T (velocityJacobian X) 0 B R D ∧
    ProfileMixedJetBound T (velocityJacobian Y ∘ flowLift X) 0 B R D ∧
    ProfileMixedJetBound T (v ∘ flowLift X) 0 B R D ∧
    ProfileMixedJetBound T (c ∘ flowLift X) 0 B R D := by
  intro S hX hY hv hc hMaps hV hC B D R
  have hH₀ := zero_le_one.trans hH
  have hr₀ := zero_le_one.trans hr
  have hAB : A ≤ B := le_add_of_nonneg_right (by positivity)
  have hB := hA.trans hAB
  have hHD : H ≤ D := le_mul_of_one_le_right hH₀
    (one_le_mul_of_one_le_of_one_le hr (Real.one_le_exp (by positivity)))
  have hD := hH₀.trans hHD
  have hrR : r ≤ R := by
    dsimp only [R]
    rw [mul_assoc]
    exact le_mul_of_one_le_right hr₀ (one_le_mul_of_one_le_of_one_le
      (by linarith only [mul_nonneg hH₀ hr₀]) (Real.one_le_exp hB))
  have raise (n : ℕ) : H*weight n A r ≤ D*weight n B r := by
    unfold weight
    gcongr
  have radius (n : ℕ) : D*weight n B r ≤ D*weight n B R := by
    have := hr₀.trans hrR
    unfold weight
    gcongr
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {u : SpaceTime → E} (hu : ContDiffOn ℝ ∞ u S) (t : Icc (0:ℝ) T) :
      ContDiff ℝ ∞ (fun y => u (t,y)) :=
    hu.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have gradient (U : SpaceTime → Space) (hU : ContDiffOn ℝ ∞ U S)
      (bounds : ∀ n, 0 < n → ∀ (t : Icc (0:ℝ) T) x,
        ‖iteratedFDeriv ℝ n (fun y => U (t,y)) x‖ ≤ H*weight n A r)
      (t : Icc (0:ℝ) T) (x : Space) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (fun y => velocityJacobian U (t,y)) x‖ ≤ D*weight n B r := by
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (fun y => U (t,y))) x‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv]
    exact (bounds (n+1) (by omega) t x).trans
      ((mul_le_mul_of_nonneg_left (hShift n) hH₀).trans_eq (mul_assoc _ _ _).symm)
  have composition {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (u : SpaceTime → E) (hs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun y => u (t,y)))
      (bounds : ∀ (t : Icc (0:ℝ) T) x n,
        ‖iteratedFDeriv ℝ n (fun y => u (t,y)) x‖ ≤ D*weight n B r) :
      ProfileMixedJetBound T (u ∘ flowLift X) 0 B R D := by
    apply profileMixedJetBound_zero_iff.mpr
    intro t x n
    have h := norm_iteratedFDerivWithin_comp_le_weight (mem_univ x)
      uniqueDiffOn_univ uniqueDiffOn_univ (fun y _ => mem_univ (X (t,y)))
      (slice hX t).contDiffOn (hs t).contDiffOn hB hD hH₀ hr₀ hr₀
      (fun m => by rw [iteratedFDerivWithin_univ]; exact bounds t (X (t,x)) m)
      (fun m hm => by
        rw [iteratedFDerivWithin_univ]
        exact ((hMaps m hm t x).1).trans (by unfold weight; gcongr)) n
    simpa only [iteratedFDerivWithin_univ,Function.comp_def,flowLift,R] using h
  refine ⟨profileMixedJetBound_zero_iff.mpr (fun t x n =>
    (gradient X hX (fun m hm t x => (hMaps m hm t x).1) t x n).trans (radius n)),
    composition (velocityJacobian Y) (fun t => (slice hY t).fderiv_right (by simp))
      (gradient Y hY (fun m hm t x => (hMaps m hm t x).2)),
    composition v (slice hv) (fun t x n =>
      (profileMixedJetBound_zero_iff.mp hV t x n).trans (raise n)),
    composition c (slice hc) (fun t x n =>
      (profileMixedJetBound_zero_iff.mp hC t x n).trans (raise n))⟩

end ChaplyginBlowup.Ray
