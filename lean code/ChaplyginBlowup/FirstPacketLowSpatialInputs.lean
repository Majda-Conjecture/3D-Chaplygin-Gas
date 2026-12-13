import ChaplyginBlowup.PhysicalPhaseGraphTwoDerivatives
import ChaplyginBlowup.ProfileTotalJetProduct
import ChaplyginBlowup.DerivativeWeightMonotonicity

/-! Read the closed sound Hessian and phase graph from the same arrays used
by the finite expansion. Only the zero time grade is used here. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 5500000 in
theorem closed_parent_hessian_spatial_inputs
    {T a r : ℝ} {N : ℕ} {φ c : SpaceTime → ℝ} {m : SpaceTime → Space}
    {Hc Hm : ℕ → ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hr : 1 ≤ r)
    (hHc : 0 ≤ Hc 0) (hHm : 0 ≤ Hm 0)
    (hC : ProfileTotalJetBound T c N 0 a r Hc) (hM : ProfileTotalJetBound T m N 0 a r Hm) :
    let I := Icc (0:ℝ) T
    let Q := I ×ˢ (univ : Set Space)
    let D := max 1 (Hm 0*weight 1 a r)
    let C := Hc 0*weight 2 a r
    ContDiffOn ℝ ∞ c Q → ContDiffOn ℝ ∞ φ Q → ContDiffOn ℝ ∞ m Q →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (m (t,x))) x) →
    (∀ (t : I) x i, 1 ≤ i → i ≤ 2 →
      ‖iteratedFDeriv ℝ i (fun y : Space => (y,φ (t,y))) x‖ ≤ D^i) ∧
    (∀ (t : I) x, |c (t,x)| ≤ C ∧ ‖gradient (fun y => c (t,y)) x‖ ≤ C ∧
      ‖fderiv ℝ (gradient (fun y => c (t,y))) x‖ ≤ C) := by
  intro I Q D C hc hφ hm hDer
  have read (t : I) (x : Space) (i : ℕ) (hi : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (fun y => c (t,y)) x‖ ≤ C := by
    have h := hC t 0 (Nat.zero_le _) x i
    simp only [Nat.add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (weight_mono_order ha hr hi) hHc)
  have normal (t : I) (x : Space) (i : ℕ) (hi : i ≤ 1) :
      ‖iteratedFDeriv ℝ i (fun y => m (t,y)) x‖ ≤ D := by
    have h := hM t 0 (Nat.zero_le _) x i
    simp only [Nat.add_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (weight_mono_order ha hr hi) hHm).trans (le_max_right _ _))
  have slice (t : I) : MapsTo (fun y : Space => ((t:ℝ),y)) univ Q :=
    fun y _ => ⟨t.property,mem_univ y⟩
  refine ⟨?_,?_⟩
  · intro t x
    have h1 := normal t x 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h1
    have h0 := normal t x 0 (Nat.zero_le 1)
    rw [norm_iteratedFDeriv_zero] at h0
    exact physicalPhaseGraph_two_spatial_derivatives (le_max_left _ _)
      (contDiffOn_univ.mp (hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (slice t)))
      (contDiffOn_univ.mp (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (slice t)))
      (hDer t) x h0 h1
  · intro t x
    have h1 := read t x 1 (by decide)
    rw [norm_iteratedFDeriv_one,← toDual_gradient,(toDual ℝ Space).norm_map] at h1
    have h0 := read t x 0 (Nat.zero_le 2)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h0
    have hs := contDiffOn_univ.mp (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (slice t))
    let L := (toDual ℝ Space).symm
    let E := fderiv ℝ (fderiv ℝ (fun y : Space => c (t,y))) x
    have smoothDerivative : ContDiff ℝ ∞ (fderiv ℝ (fun y : Space => c (t,y))) :=
      hs.fderiv_right (by simp)
    have deriv := (L.toContinuousLinearMap.hasFDerivAt.comp x
      (smoothDerivative.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (gradient (fun y => c (t,y))) x = L.toContinuousLinearMap.comp E at deriv
    have hE : ‖E‖ ≤ C := by
      dsimp only [E]
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
      exact read t x 2 le_rfl
    refine ⟨h0,h1,?_⟩
    rw [deriv]
    refine (opNorm_le_bound _ (norm_nonneg E) fun q => ?_).trans hE
    change ‖L (E q)‖ ≤ ‖E‖*‖q‖
    rw [L.norm_map]
    exact E.le_opNorm q

end ChaplyginBlowup.Acoustic
