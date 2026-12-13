import ChaplyginBlowup.Equation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! The ray and amplitude equations. -/
noncomputable section

open Set
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

def amplitudeRhs (M : Space →L[ℝ] Space) (m u : Space) : Space :=
  -(M u) + (2 * ⟪m, M u⟫ / ‖m‖^2) • m

/-- In the derivative of the inner product, the longitudinal correction cancels the two terms involving the velocity gradient and its adjoint. -/
theorem inner_rate (M : Space →L[ℝ] Space) (m u : Space) (hm : m ≠ 0) :
    ⟪m, amplitudeRhs M m u⟫ + ⟪-(M.adjoint m), u⟫ = 0 := by
  rw [amplitudeRhs, inner_add_right, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  field_simp [norm_ne_zero_iff.mpr hm]
  ring

/-- The ray and amplitude equations on the closed time interval preserve the initial orthogonality of the frequency and amplitude. -/
theorem inner_constant {a b : ℝ} (M : ℝ → Space →L[ℝ] Space) (m u : ℝ → Space)
    (hn : ∀ t ∈ Icc a b, m t ≠ 0)
    (hm : ∀ t ∈ Icc a b, HasDerivWithinAt m (-((M t).adjoint (m t))) (Icc a b) t)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (amplitudeRhs (M t) (m t) (u t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : ⟪m t, u t⟫ = ⟪m a, u a⟫ := by
  have hder (y : ℝ) (hy : y ∈ Icc a b) :
      HasDerivWithinAt (fun s => ⟪m s, u s⟫) 0 (Icc a b) y :=
    ((hm y hy).inner ℝ (hu y hy)).congr_deriv (inner_rate _ _ _ (hn y hy))
  exact constant_of_has_deriv_right_zero (fun y hy => (hder y hy).continuousWithinAt)
    (fun y hy => (hder y (mem_Icc_of_Ico hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy))
    _ ht

/-- Along F′ = MF and m′ = −Mᵀm, the pairing of m with the image under F of any fixed direction in label space is constant. -/
theorem frequency_pairing_constant {a b : ℝ} {F M : ℝ → Space →L[ℝ] Space}
    {m : ℝ → Space} (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F ((M t).comp (F t)) (Icc a b) t)
    (hm : ∀ t ∈ Icc a b, HasDerivWithinAt m (-((M t).adjoint (m t))) (Icc a b) t)
    (e : Space) {t : ℝ} (ht : t ∈ Icc a b) : ⟪m t, F t e⟫ = ⟪m a, F a e⟫ := by
  have hpair (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun z => ⟪m z, F z e⟫) 0 (Icc a b) s := by
    have hc : HasDerivWithinAt (fun _ : ℝ => e) 0 (Icc a b) s :=
      hasDerivWithinAt_const _ _ _
    have he : HasDerivWithinAt (fun z => F z e) (M s (F s e)) (Icc a b) s := by
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using (hF s hs).clm_apply hc
    refine ((hm s hs).inner ℝ he).congr_deriv ?_
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, add_neg_cancel]
  exact constant_of_has_deriv_right_zero (fun s hs => (hpair s hs).continuousWithinAt)
    (fun s hs => (hpair s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    _ ht

/-- If F is invertible and initially the identity, the conserved pairing gives the inverse transpose formula for the frequency. -/
theorem frequency_inverse_transpose {a b : ℝ} (F : ℝ → Space ≃L[ℝ] Space)
    (hF₀ : F a = ContinuousLinearEquiv.refl ℝ Space) {M : ℝ → Space →L[ℝ] Space}
    {m : ℝ → Space} (hF : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => (F s : Space →L[ℝ] Space))
        ((M t).comp (F t : Space →L[ℝ] Space)) (Icc a b) t)
    (hm : ∀ t ∈ Icc a b, HasDerivWithinAt m (-((M t).adjoint (m t))) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    m t = ((F t).symm : Space →L[ℝ] Space).adjoint (m a) := by
  apply ext_inner_right ℝ
  intro e
  rw [ContinuousLinearMap.adjoint_inner_left]
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    hF₀, ContinuousLinearEquiv.refl_apply] using
    frequency_pairing_constant hF hm ((F t).symm e) ht

end ChaplyginBlowup.Ray
