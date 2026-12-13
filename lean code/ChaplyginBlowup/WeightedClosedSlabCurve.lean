import ChaplyginBlowup.ConjugatingWeight
import ChaplyginBlowup.OuterRadialTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The weighted bounds of the exact stages give the physical
continuous paths in the uniform norm that are used in the outer limit. -/

noncomputable section

open Filter Set
open scoped NNReal Topology ZeroAtInfty

namespace ChaplyginBlowup.Acoustic

theorem conjugatingWeight_inverse_tendsto_zero {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Tendsto (fun x => (conjugatingWeight a R x)⁻¹) (cocompact Space) (𝓝 0) := by
  have hNorm : Tendsto (fun x : Space => ‖x‖) (cocompact Space) atTop := tendsto_norm_cocompact_atTop
  have hSq : Tendsto (fun x : Space => ‖x‖^2) (cocompact Space) atTop := by
    simpa only [pow_two] using hNorm.atTop_mul_atTop₀ hNorm
  have hRad : Tendsto (fun x : Space => 1+‖x‖^2/R^2) (cocompact Space) atTop :=
    tendsto_atTop_add_const_left _ _ (hSq.atTop_div_const (sq_pos_of_pos hR))
  have hWeight : Tendsto (conjugatingWeight a R) (cocompact Space) atTop :=
    (tendsto_rpow_atTop (half_pos ha)).comp hRad
  exact hWeight.inv_tendsto_atTop

/-- A uniformly bounded time derivative and the actual weighted
supremum bound supply a continuous curve of the very same slices. -/
theorem exists_weightedClosedSlabCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a R M : ℝ} (ha : 0 < a) (hR : 0 < R) (L : ℝ≥0)
    (f fₜ : ℝ → Space → E)
    (hSpatial : ∀ t ∈ Icc 0 T, Continuous (f t))
    (hDerivative : ∀ x t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun s => f s x) (fₜ t x) (Icc 0 T) t)
    (hRate : ∀ x t, t ∈ Icc 0 T → ‖fₜ t x‖ ≤ L)
    (hWeight : ∀ x t, t ∈ Icc 0 T → conjugatingWeight a R x*‖f t x‖ ≤ M) :
    ∃ U : C(Icc (0:ℝ) T,C₀(Space,E)), LipschitzWith L U ∧ ∀ t x, U t x = f t x := by
  have hTail : Tendsto (fun x => M*(conjugatingWeight a R x)⁻¹) (cocompact Space) (𝓝 0) := by
    simpa only [mul_zero] using (conjugatingWeight_inverse_tendsto_zero ha hR).const_mul M
  let U (t : Icc (0:ℝ) T) : C₀(Space,E) :=
    { toFun := f t
      continuous_toFun := hSpatial t t.property
      zero_at_infty' := by
        refine squeeze_zero_norm (fun x => ?_) hTail
        rw [← div_eq_mul_inv,le_div_iff₀ (conjugatingWeight_pos a R x),mul_comm]
        exact hWeight x t t.property }
  have hTimeStep (x : Space) (s t : Icc (0:ℝ) T) (hst : (s:ℝ) ≤ t) :
      dist (f t x) (f s x) ≤ (L:ℝ)*dist t s := by
    have hSub : Icc (s:ℝ) (t:ℝ) ⊆ Icc 0 T :=
      Icc_subset_Icc s.property.1 t.property.2
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun v => f v x) (f' := fun v => fₜ v x) (a := (s:ℝ)) (b := (t:ℝ))
      (fun v hv => (hDerivative x v (hSub hv)).mono hSub)
      (fun v hv => hRate x v (hSub (Ico_subset_Icc_self hv))) (t:ℝ) ⟨hst,le_rfl⟩
    simpa only [dist_eq_norm,Subtype.dist_eq,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] using h
  have hLip : LipschitzWith L U := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    apply (BoundedContinuousFunction.dist_le (mul_nonneg L.coe_nonneg dist_nonneg)).2
    intro x
    change dist (f s x) (f t x) ≤ (L:ℝ)*dist s t
    rcases le_total (s:ℝ) (t:ℝ) with hst | hts
    · rw [dist_comm (f s x),dist_comm s]
      exact hTimeStep x s t hst
    · exact hTimeStep x t s hts
  exact ⟨⟨U,hLip.continuous⟩,hLip,fun _ _ => rfl⟩

end ChaplyginBlowup.Acoustic
