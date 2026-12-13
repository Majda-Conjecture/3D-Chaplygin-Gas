import ChaplyginBlowup.FirstPacketExactEnthalpyFromPrepared

/-! Slow enthalpy of a specified exact flow. The positive curvature is
paid on the full seed clock while the spatial bounds apply throughout
the packet's own closed interval. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The one-ended history in Lemma 6.1 uses the full slow seed time
and only the upper quadratic form of the slow pressure Hessian. -/
def SlowPacketHistoryCurvature (μ S seedTime absolute budget : ℝ) (f : Flow) : Prop :=
  ∃ upper : ℝ, 0 ≤ upper ∧ seedTime^2*upper ≤ budget ∧
    ∀ (τ : Icc (0:ℝ) S) x,
      let H := fderiv ℝ (gradient (fun y : Space => (1-((f.ρ (τ/μ) y)⁻¹)^2)/(2*μ^2))) x
      ‖H‖ ≤ absolute ∧ ∀ e : Space, ⟪H e,e⟫_ℝ ≤ upper*‖e‖^2

theorem ExactPacketEnthalpyBounds.slow_time_on_seed_clock
    {μ S seedTime absolute η budget : ℝ} {f : Flow}
    (hμ : 0 < μ) (hSeed : 0 ≤ seedTime) (window : seedTime ≤ 6*S)
    (physical : ExactPacketEnthalpyBounds (S/μ) (μ^2*absolute) η f)
    (cost : η*(36*Real.pi^2) ≤ budget) :
    SlowPacketHistoryCurvature μ S seedTime absolute budget f := by
  obtain ⟨K,hK,clock,spatial⟩ := physical
  let upper := (μ^2)⁻¹*K
  have non := inv_nonneg.mpr (sq_nonneg μ)
  have hu : 0 ≤ upper := mul_nonneg non hK
  have paid : seedTime^2*upper ≤ budget := calc
    _ ≤ (6*S)^2*upper := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hSeed window 2) hu
    _ = (K*(S/μ)^2/Real.pi^2)*(36*Real.pi^2) := by dsimp only [upper]; field_simp [hμ.ne',Real.pi_ne_zero]; ring
    _ ≤ η*(36*Real.pi^2) := mul_le_mul_of_nonneg_right clock (by positivity)
    _ ≤ _ := cost
  refine ⟨upper,hu,paid,?_⟩
  intro s x H
  let t : Icc (0:ℝ) (S/μ) := ⟨s/μ,div_nonneg s.property.1 hμ.le,div_le_div_of_nonneg_right s.property.2 hμ.le⟩
  let p (y : Space) := (1-((f.ρ t y)⁻¹)^2)/2
  let J := fderiv ℝ (gradient p) x
  have bound : ‖J‖ ≤ μ^2*absolute ∧ ∀ e : Space, ⟪J e,e⟫_ℝ ≤ K*‖e‖^2 := spatial t x
  have scale : (fun y => (1-((f.ρ t y)⁻¹)^2)/(2*μ^2)) = (μ^2)⁻¹ • p := by
    funext y
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv_rev,p]
    ring
  have g : gradient ((μ^2)⁻¹ • p) = (μ^2)⁻¹ • gradient p := by
    funext y
    simp only [gradient,fderiv_const_smul_field,Pi.smul_apply,map_smul]
  have equation : H = (μ^2)⁻¹ • J := by
    change fderiv ℝ (gradient (fun y => (1-((f.ρ t y)⁻¹)^2)/(2*μ^2))) x = _
    rw [scale,g,fderiv_const_smul_field,Pi.smul_apply]
  rw [equation]
  constructor
  · rw [norm_smul,Real.norm_of_nonneg non]
    exact (mul_le_mul_of_nonneg_left bound.1 non).trans_eq (by field_simp [hμ.ne'])
  · intro e
    rw [smul_apply,real_inner_smul_left]
    exact (mul_le_mul_of_nonneg_left (bound.2 e) non).trans_eq (mul_assoc _ _ _).symm

end ChaplyginBlowup.Seed
