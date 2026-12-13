import ChaplyginBlowup.SeedEulerEffectiveCurvature

/-! The exact parent supplies the absolute and one-sided curvature
bounds of the linear right inverse. The two bounds keep their
different sizes, as in the manuscript. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace ChaplyginBlowup

open Acoustic

theorem SolvesOn.jacobi_curvatures_eq_enthalpy_hessian {u : Flow} {T t : ℝ} (sol : SolvesOn u T)
    (ht : t ∈ Ioo 0 T) (x : Space) :
    let ρ := Function.uncurry u.ρ
    let v := Function.uncurry u.v
    let H := fderiv ℝ (gradient (fun y => (1-((u.ρ t y)⁻¹)^2)/2)) x
    jacobiCurvature ρ v (t,x) = H ∧ effectiveJacobiCurvature ρ v (t,x) = H := by
  intro ρ v H
  obtain ⟨hMom,hEffective⟩ := sol.effective_curvature_eq_enthalpy_hessian ht x
  have hMass : relativeMassResidual ρ v (t,x) = 0 := sol.relative_mass_residual_zero ht x
  have convert : jacobiCurvature ρ v (t,x) = effectiveJacobiCurvature ρ v (t,x) := by
    rw [jacobiCurvature,effectiveJacobiCurvature,hMom,hMass]
    have adj₀ : (0 : Space →L[ℝ] Space).adjoint = 0 := map_zero _
    apply ContinuousLinearMap.ext
    intro q
    simp only [adj₀,zero_div,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,zero_smul,smul_zero,add_zero,sub_zero]
  exact ⟨convert.trans hEffective,hEffective⟩

/-- Transfer the two Hessian bounds to the same exact solution on the
shorter packet window, allowing distinct absolute and one-sided constants. -/
theorem SolvesOn.curvature_bounds_on_packet_window {u : Flow} {T U C₀ C₁ : ℝ} (sol : SolvesOn u T)
    (hUT : U ≤ T)
    (bound : ∀ (t : Icc (0:ℝ) T) x,
      let H := fderiv ℝ (gradient (fun y => (1-((u.ρ t y)⁻¹)^2)/2)) x
      ‖H‖ ≤ C₀ ∧ ∀ q : Space, ⟪H q,q⟫_ℝ ≤ C₁*‖q‖^2) :
    let ρ := Function.uncurry u.ρ
    let v := Function.uncurry u.v
    (∀ᵐ z ∂slabVolume U, ‖jacobiCurvature ρ v z‖ ≤ C₀) ∧
      ∀ᵐ z ∂slabVolume U, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v z q,q⟫_ℝ ≤ C₁*‖q‖^2 := by
  intro ρ v
  have ae : ∀ᵐ z ∂slabVolume U, z ∈ Ioo (0:ℝ) U ×ˢ (univ : Set Space) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have both : ∀ᵐ z ∂slabVolume U,
      ‖jacobiCurvature ρ v z‖ ≤ C₀ ∧
        ∀ q : Space, ⟪effectiveJacobiCurvature ρ v z q,q⟫_ℝ ≤ C₁*‖q‖^2 := ae.mono fun z hz => by
    have ht : z.1 ∈ Ioo (0:ℝ) T := ⟨hz.1.1,hz.1.2.trans_le hUT⟩
    obtain ⟨hJ,hEff⟩ := sol.jacobi_curvatures_eq_enthalpy_hessian ht z.2
    change ‖jacobiCurvature ρ v (z.1,z.2)‖ ≤ C₀ ∧
      ∀ q : Space, ⟪effectiveJacobiCurvature ρ v (z.1,z.2) q,q⟫_ℝ ≤ C₁*‖q‖^2
    rw [hJ,hEff]
    exact bound ⟨z.1,Ioo_subset_Icc_self ht⟩ z.2
  exact ⟨both.mono fun _ h => h.1,both.mono fun _ h => h.2⟩

/-- The one-sided seed margin at physical time follows from the given
slow-time margin. This uses the upper Hessian bound stated in Proposition 6.5. -/
theorem seed_curvature_reserve_of_slow_time {T τ μ C : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ)
    (_hτ : 0 ≤ τ) (hC : 0 ≤ C) (hWindow : μ*T ≤ τ) (pay : C*τ^2 ≤ Real.pi^2/4) :
    (3:ℝ)/4 ≤ 1-(C*μ^2)*T^2/Real.pi^2 := by
  have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hμ.le hT) hWindow 2) hC
  have hPhys : (C*μ^2)*T^2 ≤ Real.pi^2/4 := by
    calc
      _ = C*(μ*T)^2 := by ring
      _ ≤ _ := hSq.trans pay
  have hπ : 0 < Real.pi^2 := pow_pos Real.pi_pos _
  have h := (div_le_iff₀ hπ).mpr
    (hPhys.trans_eq (by ring : Real.pi^2/4 = (1/4:ℝ)*Real.pi^2))
  linarith only [h]

end ChaplyginBlowup
