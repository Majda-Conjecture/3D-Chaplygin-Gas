import ChaplyginBlowup.OuterSeedExactRadialFromSelectedProfile
import ChaplyginBlowup.SoundSpeed

/-! For an exact Chaplygin flow the two evolution equations recover the
time derivatives from the spatial radial envelope. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Seed
open Acoustic Newtonian

private theorem read_physical_partial_derivatives
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
    {t : ℝ} (ht : 0 ≤ t) {x : Space} (d : DifferentiableAt ℝ f (t,x)) :
    derivWithin (fun s => f (s,x)) (Ici 0) t = fderiv ℝ f (t,x) (1,0) ∧
      ∀ y : Space, fderiv ℝ (fun a => f (t,a)) x y = fderiv ℝ f (t,x) (0,y) := by
  refine ⟨(hasDerivAt_timeSlice d).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ ht),?_⟩
  have eq := (d.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv
  exact fun y => congrArg (fun L : Space →L[ℝ] E => L y) eq

set_option maxHeartbeats 6500000 in
theorem SeedSpatialRadialEnvelope.exact_firstOrder_coefficients
    {T V C : ℝ} {b : ℝ≥0∞} {f : Flow} (sol : SolvesOn f T)
    (hC : 0 ≤ C)
    (range : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖f.v t x‖ ≤ V ∧ (f.ρ t x)⁻¹ ≤ C)
    (radial : SeedSpatialRadialEnvelope T b f) :
    let v := Function.uncurry f.v
    let c (z : SpaceTime) := (f.ρ z.1 z.2)⁻¹
    let K := max 2 (3*C+V)
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    ∃ E : ℝ → ℝ, Measurable E ∧ AntitoneOn E (Ioi 0) ∧ (∀ r, 0 ≤ E r) ∧
      IntegrableOn E (Ioi 0) ∧
      eLpNorm E 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm E 4 ν ≤ ENNReal.ofReal K*b ∧
      ∀ t ∈ Ioo 0 T, ∀ x,
        relativeMassResidual (fun z => (c z)⁻¹) v (t,x) = 0 ∧
        ∀ i, newtonFirstOrderCoefficients c v (t,x) i ≤ E ‖x‖ := by
  intro v c K ν
  obtain ⟨B,meas,mono,non,integ,budget,grads⟩ := radial
  have hk : 2 ≤ K := le_max_left _ _
  have k0 := zero_le_two.trans hk
  refine ⟨K • B,meas.const_smul K,fun _ hr _ hs h => mul_le_mul_of_nonneg_left (mono hr hs h) k0,
    fun r => mul_nonneg k0 (non r),integ.const_mul K,?_,?_⟩
  · rw [radial_inverse_budget_smul,Real.enorm_of_nonneg k0]
    exact mul_le_mul_right budget _
  intro t ht x
  let z : SpaceTime := (t,x)
  let Jv := fderiv ℝ (f.v t) x
  let Jc := fderiv ℝ (fun y => (f.ρ t y)⁻¹) x
  have t₁ : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have loc : Ico (0:ℝ) T ×ˢ (univ : Set Space) ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) from ⟨ht,mem_univ _⟩))
      (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have dv : DifferentiableAt ℝ v z := (sol.smoothV.contDiffAt loc).differentiableAt (by simp)
  have cpos : 0 < c z := inv_pos.mpr (sol.positiveRho t t₁ x)
  have dc : DifferentiableAt ℝ c z :=
    ((sol.smoothRho.contDiffAt loc).differentiableAt (by simp)).inv (sol.positiveRho t t₁ x).ne'
  have pv := read_physical_partial_derivatives ht.1.le dv
  have pc := read_physical_partial_derivatives ht.1.le dc
  have laws := ((solves_iff_sound_equations sol.positiveTime sol.smoothV sol.smoothRho sol.positiveRho).mp sol) t t₁ x
  have hSound : fderiv ℝ c z (1,0)+Jc (v z) = c z*spatialDivergence v z := by
    have law := laws.1
    change derivWithin (fun a => c (a,x)) (Ici 0) t+Jc (v z) = c z*spatialDivergence v z at law
    rwa [pc.1] at law
  have hSpeed : fderiv ℝ v z (1,0)+Jv (v z) = c z • gradient (fun y => c (t,y)) x := by
    have law := laws.2
    change derivWithin (fun a => v (a,x)) (Ici 0) t+Jv (v z) = c z • gradient (fun y => c (t,y)) x at law
    rwa [pv.1] at law
  have mass : relativeMassResidual (fun z => (c z)⁻¹) v z = 0 := by
    rw [relativeMassResidual_inv_sound_of_ne_zero cpos.ne']
    have mat : materialDerivative v c z = c z*spatialDivergence v z := by
      change fderiv ℝ c z (1,v z) = _
      rw [show ((1,v z):SpaceTime) = (1,0)+(0,v z) by simp,map_add,← pc.2]
      exact hSound
    rw [mat, mul_div_cancel_left₀ _ cpos.ne',sub_self]
  have g := grads ⟨t,Ioo_subset_Icc_self ht⟩ x
  change ‖Jv‖+‖Jc‖ ≤ B ‖x‖ at g
  have Gv : ‖Jv‖ ≤ B ‖x‖ := (le_add_of_nonneg_right (norm_nonneg _)).trans g
  have Gc : ‖Jc‖ ≤ B ‖x‖ := (le_add_of_nonneg_left (norm_nonneg _)).trans g
  have hDiv : ‖spatialDivergence v z‖ ≤ 3*‖Jv‖ := by
    calc
      _ ≤ ∑ i : Fin 3, ‖fderiv ℝ v (t,x) (0,axis i)‖ := divergence_spatial_bound dv
      _ = ∑ i : Fin 3, ‖Jv (axis i)‖ := Finset.sum_congr rfl (fun i _ =>
        congrArg norm (pv.2 (axis i)).symm)
      _ ≤ ∑ _ : Fin 3, ‖Jv‖ := Finset.sum_le_sum fun i _ => by
        simpa [axis,PiLp.norm_single] using Jv.le_opNorm (axis i)
      _ = _ := by simp
  have cs : ‖c z‖ ≤ C := by
    rw [Real.norm_of_nonneg cpos.le]
    exact (range t ht x).2
  have vs : ‖v z‖ ≤ V := (range t ht x).1
  have wt : (3*C+V)*B ‖x‖ ≤ K*B ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (non ‖x‖)
  have vc : ‖fderiv ℝ v z (1,0)‖ ≤ K*B ‖x‖ := by
    rw [eq_sub_of_add_eq hSpeed]
    have grad : ‖gradient (fun y => c (t,y)) x‖ = ‖Jc‖ := LinearIsometryEquiv.norm_map _ _
    apply (norm_sub_le _ _).trans
    rw [norm_smul,grad]
    apply le_trans (add_le_add (mul_le_mul cs Gc (norm_nonneg _) hC)
      ((Jv.le_opNorm _).trans (mul_le_mul Gv vs (norm_nonneg _) (non ‖x‖))))
    have h₁ : C*B ‖x‖+B ‖x‖*V ≤ (3*C+V)*B ‖x‖ := by nlinarith only [mul_nonneg hC (non ‖x‖)]
    exact h₁.trans wt
  have cc : ‖fderiv ℝ c z (1,0)‖ ≤ K*B ‖x‖ := by
    rw [eq_sub_of_add_eq hSound]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact (add_le_add (mul_le_mul cs (hDiv.trans (mul_le_mul_of_nonneg_left Gv (by norm_num)))
      (norm_nonneg _) hC) ((Jc.le_opNorm _).trans (mul_le_mul Gc vs (norm_nonneg _) (non ‖x‖)))).trans
      ((by ring : C*(3*B ‖x‖)+B ‖x‖*V = (3*C+V)*B ‖x‖).le.trans wt)
  have hOne : B ‖x‖ ≤ K*B ‖x‖ :=
    le_mul_of_one_le_left (non ‖x‖) (one_le_two.trans hk)
  refine ⟨mass,fun i => ?_⟩
  fin_cases i
  · exact cc
  · exact vc
  · exact Gc.trans hOne
  · exact Gv.trans hOne
  · change |relativeMassResidual (fun z => (c z)⁻¹) v z| ≤ K*B ‖x‖
    rw [mass,abs_zero]
    exact mul_nonneg k0 (non ‖x‖)
  · change 2*‖Jv‖+|relativeMassResidual (fun z => (c z)⁻¹) v z| ≤ K*B ‖x‖
    rw [mass,abs_zero,add_zero]
    exact mul_le_mul hk Gv (norm_nonneg _) k0

end ChaplyginBlowup.Seed
