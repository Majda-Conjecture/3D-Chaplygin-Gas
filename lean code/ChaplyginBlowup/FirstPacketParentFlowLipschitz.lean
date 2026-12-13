import ChaplyginBlowup.OuterSeedFlowSpatialClass
import ChaplyginBlowup.FirstPacketParentHessianBudget

/-! The actual parent ray supplies the spatial Lipschitz inputs of the
completed-packet flow. The inverse Jacobian is measured in label variables,
using the inverse Hessian in physical variables and the same forward map. -/

noncomputable section
open Set
open scoped ContDiff NNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxHeartbeats 12000000 in
theorem exists_first_ray_parent_flow_lipschitz_cost :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {μ S ℓ K aw R budget : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
      1 ≤ K → 0 ≤ aw → aw ≤ (3:ℝ)/2 → 1 ≤ R →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let slab := I ×ˢ (univ : Set Space)
      let X (w : SpaceTime) := ray.maps w.1 w.2
      WeightedSeedStateClass u T aw R budget →
      ContDiffOn ℝ ∞ (fun w : SpaceTime => (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)) slab →
      ∀ U : ℝ, C*(1+Real.log (1+T)+Real.log K+budget) ≤ U →
      let J := Real.toNNReal (Real.exp U)
      (∀ t : I, LipschitzWith J (ray.maps t : Space → Space) ∧
        LipschitzWith J ((ray.maps t).symm : Space → Space)) ∧
      (∀ (t : I) x, ‖inverseFlowJacobian X (t,x)‖ ≤ J) ∧
      ∀ t : I, LipschitzWith J (fun x => inverseFlowJacobian X (t,x)) := by
  obtain ⟨C,hC,spatial⟩ := exists_first_ray_particle_spatial_class
  refine ⟨4+(2:ℝ)^16*C+Real.log 4, by
    have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    nlinarith only [hC,hlog], ?_⟩
  intro μ S ℓ K aw R budget u ray hK haw hawUpper hR T I slab X state smooth U hU J
  obtain ⟨H,r,A,hH,hr,hA,cost,_two,maps⟩ := spatial ray hK haw hawUpper hR state smooth
  have pay : K ≤ Real.exp U ∧ H*weight 2 A r*K ≤ Real.exp U := by
    let Λ := 1+Real.log (1+T)+Real.log K+budget
    have hb : 0 ≤ budget := by
      obtain ⟨_,H₀,r₀,A₀,_,_,_,hH₀,hr₀,hA₀,hBudget,_⟩ := state
      exact (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hBudget
    have hLogT := Real.log_nonneg (le_add_of_nonneg_right ray.time_pos.le)
    have hLogK := Real.log_nonneg hK
    have hLog4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have hΛ : 1 ≤ Λ := by dsimp only [Λ,T]; linarith only [hb,hLogT,hLogK]
    have hKΛ : Real.log K ≤ Λ := by dsimp only [Λ,T]; linarith only [hb,hLogT]
    have hKU : K ≤ Real.exp Λ := by
      rw [← Real.exp_log (zero_lt_one.trans_le hK)]
      exact Real.exp_le_exp.mpr hKΛ
    have hSecond : H*weight 2 A r ≤ Real.exp ((1+(2:ℝ)^16*C+Real.log 4)*Λ) :=
      first_packet_parent_order_two_cost hH hr (le_refl (1:ℝ)) hΛ (by simpa only [Real.log_one,add_zero] using cost)
    have hΛU : Λ ≤ U := by
      change (4+(2:ℝ)^16*C+Real.log 4)*Λ ≤ U at hU
      have hCoeff : 1 ≤ 4+(2:ℝ)^16*C+Real.log 4 := by nlinarith only [hC,hLog4]
      exact (le_mul_of_one_le_left (zero_le_one.trans hΛ) hCoeff).trans hU
    refine ⟨hKU.trans (Real.exp_le_exp.mpr hΛU),?_⟩
    calc
      _ ≤ Real.exp ((1+(2:ℝ)^16*C+Real.log 4)*Λ)*Real.exp Λ :=
        mul_le_mul hSecond hKU (zero_le_one.trans hK) (Real.exp_pos _).le
      _ = Real.exp ((1+(2:ℝ)^16*C+Real.log 4)*Λ+Λ) := (Real.exp_add _ _).symm
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by
        change (4+(2:ℝ)^16*C+Real.log 4)*Λ ≤ U at hU
        nlinarith only [hU,zero_le_one.trans hΛ])
  have slices (t : I) : ContDiff ℝ ∞ (ray.maps t : Space → Space) ∧
      ContDiff ℝ ∞ ((ray.maps t).symm : Space → Space) :=
    ⟨ray.smooth_forward.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x => ⟨t.property,mem_univ x⟩),
     ray.smooth_inverse.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x => ⟨t.property,mem_univ x⟩)⟩
  have originalLip (t : I) : LipschitzWith (Real.toNNReal K) (ray.maps t : Space → Space) ∧
      LipschitzWith (Real.toNNReal K) ((ray.maps t).symm : Space → Space) := by
    constructor
    · apply lipschitzWith_of_nnnorm_fderiv_le ((slices t).1.differentiable (by simp))
      intro x
      apply NNReal.coe_le_coe.mp
      change ‖fderiv ℝ (ray.maps t : Space → Space) x‖ ≤ (Real.toNNReal K:ℝ)
      simpa only [velocityJacobian,Real.coe_toNNReal K (zero_le_one.trans hK)] using (ray.distortion t x).1
    · apply lipschitzWith_of_nnnorm_fderiv_le ((slices t).2.differentiable (by simp))
      intro x
      apply NNReal.coe_le_coe.mp
      change ‖fderiv ℝ ((ray.maps t).symm : Space → Space) x‖ ≤ (Real.toNNReal K:ℝ)
      have eq := inverseFlowJacobian_eq_fderiv_symm ray.maps t ((ray.maps t).symm x)
        ((slices t).1.differentiable (by simp)) ((slices t).2.differentiable (by simp))
      simpa only [eq,Homeomorph.apply_symm_apply,Real.coe_toNNReal K (zero_le_one.trans hK)] using
        (ray.distortion t ((ray.maps t).symm x)).2
  have inverseLip (t : I) : LipschitzWith (Real.toNNReal (H*weight 2 A r))
      (fderiv ℝ ((ray.maps t).symm : Space → Space)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le
      (((slices t).2.fderiv_right (m := ∞) (by simp)).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fderiv ℝ ((ray.maps t).symm : Space → Space)) x‖ ≤
      (Real.toNNReal (H*weight 2 A r):ℝ)
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv (n := 1),
      Real.coe_toNNReal _ (show 0 ≤ H*weight 2 A r from by unfold weight; positivity)]
    exact (maps 2 (by decide) t x).2
  refine ⟨fun t => ⟨((originalLip t).1).weaken (Real.toNNReal_mono pay.1),
    ((originalLip t).2).weaken (Real.toNNReal_mono pay.1)⟩,
    fun t x => ((ray.distortion t x).2).trans (by
      simpa only [J,Real.coe_toNNReal _ (Real.exp_pos U).le] using pay.1), ?_⟩
  exact fun t => by
    have hJac (x : Space) : inverseFlowJacobian X (t,x) =
        fderiv ℝ ((ray.maps t).symm : Space → Space) (ray.maps t x) :=
      inverseFlowJacobian_eq_fderiv_symm ray.maps t x
        ((slices t).1.differentiable (by simp)) ((slices t).2.differentiable (by simp))
    have hPrice : Real.toNNReal (H*weight 2 A r)*Real.toNNReal K ≤ J := by
      apply NNReal.coe_le_coe.mp
      simpa only [NNReal.coe_mul,J,Real.coe_toNNReal _ (Real.exp_pos U).le,
        Real.coe_toNNReal K (zero_le_one.trans hK),
        Real.coe_toNNReal _ (show 0 ≤ H*weight 2 A r from by unfold weight; positivity)] using pay.2
    simpa only [hJac,Function.comp_def] using
      ((inverseLip t).comp (originalLip t).1).weaken hPrice

end ChaplyginBlowup.Seed
