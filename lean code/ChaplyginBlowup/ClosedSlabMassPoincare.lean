import ChaplyginBlowup.ClosedSlabFlowRates
import ChaplyginBlowup.PhysicalJacobiCoercivityData

/-! Use the actual logarithmic oscillation of mass to preserve the coercivity
margin, including for a flow defined only on the closed slab. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal Interval Matrix RealInnerProductSpace BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational

private theorem spatial_lpNorm_top_eq_boundedContinuousNorm (f : Space →ᵇ ℝ) :
    lpNorm (f : Space → ℝ) ⊤ volume = ‖f‖ := by
  have hb : ∀ᵐ x ∂(volume : Measure Space), ‖f x‖ ≤ ‖f‖ := Eventually.of_forall f.norm_coe_le_norm
  have hm := memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖ hb
  have he : eLpNorm (f : Space → ℝ) ⊤ volume ≤ ENNReal.ofReal ‖f‖ := eLpNormEssSup_le_of_ae_bound hb
  refine le_antisymm ?_ ?_
  · simpa only [toReal_eLpNorm hm.1,ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  · let S := lpNorm (f : Space → ℝ) ⊤ volume
    apply (BoundedContinuousFunction.norm_le lpNorm_nonneg).2
    have hAe : (fun x => max ‖f x‖ S) =ᵐ[(volume : Measure Space)] fun _ => S :=
      (ae_le_lpNorm_exponent_top hm).mono fun _ hx => max_eq_right hx
    have hAll := Measure.eq_of_ae_eq hAe (f.continuous.norm.max continuous_const) continuous_const
    exact fun x => (le_max_left _ _).trans (congrFun hAll x).le

private theorem mass_eq_initial_mul_exp_of_closedRates {T : ℝ} (hT : 0 ≤ T)
    {g w : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hw : ∀ s ∈ Icc 0 T, HasDerivWithinAt w (g s*w s) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t = w 0*Real.exp (accumulatedMassResidual g t) := by
  let f (s : ℝ) := g (projIcc 0 T hT s)
  have hf : Continuous f := (continuousOn_iff_continuous_restrict.mp hg).comp continuous_projIcc
  have hfg (s : ℝ) (hs : s ∈ Icc 0 T) : f s = g s := by
    dsimp only [f]
    rw [projIcc_of_mem hT hs]
  let e (s : ℝ) := Real.exp (-(accumulatedMassResidual f s))
  have he (s : ℝ) : HasDerivAt e (-f s*e s) s := by
    have hi : HasDerivAt (accumulatedMassResidual f) (f s) s :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    simpa only [e,Pi.neg_apply,mul_comm] using hi.neg.exp
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun y => w y*e y) 0 (Icc 0 T) s := by
    have h := (hw s hs).mul ((he s).hasDerivWithinAt (s := Icc 0 T))
    rw [hfg s hs] at h
    have hCancel : g s*w s*e s+w s*(-g s*e s) = 0 := by ring
    exact hCancel ▸ h
  have hZero : w t*e t = w 0 := by
    have hl := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := (0:ℝ)) (f := fun y => w y*e y) (f' := fun _ => (0:ℝ)) hd
      (fun _ _ => by simp) (left_mem_Icc.mpr hT) ht
    rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hl
    simpa only [e,accumulatedMassResidual,intervalIntegral.integral_same,neg_zero,Real.exp_zero,mul_one] using hl
  have hInt : accumulatedMassResidual f t = accumulatedMassResidual g t := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hsi : s ∈ Icc 0 t := by simpa only [uIcc_of_le ht.1] using hs
    exact hfg s ⟨hsi.1,hsi.2.trans ht.2⟩
  calc
    w t = (w t*e t)*Real.exp (accumulatedMassResidual f t) := by
      dsimp only [e]
      rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    _ = _ := by rw [hZero,hInt]

set_option maxHeartbeats 7000000 in
theorem OrdinaryJacobiSolution.physical_mass_Poincare_of_closedRates {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ}
    {G : MassSlabL2 T ρ} (J : OrdinaryJacobiSolution X v ρ β G)
    (hStart : ∀ x, X (0,x) = x) (hρ₀ : ∀ x, 0 < ρ (0,x))
    (hC : ContinuousOn (lagrangianMass X ρ) (Icc 0 T ×ˢ (univ : Set Space)))
    {d : ℝ} (hd : 0 < d) (hlo : ∀ t ∈ Icc 0 T, ∀ x, d ≤ lagrangianMass X ρ (t,x))
    (hR : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,x))
      (relativeMassResidual ρ v (flowLift X (t,x))*lagrangianMass X ρ (t,x)) (Icc 0 T) t)
    (hΓc : ∀ x, ContinuousOn (fun t => relativeMassResidual ρ v (flowLift X (t,x))) (Icc 0 T))
    (hγ : HasContinuousBoundedSpatialDerivativesTo 0 (fun (t : Icc (0:ℝ) T) x => relativeMassResidual ρ v (t,x))) :
    let B (t : ℝ) := lpNorm (fun x => relativeMassResidual ρ v (t,x)) ⊤ (volume : Measure Space)
    let r := T/Real.pi*Real.exp ((∫ t, B t ∂timeMeasure T)/2)
    ∀ z : Graph T SpatialL2, z ∈ H10 T → ‖J.massScaling z.fst‖ ≤ r*‖J.massScaling z.snd‖ := by
  intro B r
  let I := Icc (0:ℝ) T
  obtain ⟨Γ,hΓ,hRep⟩ := hγ [] (by simp)
  have rep (t : I) : (Γ t : Space → ℝ) = fun x => relativeMassResidual ρ v (t,x) := funext (hRep t)
  have normAt (t : I) : B t = ‖Γ t‖ := by
    dsimp only [B]
    rw [← rep t]
    exact spatial_lpNorm_top_eq_boundedContinuousNorm _
  have hΓNorm : Continuous (fun t => ‖Γ t‖) := by
    simpa only [dist_zero_right] using hΓ.dist (continuous_const : Continuous (fun _ : I => (0 : Space →ᵇ ℝ)))
  have hB : ContinuousOn B I := continuousOn_iff_continuous_restrict.mpr
    (hΓNorm.congr fun t => (normAt t).symm)
  have hMajor (t : ℝ) (ht : t ∈ I) (a : Space) : |relativeMassResidual ρ v (flowLift X (t,a))| ≤ B t := by
    let i : I := ⟨t,ht⟩
    have h := (Γ i).norm_coe_le_norm (X (t,a))
    rw [← normAt i] at h
    change |relativeMassResidual ρ v (t,X (t,a))| ≤ B t
    simpa only [rep i,Real.norm_eq_abs] using h
  let Bc : C(I,ℝ) := ⟨fun t => ‖Γ t‖,hΓNorm⟩
  have uniform (t : ℝ) (ht : t ∈ I) (a : Space) :
      |relativeMassResidual ρ v (flowLift X (t,a))| ≤ ‖Bc‖ :=
    (hMajor t ht a).trans ((normAt ⟨t,ht⟩).le.trans
      (by simpa only [Bc,ContinuousMap.coe_mk,Real.norm_of_nonneg (norm_nonneg _)] using Bc.norm_coe_le_norm ⟨t,ht⟩))
  let C := (Real.sqrt d)⁻¹
  have hC₀ : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpos (t : ℝ) (ht : t ∈ I) (a : Space) : 0 < lagrangianMass X ρ (t,a) := hd.trans_le (hlo t ht a)
  have hBound (t : ℝ) (ht : t ∈ I) (a : Space) : (Real.sqrt (lagrangianMass X ρ (t,a)))⁻¹ ≤ C :=
    (inv_le_inv₀ (Real.sqrt_pos.mpr (hpos t ht a)) (Real.sqrt_pos.mpr hd)).mpr (Real.sqrt_le_sqrt (hlo t ht a))
  have h0 (a : Space) : lagrangianMass X ρ (0,a) = ρ (0,a) := by
    have hj : (Piola.jacobian (id : Space → Space) a).det = 1 := by
      rw [Piola.jacobian_eq_matrix differentiableAt_id,fderiv_id]
      change (LinearMap.toMatrix _ _ (LinearMap.id : Space →ₗ[ℝ] Space)).det = 1
      rw [LinearMap.toMatrix_id,Matrix.det_one]
    change ρ (0,X (0,a))*(Piola.jacobian (fun b => X (0,b)) a).det = ρ (0,a)
    rw [hStart a,show (fun b => X (0,b)) = id from funext hStart,hj,mul_one]
  have hFormula (t : ℝ) (ht : t ∈ I) (a : Space) : lagrangianMass X ρ (t,a) =
      ρ (0,a)*Real.exp (accumulatedMassResidual (fun s => relativeMassResidual ρ v (flowLift X (s,a))) t) := by
    rw [← h0 a]
    exact mass_eq_initial_mul_exp_of_closedRates hT.le (hΓc a) (fun s hs => hR s hs a) ht
  let L : ℝ≥0 := ⟨‖Bc‖/2*C,mul_nonneg (div_nonneg (norm_nonneg _) (by norm_num)) hC₀⟩
  have hLip (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) (a : Space) :
      |(Real.sqrt (lagrangianMass X ρ (s,a)))⁻¹-(Real.sqrt (lagrangianMass X ρ (t,a)))⁻¹|
        ≤ (L:ℝ)*dist s t := by
    let m (q : ℝ) := (Real.sqrt (lagrangianMass X ρ (q,a)))⁻¹
    let f (q : ℝ) := -(relativeMassResidual ρ v (flowLift X (q,a))/2)*m q
    have hDer (q : ℝ) (hq : q ∈ I) : HasDerivWithinAt m (f q) I q :=
      inverseSqrtMass_hasDerivWithinAt_of_massRate (hR q hq a) (hpos q hq a)
    have hCap (q : ℝ) (hq : q ∈ I) : ‖f q‖ ≤ (L:ℝ) := by
      dsimp only [f,L,NNReal.coe_mk]
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul (div_le_div_of_nonneg_right (uniform q hq a) (by norm_num))
        (hBound q hq a) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (div_nonneg (norm_nonneg _) (by norm_num))
    simpa only [m,Real.norm_eq_abs,Real.dist_eq] using
      (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hDer hCap ht hs
  obtain ⟨M,hM,hP⟩ := exists_lagrangianMass_poincare_multiplier hT hρ₀ hC hFormula
    (fun a => (hΓc a).intervalIntegrable_of_Icc hT.le) (hB.intervalIntegrable_of_Icc hT.le)
    hMajor hC₀ hBound hLip
  have hAct : ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ) := fun u =>
    by simpa only [massNormalisationCoefficient,smul_apply,one_apply_eq_self] using hM u
  have hEq := slabCoefficient_unique hAct J.massScaling_rep
  intro z hz
  simpa only [hEq,intervalIntegral.integral_of_le hT.le,r,timeMeasure] using hP z hz

end ChaplyginBlowup.Acoustic
