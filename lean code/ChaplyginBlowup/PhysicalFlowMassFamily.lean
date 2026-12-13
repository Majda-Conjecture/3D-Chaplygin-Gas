import ChaplyginBlowup.PhysicalFlowCoefficientPath

/-! The moving mass multiplier is built from the actual relative mass residual
and the mass evolution of the flow. Only its first time derivative is used. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem particleFlow_timeLipschitz_of_speed {T : ℝ} {O : Set SpaceTime}
    (hO : IsOpen O) {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    {L : ℝ≥0} (hL : ∀ t : Icc (0:ℝ) T, ∀ x, ‖v (t,x)‖ ≤ L) (x : Space) :
    LipschitzWith L (fun t : Icc (0:ℝ) T => X (t,x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hD (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivAt (fun u => X (u,x)) (v (r,X (r,x))) r := by
    have ho := hSlab (show (r,x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨hr,mem_univ x⟩)
    have hd := hasDerivAt_timeSlice (z := (r,x)) ((hX.contDiffAt (hO.mem_nhds ho)).differentiableAt (by simp))
    rwa [hFlow ho] at hd
  have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => X (r,x)) (f' := fun r => v (r,X (r,x)))
    (fun r hr => (hD r hr).hasDerivWithinAt) (fun r hr => hL ⟨r,hr⟩ _) t.property s.property
  change dist (X ((s:ℝ),x)) (X ((t:ℝ),x)) ≤ (L:ℝ)*dist (s:ℝ) (t:ℝ)
  simpa only [dist_eq_norm] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
theorem exists_massSpatialFamily_of_physical_residual {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O) (hUs : Icc 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z) {m : ℝ} (hm : 0 < m)
    (hLower : ∀ t : Icc (0:ℝ) T, ∀ x, m ≤ lagrangianMass X ρ (t,x))
    {L : ℝ≥0} (hL : ∀ t : Icc (0:ℝ) T, ∀ x, ‖v (t,x)‖ ≤ L)
    (hγ : HasContinuousBoundedSpatialDerivativesTo 1
      (fun (t : Icc (0:ℝ) T) x => relativeMassResidual ρ v (t,x))) :
    Nonempty (MassSpatialFamily T X v ρ) := by
  letI : ContinuousMul (Space →ᵇ (Space →L[ℝ] Space)) :=
    @NonUnitalSeminormedRing.toContinuousMul _ BoundedContinuousFunction.instNonUnitalSeminormedRing
  let I := Icc (0:ℝ) T
  let γ := relativeMassResidual ρ v
  let C := massNormalisationCoefficient X ρ
  let H := halfMassResidualCoefficient X v ρ
  let K := (ContinuousLinearMap.id ℝ ℝ).smulRight ((2:ℝ)⁻¹ • (1 : Space →L[ℝ] Space))
  have hγs := relativeMassResidual_contDiffOn hU hρ hv (fun z hz => (hρpos z hz).ne')
  have hγx (t : I) : ContDiff ℝ ∞ (fun x => γ (t,x)) :=
    contDiffOn_univ.mp (hγs.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => hUs ⟨t.property,mem_univ x⟩))
  let Xm (t : I) : C(Space,Space) := ⟨fun x => X (t,x), (contDiffOn_univ.mp
    (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => hSlab ⟨t.property,mem_univ x⟩))).continuous⟩
  obtain ⟨P,hP,hP₀⟩ := exists_boundedSpatialPullback_of_firstWords (fun (t : I) x => K (γ (t,x)))
    (fun t => K.contDiff.comp (hγx t)) (hγ.map K hγx) Xm (particleFlow_timeLipschitz_of_speed hO hX hSlab hflow hL)
  have hp (t : I) (x : Space) : P t x = H (t,x) := by
    rw [hP₀]
    change γ (flowLift X (t,x)) • ((2:ℝ)⁻¹ • (1 : Space →L[ℝ] Space)) = _
    rw [smul_smul]
    rfl
  obtain ⟨k,hk⟩ := (isCompact_range hP.norm).bddAbove
  let B : ℝ := max k 0
  have hB : 0 ≤ B := le_max_right _ _
  have hPB (t : I) : ‖P t‖ ≤ B := (hk ⟨t,rfl⟩).trans (le_max_left _ _)
  let N := (Real.sqrt m)⁻¹
  have hn : 0 ≤ N := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hC (t : I) (x : Space) : ‖C (t,x)‖ ≤ N := by
    change ‖(Real.sqrt (lagrangianMass X ρ (t,x)))⁻¹ • (1 : Space →L[ℝ] Space)‖ ≤ N
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hid : ‖(1 : Space →L[ℝ] Space)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hid).trans
      ((inv_le_inv₀ (Real.sqrt_pos.mpr (hm.trans_le (hLower t x))) (Real.sqrt_pos.mpr hm)).2
        (Real.sqrt_le_sqrt (hLower t x)))
  have hMass : EqOn (materialDerivative v ρ) (fun y => (γ y-spatialDivergence v y)*ρ y) U :=
    fun y hy => materialDerivative_eq_of_relativeMassResidual (hρpos y hy).ne'
  have hCs : ContDiffOn ℝ ∞ C O := (inverseSqrtMass_contDiffOn hO hX hρ hmap hw).smul contDiffOn_const
  have hd (t : I) (x : Space) : HasDerivAt (fun s => C (s,x)) (-(H (t,x)*C (t,x))) (t:ℝ) := by
    have ho := hSlab (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ x⟩)
    have h := (inverseSqrtMass_hasDerivAt hO hU hX hv hρ hmap hflow hMass ho (hw _ ho)).smul_const
      (1 : Space →L[ℝ] Space)
    apply h.congr_deriv
    apply ContinuousLinearMap.ext
    intro u
    simp only [H,C,halfMassResidualCoefficient,massNormalisationCoefficient,mul_apply_eq_comp,
      smul_apply,one_apply_eq_self,neg_apply,neg_mul,neg_smul,smul_smul,γ]
  obtain ⟨R,hR,hr⟩ := exists_boundedSpatialPath_of_timeBound C (fun z => -(H z*C z))
    (mul_nonneg (hB) hn)
    (fun t => (contDiffOn_univ.mp (hCs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))).continuous) hC hd (fun t x => by
      rw [norm_neg,← hp t x]
      exact (norm_mul_le _ _).trans (mul_le_mul (((P t).norm_coe_le_norm x).trans (hPB t))
        (hC t x) (norm_nonneg _) (hB)))
  let D (t : I) := -(P t*R t)
  have hD : Continuous D := (hP.mul hR).neg
  have hDer (t : ℝ) (ht : t ∈ Ioo 0 T) := hasDerivAt_boundedSpatialPath hT C R D hR hD hr
    (fun t x => by simpa only [D,BoundedContinuousFunction.neg_apply,BoundedContinuousFunction.mul_apply,hp,hr] using hd t x) ht
  let lift (f : I → Space →ᵇ (Space →L[ℝ] Space)) (s : ℝ) :=
    boundedSpatialMultiplier (f (projIcc 0 T hT s))
  have lift_cont {f : I → Space →ᵇ (Space →L[ℝ] Space)} (h : Continuous f) : Continuous (lift f) :=
    boundedSpatialMultiplier.continuous.comp (h.comp continuous_projIcc)
  refine ⟨⟨lift R,lift P,(lift_cont hR).continuousOn,(lift_cont hP).continuousOn,?_,?_,?_⟩⟩
  · intro t ht
    have h := boundedSpatialMultiplier.hasFDerivAt.comp_hasDerivAt t (hDer t ht)
    simpa only [Function.comp_def,D,lift,projIcc_of_mem hT (Ioo_subset_Icc_self ht),map_neg,boundedSpatialMultiplier_mul] using h
  · intro t ht u
    simpa only [lift,projIcc_of_mem hT ht,hr] using boundedSpatialMultiplier_ae (R ⟨t,ht⟩) u
  · intro t ht u
    simpa only [lift,projIcc_of_mem hT ht,hp] using boundedSpatialMultiplier_ae (P ⟨t,ht⟩) u

end ChaplyginBlowup.Acoustic
