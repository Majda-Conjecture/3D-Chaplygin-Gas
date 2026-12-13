import ChaplyginBlowup.ClosedSlabFlowRates
import ChaplyginBlowup.ClosedSlabSpatialPath

/-! Spatial multiplication by the actual flow differential, its inverse, and
the mass coefficients. The time derivatives are the closed-slab path
derivatives from the particle and linearised particle equations. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem exists_flowSpatialFamily_of_closedPaths {T : ℝ} (hT : 0 ≤ T)
    {X v : SpaceTime → Space}
    (hX : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hV : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hPath : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt
      (fun s => X (s,x)) (v (t,X (t,x))) (Icc 0 T) (t:ℝ))
    (hJac : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => velocityJacobian X (s,x))
      (velocityJacobian v (flowLift X (t,x))*velocityJacobian X (t,x)) (Icc 0 T) (t:ℝ))
    (hGrad : ∀ (t : Icc (0:ℝ) T) x, HasFDerivWithinAt (velocityJacobian v)
      (fderiv ℝ (velocityJacobian v) (t,x)) (Icc 0 T ×ˢ (univ : Set Space)) (t,x))
    (hUnit : ∀ (t : Icc (0:ℝ) T) x, IsUnit (velocityJacobian X (t,x)))
    {M : ℝ≥0} (hM : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ M)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hfwd : ∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian X (t,x)‖ ≤ K)
    (hinv : ∀ (t : Icc (0:ℝ) T) x, ‖inverseFlowJacobian X (t,x)‖ ≤ K)
    (hA : ∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian v (t,x)‖ ≤ L)
    (hDx : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞
      (fun x => materialDerivative v (velocityJacobian v) (t,x)))
    (hD : HasContinuousBoundedSpatialDerivativesTo 1
      (fun (t : Icc (0:ℝ) T) x => materialDerivative v (velocityJacobian v) (t,x))) :
    Nonempty (FlowSpatialFamily T X v) := by
  letI : ContinuousMul (Space →ᵇ (Space →L[ℝ] Space)) :=
    @NonUnitalSeminormedRing.toContinuousMul _ BoundedContinuousFunction.instNonUnitalSeminormedRing
  let I := Icc (0:ℝ) T
  let A := velocityJacobian v ∘ flowLift X
  let D := materialDerivative v (velocityJacobian v) ∘ flowLift X
  let F := velocityJacobian X
  let N := inverseFlowJacobian X
  let Xm (t : I) : C(Space,Space) := ⟨fun x => X (t,x),(hX t).continuous⟩
  obtain ⟨Dr,hDr,hDrRep⟩ := exists_boundedSpatialPullback_of_firstWords _ hDx hD Xm
    (particleFlow_timeLipschitz_of_closedPaths hPath hM)
  obtain ⟨k,hk⟩ := (isCompact_range hDr.norm).bddAbove
  have dBound (t : I) : ‖Dr t‖ ≤ max k 0 := (hk ⟨t,rfl⟩).trans (le_max_left _ _)
  have drep (t : I) (x : Space) : Dr t x = D (t,x) := hDrRep t x
  have hdA (t : I) (x : Space) : HasDerivWithinAt (fun s => A (s,x)) (D (t,x)) I (t:ℝ) := by
    have h := (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hPath t x)
    have hLift : HasDerivWithinAt (fun s => flowLift X (s,x)) (1,v (t,X (t,x))) I (t:ℝ) := h
    have hMap : MapsTo (fun s => flowLift X (s,x)) I (I ×ˢ (univ : Set Space)) :=
      fun s hs => ⟨hs,mem_univ (X (s,x))⟩
    exact (hGrad t (X (t,x))).comp_hasDerivWithinAt (t:ℝ) hLift hMap
  have Ab (t : I) (x : Space) : ‖A (t,x)‖ ≤ L := hA t (X (t,x))
  have Ac (t : I) : Continuous (fun x => A (t,x)) :=
    ((hV t).fderiv_right (m := ∞) (by simp)).continuous.comp (hX t).continuous
  obtain ⟨Ar,hAr,ar⟩ := exists_boundedSpatialPath_of_within_timeBound A D (le_max_right k 0)
    Ac Ab hdA (fun t x => by rw [← drep t x]; exact ((Dr t).norm_coe_le_norm x).trans (dBound t))
  have Fc (t : I) : Continuous (fun x => F (t,x)) :=
    ((hX t).fderiv_right (m := ∞) (by simp)).continuous
  have hdF (t : I) (x : Space) : HasDerivWithinAt (fun s => F (s,x)) (A (t,x)*F (t,x)) I (t:ℝ) := hJac t x
  obtain ⟨Fr,hFr,fr⟩ := exists_boundedSpatialPath_of_within_timeBound F (fun z => A z*F z) (mul_nonneg hL hK)
    Fc hfwd hdF (fun t x => (norm_mul_le _ _).trans
      (mul_le_mul (Ab t x) (hfwd t x) (norm_nonneg (F (t,x))) hL))
  have Nc (t : I) : Continuous (fun x => N (t,x)) := by
    apply continuous_iff_continuousAt.2
    intro x
    have hd : ContinuousAt (Ring.inverse : (Space →L[ℝ] Space) → (Space →L[ℝ] Space)) (F (t,x)) :=
      (differentiableAt_inverse (𝕜 := ℝ) (hUnit t x)).continuousAt
    have hf : ContinuousAt (fun y : Space => F (t,y)) x := (Fc t).continuousAt
    change ContinuousAt (Ring.inverse ∘ fun y : Space => F (t,y)) x
    exact Filter.Tendsto.comp hd hf
  have hdN (t : I) (x : Space) : HasDerivWithinAt (fun s => N (s,x)) (-(N (t,x)*A (t,x))) I (t:ℝ) :=
    inverseFlowJacobian_hasDerivWithinAt_of_jacobian (hJac t x) (hUnit t x)
  obtain ⟨Nr,hNr,nr⟩ := exists_boundedSpatialPath_of_within_timeBound N (fun z => -(N z*A z)) (mul_nonneg hK hL)
    Nc hinv hdN (fun t x => by
      rw [norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul (hinv t x) (Ab t x) (norm_nonneg (A (t,x))) hK))
  let lift (B : I → Space →ᵇ (Space →L[ℝ] Space)) (t : ℝ) :=
    boundedSpatialMultiplier (B (projIcc 0 T hT t))
  have lc {B : I → Space →ᵇ (Space →L[ℝ] Space)} (h : Continuous B) : ContinuousOn (lift B) (Icc 0 T) :=
    (boundedSpatialMultiplier.continuous.comp (h.comp continuous_projIcc)).continuousOn
  have ld {g : SpaceTime → Space →L[ℝ] Space} (B E : I → Space →ᵇ (Space →L[ℝ] Space))
      (hcB : Continuous B) (hE : Continuous E) (hB : ∀ t x, B t x = g (t,x))
      (hd : ∀ t : I, ∀ x, HasDerivWithinAt (fun s => g (s,x)) (E t x) (Icc 0 T) (t:ℝ))
      (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (lift B) (lift E t) t := by
    have h := boundedSpatialMultiplier.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boundedSpatialPath_of_within hT g B E hcB hE hB hd ht)
    simpa only [Function.comp_def,lift,projIcc_of_mem hT (Ioo_subset_Icc_self ht)] using h
  have rep {g : SpaceTime → Space →L[ℝ] Space} (B : I → Space →ᵇ (Space →L[ℝ] Space))
      (h : ∀ t x, B t x = g (t,x)) (t : ℝ) (ht : t ∈ Icc 0 T) (u : SpatialL2) :
      ∀ᵐ x ∂(volume : Measure Space), lift B t u x = g (t,x) (u x) := by
    simpa only [lift,projIcc_of_mem hT ht,h] using boundedSpatialMultiplier_ae (B ⟨t,ht⟩) u
  refine ⟨⟨lift Fr,lift Nr,lift Ar,lift Dr,lc hFr,lc hNr,lc hAr,lc hDr,?_,?_,?_,?_,?_,
    rep Fr fr,rep Nr nr,rep Ar ar,rep Dr drep⟩⟩
  · exact ld Ar Dr hAr hDr ar (fun t x => by rw [drep]; exact hdA t x)
  · intro t ht
    have h := ld Fr (fun t => Ar t*Fr t) hFr (hAr.mul hFr) fr
      (fun t x => by simpa only [BoundedContinuousFunction.mul_apply,ar,fr] using hdF t x) t ht
    simpa only [lift,boundedSpatialMultiplier_mul] using h
  · intro t ht
    have h := ld Nr (fun t => -(Nr t*Ar t)) hNr (hNr.mul hAr).neg nr
      (fun t x => by simpa only [BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.neg_apply,nr,ar] using hdN t x) t ht
    apply h.congr_deriv
    let s := projIcc 0 T hT t
    change boundedSpatialMultiplier (-(Nr s*Ar s)) =
      -(boundedSpatialMultiplier (Nr s)*boundedSpatialMultiplier (Ar s))
    exact (boundedSpatialMultiplier.map_neg (Nr s*Ar s)).trans
      (congrArg Neg.neg (boundedSpatialMultiplier_mul (Nr s) (Ar s)))
  · intro t ht
    let s : I := ⟨t,ht⟩
    have hi : Nr s*Fr s = 1 := by
      apply BoundedContinuousFunction.ext
      intro x
      change Nr s x*Fr s x = 1
      rw [nr,fr]
      exact Ring.inverse_mul_cancel _ (hUnit s x)
    simpa only [lift,projIcc_of_mem hT ht,s,← boundedSpatialMultiplier_mul,hi,boundedSpatialMultiplier_one]
  · intro t ht
    let s : I := ⟨t,ht⟩
    have hi : Fr s*Nr s = 1 := by
      apply BoundedContinuousFunction.ext
      intro x
      change Fr s x*Nr s x = 1
      rw [nr,fr]
      exact Ring.mul_inverse_cancel _ (hUnit s x)
    simpa only [lift,projIcc_of_mem hT ht,s,← boundedSpatialMultiplier_mul,hi,boundedSpatialMultiplier_one]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
theorem exists_massSpatialFamily_of_closedPaths {T : ℝ} (hT : 0 ≤ T)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hV : ∀ t : Icc (0:ℝ) T, Differentiable ℝ (fun x => v (t,x)))
    (hPath : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x))
      (v (t,X (t,x))) (Icc 0 T) (t:ℝ))
    (hJac : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => velocityJacobian X (s,x))
      (velocityJacobian v (flowLift X (t,x))*velocityJacobian X (t,x)) (Icc 0 T) (t:ℝ))
    (hρ : ∀ (t : Icc (0:ℝ) T) x, HasFDerivWithinAt ρ (fderiv ℝ ρ (t,x))
      (Icc 0 T ×ˢ (univ : Set Space)) (t,x))
    (hρpos : ∀ (t : Icc (0:ℝ) T) x, 0 < ρ (t,x)) {m : ℝ} (hm : 0 < m)
    (hLower : ∀ (t : Icc (0:ℝ) T) x, m ≤ lagrangianMass X ρ (t,x))
    {L : ℝ≥0} (hL : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ L)
    (hγx : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => relativeMassResidual ρ v (t,x)))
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
  let Xm (t : I) : C(Space,Space) := ⟨fun x => X (t,x),(hX t).continuous⟩
  obtain ⟨P,hP,hP₀⟩ := exists_boundedSpatialPullback_of_firstWords (fun (t : I) x => K (γ (t,x)))
    (fun t => K.contDiff.comp (hγx t)) (hγ.map K hγx) Xm (particleFlow_timeLipschitz_of_closedPaths hPath hL)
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
  have hw (t : I) (x : Space) : 0 < lagrangianMass X ρ (t,x) := hm.trans_le (hLower t x)
  have hCs (t : I) : Continuous (fun x => C (t,x)) := by
    have hR (x : Space) : HasFDerivAt (fun y : Space => ρ (t,y))
        ((fderiv ℝ ρ (t,x)).comp (inr ℝ ℝ Space)) x := by
      have hD := hasFDerivAt_prodMk_right (𝕜 := ℝ) (t:ℝ) x
      exact (hρ t x).comp_hasFDerivAt x hD
        (Eventually.of_forall (fun y => ⟨t.property,mem_univ y⟩))
    have hρc : Continuous (fun x => ρ (t,x)) :=
      continuous_iff_continuousAt.2 fun x => (hR x).continuousAt
    have hvx := (hX t).differentiable (by simp)
    have hF : Continuous (fun x => velocityJacobian X (t,x)) :=
      ((hX t).fderiv_right (m := ∞) (by simp)).continuous
    have hJ : Continuous (fun x => Piola.jacobian (fun y => X (t,y)) x) := by
      apply continuous_matrix
      intro i j
      have h := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
        (hF.clm_apply (continuous_const : Continuous (fun _ : Space => axis j)))
      apply h.congr
      intro x
      rw [Piola.jacobian_eq_matrix (hvx x)]
      simp [velocityJacobian, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,axis]
    have hW : Continuous (fun x => lagrangianMass X ρ (t,x)) :=
      (hρc.comp (hX t).continuous).mul hJ.matrix_det
    exact ((Real.continuous_sqrt.comp hW).inv₀ fun x => (Real.sqrt_pos.mpr (hw t x)).ne').smul continuous_const
  have hd (t : I) (x : Space) :
      HasDerivWithinAt (fun s => C (s,x)) (-(H (t,x)*C (t,x))) I (t:ℝ) := by
    have hW := lagrangianMass_hasDerivWithinAt_of_flowRates t.property
      (fun s hs => (hX ⟨s,hs⟩).differentiable (by simp) x) (hV t (X (t,x)))
      (hPath t x) (hJac t x) (hρ t (X (t,x))) (hρpos t (X (t,x))).ne'
    have h := (inverseSqrtMass_hasDerivWithinAt_of_massRate hW (hw t x)).smul_const
      (1 : Space →L[ℝ] Space)
    apply h.congr_deriv
    apply ContinuousLinearMap.ext
    intro u
    simp only [H,C,halfMassResidualCoefficient,massNormalisationCoefficient,mul_apply_eq_comp,
      smul_apply,one_apply_eq_self,neg_apply,neg_mul,neg_smul,smul_smul,γ]
  obtain ⟨R,hR,hr⟩ := exists_boundedSpatialPath_of_within_timeBound C (fun z => -(H z*C z))
    (mul_nonneg (hB) hn)
    hCs hC hd (fun t x => by
      rw [norm_neg,← hp t x]
      exact (norm_mul_le _ _).trans (mul_le_mul (((P t).norm_coe_le_norm x).trans (hPB t))
        (hC t x) (norm_nonneg _) (hB)))
  let D (t : I) := -(P t*R t)
  have hD : Continuous D := (hP.mul hR).neg
  have hDer (t : ℝ) (ht : t ∈ Ioo 0 T) := hasDerivAt_boundedSpatialPath_of_within hT C R D hR hD hr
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
