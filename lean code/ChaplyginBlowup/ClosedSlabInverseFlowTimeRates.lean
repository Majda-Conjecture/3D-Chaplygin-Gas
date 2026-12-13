import ChaplyginBlowup.ClosedSlabFlowSecondTimeRates
import ChaplyginBlowup.ClosedSobolevJacobiCurvatureBound
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema

/-! Differentiate the actual inverse position on the closed physical
slab. Both time rates use the same inverse and the velocity of its
forward path. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

private theorem spatial_fderiv_eq_closed_derivative_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {f : SpaceTime → E}
    {t : Icc (0:ℝ) T} {x : Space} {D : SpaceTime →L[ℝ] E}
    (hD : HasFDerivWithinAt f D (Icc 0 T ×ˢ (univ : Set Space)) (t,x)) (w : Space) :
    fderiv ℝ (fun y => f (t,y)) x w = D (0,w) := by
  have hg : HasFDerivWithinAt (fun y : Space => ((t:ℝ),y)) (inr ℝ ℝ Space) univ x :=
    (hasFDerivAt_prodMk_right (t:ℝ) x).hasFDerivWithinAt
  have hm : MapsTo (fun y : Space => ((t:ℝ),y)) univ (Icc 0 T ×ˢ (univ : Set Space)) :=
    fun y _ => ⟨t.property,mem_univ y⟩
  have h := hasFDerivWithinAt_univ.mp (hD.comp x hg hm)
  exact congrArg (fun F : Space →L[ℝ] E => F w) h.fderiv

set_option maxHeartbeats 17000000 in
theorem ClosedSlabFlowRegularity.inverse_position_time_rates {T : ℝ} (hT : 0 < T)
    (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) (hv : ContDiff ℝ 2 v) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let P := velocityJacobian Y
    let g (z : SpaceTime) := -(P z (v z))
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ 1 Y S → ContDiffOn ℝ 1 P S →
    (∀ t : I, Differentiable ℝ (Φ t : Space → Space)) →
    (∀ t : I, Differentiable ℝ ((Φ t).symm : Space → Space)) →
    ∀ (t : I) x,
      HasDerivWithinAt (fun s => Y (s,x)) (g (t,x)) I t ∧
      HasDerivWithinAt (fun s => g (s,x))
        (-(velocityJacobian g (t,x) (v (t,x)))-P (t,x) (directional (1,0) v (t,x))) I t := by
  intro I S X Y P g hFlow hY hP hXs hYs t x
  let a := (Φ t).symm x
  let L (s : ℝ) : SpaceTime := flowLift X (s,a)
  let J (s : ℝ) : SpaceTime := (s,x)
  let z : SpaceTime := (t,x)
  have hz : z ∈ S := ⟨t.property,mem_univ x⟩
  have hLz : L t = z := Prod.ext rfl ((Φ t).apply_symm_apply x)
  have hMapL : MapsTo L I S := fun s hs => ⟨hs,mem_univ _⟩
  have hMapJ : MapsTo J I S := fun s hs => ⟨hs,mem_univ _⟩
  have hL : HasDerivWithinAt L (1,v z) I (t:ℝ) := by
    have h := (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hFlow.path_rate t a)
    change HasDerivWithinAt L (1,v (L t)) I (t:ℝ) at h
    rwa [hLz] at h
  have hJ : HasDerivWithinAt J (1,0) I (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
  have hUl := uniqueDiffOn_Icc hT t t.property
  have split {f : SpaceTime → Space} {D : SpaceTime →L[ℝ] Space}
      (h : HasFDerivWithinAt f D S z) :
      D (1,v z) = D (1,0)+velocityJacobian f z (v z) := by
    have he := spatial_fderiv_eq_closed_derivative_apply (t := t) (x := x) h (v z)
    change fderiv ℝ (fun y => f (t,y)) x (v z) = D (0,v z) at he
    rw [show ((1,v z):SpaceTime) = (1,0)+(0,v z) by simp,map_add]
    exact congrArg (D (1,0)+·) he.symm
  have hDY := ((hY.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  let DY := fderivWithin ℝ Y S z
  have hYL : HasDerivWithinAt (Y ∘ L) (DY (1,v z)) I (t:ℝ) :=
    (show HasFDerivWithinAt Y DY S (L t) by rwa [hLz]).comp_hasDerivWithinAt (t:ℝ) hL hMapL
  have hConst : HasDerivWithinAt (Y ∘ L) 0 I (t:ℝ) :=
    (hasDerivWithinAt_const (t:ℝ) I a).congr
      (fun s _ => (Φ s).symm_apply_apply a) ((Φ t).symm_apply_apply a)
  have hZero : DY (1,v z) = 0 :=
    (hYL.derivWithin hUl).symm.trans (hConst.derivWithin hUl)
  have hYt : HasDerivWithinAt (Y ∘ J) (g z) I (t:ℝ) := by
    have h := (show HasFDerivWithinAt Y DY S (J t) from hDY).comp_hasDerivWithinAt (t:ℝ) hJ hMapJ
    have he := split hDY
    change DY (1,v z) = DY (1,0)+P z (v z) at he
    have ht : DY (1,0) = g z := by
      change DY (1,0) = -(P z (v z))
      rw [hZero] at he
      exact eq_neg_of_add_eq_zero_left he.symm
    exact h.congr_deriv ht
  refine ⟨hYt,?_⟩
  have hg : ContDiffOn ℝ 1 g S := (hP.clm_apply (hv.contDiffOn.of_le (by norm_num))).neg
  let Dg := fderivWithin ℝ g S z
  have hDg : HasFDerivWithinAt g Dg S z := ((hg.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hgL₀ : HasDerivWithinAt (g ∘ L) (Dg (1,v z)) I (t:ℝ) :=
    (show HasFDerivWithinAt g Dg S (L t) by rwa [hLz]).comp_hasDerivWithinAt (t:ℝ) hL hMapL
  let G := inverseFlowJacobian X
  have hG (s : I) : G (s,a) = P (L s) :=
    inverseFlowJacobian_eq_fderiv_symm Φ s a (hXs s) (hYs s)
  have hGt := inverseFlowJacobian_hasDerivWithinAt_of_jacobian
    (hFlow.jacobian_rate t a) (hFlow.jacobian_isUnit t a)
  have hVt := (hFlow.second_time_rates hv t a).1
  have hMat : HasDerivWithinAt (g ∘ L) (-(P z (directional (1,0) v z))) I (t:ℝ) := by
    have hProd := hGt.neg.clm_apply hVt
    have hDiff := hv.differentiable (by norm_num) z
    have hGz : G (t,a) = P z := (hG t).trans (congrArg P hLz)
    have hEq : ∀ s ∈ I, (g ∘ L) s = -(G (s,a)) (v (L s)) := by
      intro s hs
      change -(P (L s) (v (L s))) = -(G (s,a)) (v (L s))
      exact congrArg (fun M : Space →L[ℝ] Space => -(M (v (L s)))) (hG ⟨s,hs⟩).symm
    apply (hProd.congr hEq (hEq t t.property)).congr_deriv
    change (-(-(G (t,a)*velocityJacobian v (L t)))) (v (L t)) +
      (-(G (t,a))) (materialDerivative v v (L t)) = -(P z (directional (1,0) v z))
    rw [hLz,hGz,materialDerivative_eq_time_add_spatial_of_differentiableAt hDiff,
      neg_neg,neg_apply,map_add]
    change P z (velocityJacobian v z (v z)) -
      (P z (directional (1,0) v z)+P z (velocityJacobian v z (v z))) =
      -(P z (directional (1,0) v z))
    abel
  have hVal : Dg (1,v z) = -(P z (directional (1,0) v z)) :=
    (hgL₀.derivWithin hUl).symm.trans (hMat.derivWithin hUl)
  have h := (show HasFDerivWithinAt g Dg S (J t) from hDg).comp_hasDerivWithinAt (t:ℝ) hJ hMapJ
  apply h.congr_deriv
  have he := split hDg
  rw [hVal] at he
  change Dg (1,0) = -(velocityJacobian g z (v z))-P z (directional (1,0) v z)
  rw [eq_sub_of_add_eq he.symm]
  abel

end ChaplyginBlowup.Acoustic
