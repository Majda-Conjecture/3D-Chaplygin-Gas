import ChaplyginBlowup.ProfileEulerianTimePullback
import ChaplyginBlowup.ProfileEulerianTimeRate
import ChaplyginBlowup.ProfileLagrangianFlowDifferentials

/-! Express the time jets of the actual forward-label pullback in
physical coordinates. The transport term contains the old velocity
and preserves the angle, including at the closed time faces. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic

set_option maxHeartbeats 3400000 in
theorem profile_lagrangianTimeJet_pullback_recurrence {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T)
    (X Y v : SpaceTime → Space) (F : ℝ × (Space × ℝ) → E) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := I ×ˢ (univ : Set (Space × ℝ))
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ F Ω →
    (∀ (t : I) y, HasDerivWithinAt (fun r => X (r,y)) (v (t,X (t,y))) I (t:ℝ)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    let G (z : ℝ × (Space × ℝ)) := F (z.1,(X (z.1,z.2.1),z.2.2))
    let L (j : ℕ) (z : ℝ × (Space × ℝ)) :=
      iteratedDerivWithin j (fun r => G (r,(Y (z.1,z.2.1),z.2.2))) I z.1
    EqOn (L 0) F Ω ∧ (∀ j, ContDiffOn ℝ ∞ (L j) Ω) ∧
      ∀ j, EqOn (L (j+1)) (fun z => derivWithin (fun r => L j (r,z.2)) I z.1 +
        fderiv ℝ (fun p => L j (z.1,p)) z.2 (v (z.1,z.2.1),0)) Ω := by
  intro I S Ω hX hY hv hF hPath hYX hXY G L
  let u (z : ℝ × (Space × ℝ)) := z.2.1
  have hu : ContDiffOn ℝ ∞ u Ω := (contDiff_fst.comp contDiff_snd).contDiffOn
  have hRate (t : I) (y : Space) (θ : ℝ) : HasDerivWithinAt (fun r => u (r,(y,θ))) 0 I (t:ℝ) :=
    hasDerivWithinAt_const _ _ _
  have hTime := (profile_timeRates_of_inverseFlow hT X Y v u 0 hu hY hPath hYX hXY hRate).2.1
  let w (z : SpaceTime) := -(velocityJacobian Y (z.1,X z) (v (z.1,X z)))
  have hYPath (t : I) (x : Space) : HasDerivWithinAt (fun r => Y (r,x)) (w (t,Y (t,x))) I (t:ℝ) := by
    have h := hTime t x 0
    change HasDerivWithinAt (fun r => Y (r,x))
      (0-fderiv ℝ (fun p : Space × ℝ => Y (t,p.1)) (x,0) (v (t,x),0)) I (t:ℝ) at h
    have hSlice : ContDiff ℝ ∞ (fun x => Y (t,x)) := contDiffOn_univ.mp
      (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
    have hDiff : HasFDerivAt (fun y : Space => Y (t,y)) (velocityJacobian Y (t,x)) x :=
      ((hSlice.differentiable (by simp)) x).hasFDerivAt
    have hFst : HasFDerivAt (Prod.fst : Space × ℝ → Space) (ContinuousLinearMap.fst ℝ Space ℝ) (x,0) :=
      hasFDerivAt_fst
    have hD : HasFDerivAt (fun p : Space × ℝ => Y (t,p.1))
        ((velocityJacobian Y (t,x)).comp (ContinuousLinearMap.fst ℝ Space ℝ)) (x,0) := by
      have h := HasFDerivAt.comp (x,(0:ℝ)) (show HasFDerivAt (fun y : Space => Y (t,y))
        (velocityJacobian Y (t,x)) ((Prod.fst (x,(0:ℝ)))) from hDiff) hFst
      exact h
    rw [hD.fderiv,comp_apply,zero_sub] at h
    change HasDerivWithinAt (fun r => Y (r,x))
      (-(velocityJacobian Y (t,X (t,Y (t,x))) (v (t,X (t,Y (t,x)))))) I (t:ℝ)
    rw [hXY t x]
    exact h
  obtain ⟨hZero,hSmooth,hStep⟩ := profile_eulerianTimeJet_pullback_recurrence hT
    Y X w F hF hY hX hYPath hXY hYX
  refine ⟨hZero,hSmooth,?_⟩
  have hGeom := (profile_lagrangianFlowDifferentials hT X Y v hX hY hv hPath hYX hXY).2.2.2
  have hA (t : I) (x : Space) : velocityJacobian X (t,Y (t,x)) (w (t,Y (t,x))) = -v (t,x) := by
    have he := (hGeom t (Y (t,x))).1
    change velocityJacobian X (t,Y (t,x))*velocityJacobian Y (t,X (t,Y (t,x))) = 1 at he
    rw [hXY t x] at he
    have happ := congrArg (fun B : Space →L[ℝ] Space => B (v (t,x))) he
    change velocityJacobian X (t,Y (t,x)) (velocityJacobian Y (t,x) (v (t,x))) = v (t,x) at happ
    dsimp only [w]
    rw [hXY t x,map_neg,happ]
  intro j z hz
  let t : I := ⟨z.1,hz.1⟩
  have he := hStep j t z.2.1 z.2.2
  change L (j+1) z = derivWithin (fun r => L j (r,z.2)) I z.1 -
    fderiv ℝ (fun p => L j (z.1,p)) z.2 (velocityJacobian X (t,Y (t,z.2.1)) (w (t,Y (t,z.2.1))),0) at he
  change L (j+1) z = _
  rw [he,hA,show ((-v (z.1,z.2.1),0):Space × ℝ) = -((v (z.1,z.2.1),0):Space × ℝ) by simp,map_neg,sub_neg_eq_add]

end ChaplyginBlowup.Ray
