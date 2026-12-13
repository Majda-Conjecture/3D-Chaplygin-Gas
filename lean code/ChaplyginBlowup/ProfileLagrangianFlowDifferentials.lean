import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.ClosedSlabFlowRates

/-! The original forward and inverse spatial differentials satisfy their
label equations with the same pulled-back velocity. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic

set_option maxHeartbeats 16500000 in
theorem profile_lagrangianFlowDifferentials {T : ℝ} (hT : 0 < T) (X Y v : SpaceTime → Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, Y (t,X (t,x)) = x) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    let V := v ∘ flowLift X
    let F := velocityJacobian X
    let G := velocityJacobian Y ∘ flowLift X
    let DV := velocityJacobian V
    ContDiffOn ℝ ∞ V S ∧ ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ G S ∧
    ∀ (t : I) x,
      F (t,x)*G (t,x) = 1 ∧ G (t,x)*F (t,x) = 1 ∧
      velocityJacobian v (flowLift X (t,x)) = DV (t,x)*G (t,x) ∧
      HasDerivWithinAt (fun s => F (s,x)) (DV (t,x)) I (t:ℝ) ∧
      HasDerivWithinAt (fun s => G (s,x)) (-(G (t,x)*DV (t,x)*G (t,x))) I (t:ℝ) := by
  intro I S hX hY hv hPath hYX hXY V F G DV
  have hLift : ContDiffOn ℝ ∞ (flowLift X) S := contDiff_fst.contDiffOn.prodMk hX
  have hMap : MapsTo (flowLift X) S S := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hV : ContDiffOn ℝ ∞ V S := hv.comp hLift hMap
  have hF : ContDiffOn ℝ ∞ F S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hX 0).1
  have hG : ContDiffOn ℝ ∞ G S :=
    (profile_timeJet_spatialSliceDerivative hT isOpen_univ hY 0).1.comp hLift hMap
  have hxSlice (t : I) : ContDiff ℝ ∞ (fun x => X (t,x)) := contDiffOn_univ.mp
    (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hySlice (t : I) : ContDiff ℝ ∞ (fun x => Y (t,x)) := contDiffOn_univ.mp
    (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hInv (t : I) (x : Space) : F (t,x)*G (t,x) = 1 ∧ G (t,x)*F (t,x) = 1 := by
    have hx := (hxSlice t).differentiable (by simp)
    have hy := (hySlice t).differentiable (by simp)
    have hGF := (hy (X (t,x))).hasFDerivAt.comp x (hx x).hasFDerivAt
    rw [show (fun y : Space => Y (t,y)) ∘ (fun y => X (t,y)) = id from funext (hYX t)] at hGF
    have hFG := (hx (Y (t,X (t,x)))).hasFDerivAt.comp (X (t,x)) (hy (X (t,x))).hasFDerivAt
    rw [show (fun y : Space => X (t,y)) ∘ (fun y => Y (t,y)) = id from funext (hXY t)] at hFG
    have he : F (t,Y (t,X (t,x)))*G (t,x) = 1 := hFG.unique (hasFDerivAt_id _)
    rw [hYX t x] at he
    exact ⟨he,hGF.unique (hasFDerivAt_id _)⟩
  have hVel (t : I) (x : Space) : DV (t,x) = velocityJacobian v (flowLift X (t,x))*F (t,x) := by
    have hvSlice : ContDiff ℝ ∞ (fun y => v (t,y)) := contDiffOn_univ.mp
      (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
    exact (((hvSlice.differentiable (by simp)) (X (t,x))).hasFDerivAt.comp x
      (((hxSlice t).differentiable (by simp)) x).hasFDerivAt).fderiv
  have hRing (t : I) (x : Space) : inverseFlowJacobian X (t,x) = G (t,x) := by
    obtain ⟨hFG,hGF⟩ := hInv t x
    have hUnit : IsUnit (F (t,x)) := ⟨⟨F (t,x),G (t,x),hFG,hGF⟩,rfl⟩
    change Ring.inverse (F (t,x)) = G (t,x)
    calc
      _ = Ring.inverse (F (t,x))*(F (t,x)*G (t,x)) := by rw [hFG,mul_one]
      _ = _ := Ring.inverse_mul_cancel_left _ _ hUnit
  refine ⟨hV,hF,hG,fun t x => ?_⟩
  obtain ⟨hFG,hGF⟩ := hInv t x
  have hM : velocityJacobian v (flowLift X (t,x)) = DV (t,x)*G (t,x) := by
    rw [hVel t x,mul_assoc,hFG,mul_one]
  have hFs : ContDiffOn ℝ ∞ (fun s => F (s,x)) I :=
    hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => ⟨hs,mem_univ _⟩)
  have hTime (y : Space) : derivWithin (fun s => X (s,y)) I t = V (t,y) :=
    (hPath t y).derivWithin (uniqueDiffOn_Icc hT t t.property)
  have hc := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hX 1).2
    (x := (t,x)) ⟨t.property,mem_univ _⟩
  have hCF : derivWithin (fun s => F (s,x)) I t = DV (t,x) := by
    simp only [iteratedDerivWithin_succ',iteratedDerivWithin_zero] at hc
    change derivWithin (fun s => F (s,x)) I t = fderiv ℝ (fun y => derivWithin (fun s => X (s,y)) I t) x at hc
    rw [funext hTime] at hc
    exact hc
  have hFt : HasDerivWithinAt (fun s => F (s,x)) (DV (t,x)) I (t:ℝ) := by
    rw [← hCF]
    exact ((hFs.differentiableOn (by simp)) t t.property).hasDerivWithinAt
  have hUnit : IsUnit (F (t,x)) := ⟨⟨F (t,x),G (t,x),hFG,hGF⟩,rfl⟩
  have hd := inverseFlowJacobian_hasDerivWithinAt_of_jacobian (hVel t x ▸ hFt) hUnit
  have hEqG : EqOn (fun s => G (s,x)) (fun s => inverseFlowJacobian X (s,x)) I :=
    fun s hs => (hRing ⟨s,hs⟩ x).symm
  have hd' := hd.congr_of_mem hEqG t.property
  rw [hRing t x,hM,← mul_assoc] at hd'
  exact ⟨hFG,hGF,hM,hFt,hd'⟩

end ChaplyginBlowup.Ray
