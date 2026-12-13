import ChaplyginBlowup.ProfileLagrangianFlowDifferentials
import ChaplyginBlowup.SoundNewtonRemainder
import ChaplyginBlowup.VectorPotential

/-! The Chaplygin equations in the labels of the actual particle flow.
The label rates use one spatial differential and the actual inverse
Jacobian, also at the one-sided endpoints of the closed slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic VectorPotential

set_option maxHeartbeats 17500000 in
theorem profile_lagrangianSoundRates {T : ℝ} (hT : 0 < T) (X Y v : SpaceTime → Space) (c : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, Y (t,X (t,x)) = x) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    EqOn (soundResidual v c) 0 (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) →
    let V := v ∘ flowLift X
    let C := c ∘ flowLift X
    let G := velocityJacobian Y ∘ flowLift X
    let DV := velocityJacobian V
    let DC (z : SpaceTime) := fderiv ℝ (fun y => C (z.1,y)) z.2
    let Grad := (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ContDiffOn ℝ ∞ C S ∧
    ∀ (t : I) x,
      HasDerivWithinAt (fun s => V (s,x)) (C (t,x) • Grad ((DC (t,x)).comp (G (t,x)))) I (t:ℝ) ∧
      HasDerivWithinAt (fun s => C (s,x)) (C (t,x)*coordinateTrace (DV (t,x)*G (t,x))) I (t:ℝ) := by
  intro I S hX hY hv hc hPath hYX hXY hEq V C G DV DC Grad
  let S₀ := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hS₀ : IsOpen S₀ := isOpen_Ioo.prod isOpen_univ
  have hIncl : S₀ ⊆ S := prod_mono Ioo_subset_Icc_self (fun _ h => h)
  have hCl : S ⊆ closure S₀ := by
    have he : closure S₀ = S := by
      change closure (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) = Icc 0 T ×ˢ univ
      rw [closure_prod_eq,closure_Ioo hT.ne,closure_univ]
    rw [he]
  have hLift : ContDiffOn ℝ ∞ (flowLift X) S := contDiff_fst.contDiffOn.prodMk hX
  have hMap : MapsTo (flowLift X) S S := fun _ hz => ⟨hz.1,mem_univ _⟩
  obtain ⟨hV,_,hG,hRates⟩ := profile_lagrangianFlowDifferentials hT X Y v hX hY hv hPath hYX hXY
  have hC : ContDiffOn ℝ ∞ C S := hc.comp hLift hMap
  have hDV : ContDiffOn ℝ ∞ DV S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hV 0).1
  have hDC : ContDiffOn ℝ ∞ DC S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hC 0).1
  let rv (z : SpaceTime) := C z • Grad ((DC z).comp (G z))
  let rc (z : SpaceTime) := C z*coordinateTrace (DV z*G z)
  have hGrad : ContDiffOn ℝ ∞ (fun z => Grad ((DC z).comp (G z))) S :=
    Grad.contDiff.comp_contDiffOn (hDC.clm_comp hG)
  have hrv : ContDiffOn ℝ ∞ rv S := hC.smul hGrad
  have hrc : ContDiffOn ℝ ∞ rc S := hC.mul (coordinateTrace.contDiff.comp_contDiffOn (hDV.mul hG))
  let Vt (z : SpaceTime) := derivWithin (fun s => V (s,z.2)) I z.1
  let Ct (z : SpaceTime) := derivWithin (fun s => C (s,z.2)) I z.1
  have hVt : ContDiffOn ℝ ∞ Vt S := by
    simpa only [Vt,iteratedDerivWithin_succ',iteratedDerivWithin_zero] using
      profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hV 1
  have hCt : ContDiffOn ℝ ∞ Ct S := by
    simpa only [Ct,iteratedDerivWithin_succ',iteratedDerivWithin_zero] using
      profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hC 1
  have hOpen : EqOn (fun z => (Vt z,Ct z)) (fun z => (rv z,rc z)) S₀ := by
    rintro ⟨t,x⟩ hz
    let t' : I := ⟨t,Ioo_subset_Icc_self hz.1⟩
    let z := flowLift X (t,x)
    have hz₀ : z ∈ S₀ := ⟨hz.1,mem_univ _⟩
    have hvd := ((hv.mono hIncl).contDiffAt (hS₀.mem_nhds hz₀)).differentiableAt (by simp)
    have hcd := ((hc.mono hIncl).contDiffAt (hS₀.mem_nhds hz₀)).differentiableAt (by simp)
    have hL : HasDerivWithinAt (fun s => flowLift X (s,x)) (1,v z) I t :=
      (hasDerivAt_id t).hasDerivWithinAt.prodMk (hPath t' x)
    have hvT : Vt (t,x) = materialDerivative v v z :=
      (hvd.hasFDerivAt.comp_hasDerivWithinAt t hL).derivWithin (uniqueDiffOn_Icc hT t t'.property)
    have hcT : Ct (t,x) = materialDerivative v c z :=
      (hcd.hasFDerivAt.comp_hasDerivWithinAt t hL).derivWithin (uniqueDiffOn_Icc hT t t'.property)
    have hp := hEq hz₀
    have hpv : materialDerivative v v z = c z • spatialGradient c z := eq_of_sub_eq_zero (congrArg Prod.fst hp)
    have hpc : materialDerivative v c z = c z*spatialDivergence v z := eq_of_sub_eq_zero (congrArg Prod.snd hp)
    have hXs : ContDiff ℝ ∞ (fun y => X (t,y)) := contDiffOn_univ.mp
      (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t'.property,mem_univ _⟩))
    have hcs := hcd.hasFDerivAt.comp (X (t,x)) (hasFDerivAt_prodMk_right t (X (t,x)))
    have hCX := (show HasFDerivAt (fun y => c (t,y)) _ (X (t,x)) from hcs).comp x
      (((hXs.differentiable (by simp)) x).hasFDerivAt)
    have hm : (DC (t,x)).comp (G (t,x)) = fderiv ℝ (fun y => c (t,y)) (X (t,x)) := by
      have hVal : DC (t,x) = (fderiv ℝ (fun y => c (t,y)) (X (t,x))).comp (velocityJacobian X (t,x)) := by
        have he : fderiv ℝ (fun y => c (t,y)) (X (t,x)) = (fderiv ℝ c z).comp (inr ℝ ℝ Space) :=
          hcs.fderiv
        rw [he]
        exact hCX.fderiv
      rw [hVal,comp_assoc]
      change (fderiv ℝ (fun y => c (t,y)) (X (t,x))).comp (velocityJacobian X (t,x)*(G (t,x))) = _
      rw [(hRates t' x).1]
      rfl
    have hGradEq : spatialGradient c z = Grad ((DC (t,x)).comp (G (t,x))) := by
      rw [hm]
      exact spatialGradient_slice hcd
    have hDiv : spatialDivergence v z = coordinateTrace (DV (t,x)*G (t,x)) := by
      rw [← (hRates t' x).2.2.1]
      rfl
    exact Prod.ext (hvT.trans (hpv.trans (congrArg (c z • ·) hGradEq)))
      (hcT.trans (hpc.trans (congrArg (c z * ·) hDiv)))
  have hClosed := EqOn.of_subset_closure hOpen (hVt.prodMk hCt).continuousOn
    (hrv.prodMk hrc).continuousOn hIncl hCl
  refine ⟨hC,fun t x => ?_⟩
  have hVs : ContDiffOn ℝ ∞ (fun s => V (s,x)) I :=
    hV.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => ⟨hs,mem_univ _⟩)
  have hCs : ContDiffOn ℝ ∞ (fun s => C (s,x)) I :=
    hC.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => ⟨hs,mem_univ _⟩)
  have hId := hClosed (x := ((t:ℝ),x)) ⟨t.property,mem_univ _⟩
  exact ⟨(((hVs.differentiableOn (by simp)) t t.property).hasDerivWithinAt).congr_deriv (congrArg Prod.fst hId),
    (((hCs.differentiableOn (by simp)) t t.property).hasDerivWithinAt).congr_deriv (congrArg Prod.snd hId)⟩

end ChaplyginBlowup.Ray
