import ChaplyginBlowup.SeedGevreySpatialSupProducts
import ChaplyginBlowup.CylindricalJets
import ChaplyginBlowup.SeedMaterialQuotientGevrey

/-! Subtract the actual source from the recovered Eulerian time derivative.
The two remaining terms each keep both small factors. Each transport term is the product of one
velocity component and a genuine spatial derivative of the same field. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 20400000 in
theorem seedTransport_timeDerivative_sub_source {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {v : ℝ × Space → Space} {a : ℝ × Space → E} {G : Space → E} {B : ℝ × Space → E →L[ℝ] E}
    {V A C R : ℝ} (hV : 0 ≤ V) (hA : 0 ≤ A) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Λ := lsmul ℝ ℝ (E := E)
    ContDiffOn ℝ ∞ a S →
    ContDiff ℝ ∞ (fun x => v (t,x)) → ContDiff ℝ ∞ (fun x => B (t,x)) →
    (∀ x, fderivWithin ℝ a S (t,x) (1,v (t,x)) = B (t,x) (a (t,x))+G x) →
    SpatialGevreySup (fun x => v (t,x)) V R →
    SpatialGevreySup (fun x => B (t,x)) C R →
    SpatialGevreyL2 (fun x => a (t,x)) A R →
    SpatialGevreyL2 (fun x => fderivWithin ℝ a S (t,x) (1,0)-G x)
      (‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖*C*A+
        (∑ i : Fin 3, ‖Λ.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖)*(V*(4*R*A))) (8*R) := by
  intro S Λ ha hv hB hEq hvG hBG haG
  let X (x : Space) := a (t,x)
  let Y (x : Space) := v (t,x)
  let K (x : Space) := B (t,x)
  let W (x : Space) := K x (X x)
  have hX : ContDiff ℝ ∞ X := contDiffOn_univ.mp
    (ha.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,mem_univ _⟩))
  have hW : ContDiff ℝ ∞ W := hB.clm_apply hX
  have hWG : SpatialGevreyL2 W (‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖*C*A) (8*R) := by
    apply spatialGevreyL2_mono (by positivity) (by positivity) le_rfl
      (show 2*R ≤ 8*R by linarith)
    exact SpatialGevreyL2.bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
      hB hX hC hA hR hBG haG
  let L (x : Space) := fderiv ℝ X x (Y x)
  have hL : ContDiff ℝ ∞ L := (hX.fderiv_right (m := ∞) (by simp)).clm_apply hv
  have hVg := spatialGevreySup_mono hV hR le_rfl (show R ≤ 4*R by linarith) hvG
  have hLG := SpatialGevreyL2.transport hv hX hV hA hR hVg haG
  have hRep : (fun x => fderivWithin ℝ a S (t,x) (1,0)-G x) = fun x => W x+(-L x) := by
    funext x
    let J := fderivWithin ℝ a S (t,x)
    have hSpace : J (0,Y x) = L x := by
      exact (congrArg (fun F : Space →L[ℝ] E => F (Y x))
        (fderiv_spaceSlice (ha.differentiableOn (by simp)) ht x)).symm
    have hPair : ((1:ℝ),Y x) = (1,0)+(0,Y x) := by simp
    have h := hEq x
    change J (1,Y x) = W x+G x at h
    rw [hPair,map_add,hSpace] at h
    calc
      J (1,0)-G x = (J (1,0)+L x)-(G x+L x) := by abel
      _ = W x+(-L x) := by rw [h]; abel
  rw [hRep]
  exact hWG.add hW hL.neg (hLG.neg hL)

end ChaplyginBlowup.Seed
