import ChaplyginBlowup.AcousticMaterialGradient
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! Recover the Eulerian time rate of the actual transported phase normal.
This uses only its gradient readout and the transport law retained by the
finite construction. Time derivatives at slab endpoints are relative. -/
noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem seedPhaseNormal_closed_material {T : ℝ} (hT : 0 < T)
    {φ : SpaceTime → ℝ} {m v : SpaceTime → Space} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ fderivWithin ℝ φ S z (1,v z) = 0) →
    ∀ z ∈ S, fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z) := by
  intro S hφ hv hm hGeo
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let A : Op →L[ℝ] Op :=
    (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have hJ := (closedSlab_spatialJacobian_time_derivative hT hv).1
  have hLeft : ContinuousOn (fun z => fderivWithin ℝ m S z (1,v z)) S := ((hm.fderivWithin hU (m := ∞) (by simp)).clm_apply (contDiffOn_const.prodMk hv)).continuousOn
  have hRight := (((A.contDiff.comp_contDiffOn hJ).clm_apply hm).neg).continuousOn
  have hCl : S ⊆ closure O := by simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  apply EqOn.of_subset_closure _ hLeft hRight hOS hCl
  intro z hz
  have hs (y : SpaceTime) (hy : y ∈ O) : S ∈ 𝓝 y := mem_of_superset (hO.mem_nhds hy) hOS
  have hn : m =ᶠ[𝓝 z] spatialGradient φ := by
    filter_upwards [hO.mem_nhds hz] with y hy
    have hyφ := spatialGradient_slice (((hφ.mono hOS).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))
    exact (hGeo y (hOS hy)).1.trans hyφ.symm
  have hZero : materialDerivative v φ =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
    filter_upwards [hO.mem_nhds hz] with y hy
    simpa only [materialDerivative,fderivWithin_of_mem_nhds (hs y hy)] using (hGeo y (hOS hy)).2
  have hGrad : spatialGradient (materialDerivative v φ) z = 0 := by
    unfold spatialGradient
    rw [hZero.fderiv_eq (𝕜 := ℝ),show fderiv ℝ (fun _ : SpaceTime => (0:ℝ)) z = 0 from (hasFDerivAt_const (0:ℝ) z).fderiv]
    exact map_zero _
  have h := materialDerivative_spatialGradient hO (hv.mono hOS) (hφ.mono hOS) hz
  change materialDerivative v (spatialGradient φ) z = spatialGradient (materialDerivative v φ) z - (velocityJacobian v z).adjoint (spatialGradient φ z) at h
  rw [hGrad,zero_sub,← hn.eq_of_nhds] at h
  change fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)
  rw [fderivWithin_of_mem_nhds (hs z hz),hn.fderiv_eq (𝕜 := ℝ)]
  exact h

theorem seedPhaseNormal_time_spatialGrade {T t μ V B R : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hμ : 0 ≤ μ) (hV : 0 ≤ V) (hB : 0 ≤ B) (hR : 0 ≤ R)
    {φ : SpaceTime → ℝ} {m v : SpaceTime → Space} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let A : Op →L[ℝ] Op := -(adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
    let P := ContinuousLinearMap.id ℝ Op
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ fderivWithin ℝ φ S z (1,v z) = 0) →
    SpatialGevreySup (fun x => v (t,x)) (V*μ) R → SpatialGevreySup (fun x => m (t,x)) B R →
    SpatialGevreySup (fun x => fderivWithin ℝ m S (t,x) (1,0))
      ((‖P‖*(‖A‖+1)*(12*R)*V*B)*μ) (8*R) := by
  intro S A P hφ hv hm hGeo hvG hmG
  let u (x : Space) := v (t,x)
  let n (x : Space) := m (t,x)
  have hu : ContDiff ℝ ∞ u := contDiffOn_univ.mp
    (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
  have hn : ContDiff ℝ ∞ n := contDiffOn_univ.mp
    (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
  have hdu := hu.fderiv_right (m := ∞) (by simp)
  have hdn := hn.fderiv_right (m := ∞) (by simp)
  have hr : R ≤ 4*R := by linarith
  have h1 := SpatialGevreySup.bilinear P (A.contDiff.comp hdu) hn (by positivity) hB (by positivity)
    ((hvG.of_fderiv hu (mul_nonneg hV hμ) hR).postcomp hdu A)
    (spatialGevreySup_mono hB hR le_rfl hr hmG)
  have h2 := SpatialGevreySup.bilinear P hdn hu (by positivity) (mul_nonneg hV hμ) (by positivity)
    (hmG.of_fderiv hn hB hR) (spatialGevreySup_mono (mul_nonneg hV hμ) hR le_rfl hr hvG)
  have he (x : Space) : fderivWithin ℝ m S (t,x) (1,0) =
      A (fderiv ℝ u x) (n x)-fderiv ℝ n x (u x) := by
    let L := fderivWithin ℝ m S (t,x)
    have hD : L (0,u x) = fderiv ℝ n x (u x) :=
      (congrArg (fun F : Op => F (u x)) (fderiv_spaceSlice (hm.differentiableOn (by simp)) ht x)).symm
    have h := seedPhaseNormal_closed_material hT hφ hv hm hGeo (t,x) ⟨ht,mem_univ x⟩
    change L (1,u x) = A (fderiv ℝ u x) (n x) at h
    rw [show ((1:ℝ),u x) = (1,0)+(0,u x) by simp,map_add,hD] at h
    exact eq_sub_of_add_eq h
  simp_rw [he]
  have h := h1.sub ((A.contDiff.comp hdu).clm_apply hn) (hdn.clm_apply hu) h2
  have hBudget : ‖P‖*(‖A‖*(12*R*(V*μ)))*B+‖P‖*(12*R*B)*(V*μ) =
      (‖P‖*(‖A‖+1)*(12*R)*V*B)*μ := by ring
  rw [hBudget,show 2*(4*R) = 8*R by ring] at h
  exact h

end ChaplyginBlowup.Seed
