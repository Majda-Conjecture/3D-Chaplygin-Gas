import ChaplyginBlowup.AcousticLinearConjugation

/-! Commute the material derivative with the spatial gradient.
Differentiating the transport velocity produces the adjoint of its Jacobian. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 1600000 in
theorem materialDerivative_spatialGradient {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} {ψ : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v O) (hψ : ContDiffOn ℝ ∞ ψ O) :
    EqOn (materialDerivative v (spatialGradient ψ)) (fun z =>
      spatialGradient (materialDerivative v ψ) z - (velocityJacobian v z).adjoint (spatialGradient ψ z)) O := by
  rintro ⟨t,x⟩ hz
  let z : SpaceTime := (t,x)
  change materialDerivative v (spatialGradient ψ) z =
    spatialGradient (materialDerivative v ψ) z - (velocityJacobian v z).adjoint (spatialGradient ψ z)
  have hz' : z ∈ O := hz
  have hq := spatialGradient_contDiffOn hO hψ
  have hqz := (hq.contDiffAt (hO.mem_nhds hz')).differentiableAt (by simp)
  have hψz := (hψ.contDiffAt (hO.mem_nhds hz')).differentiableAt (by simp)
  have hvz := (hv.contDiffAt (hO.mem_nhds hz')).differentiableAt (by simp)
  let A := fderiv ℝ ψ
  let V (w : SpaceTime) : SpaceTime := (1,v w)
  have hA : ContDiffOn ℝ ∞ A O := hψ.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hV : ContDiffOn ℝ ∞ V O := contDiffOn_const.prodMk hv
  have hAz := (hA.contDiffAt (hO.mem_nhds hz')).differentiableAt (by simp)
  have hVz := (hV.contDiffAt (hO.mem_nhds hz')).differentiableAt (by simp)
  have hDψ : ContDiffOn ℝ ∞ (materialDerivative v ψ) O := hA.clm_apply hV
  have hDψz := (hDψ.contDiffAt (hO.mem_nhds hz')).differentiableAt (by simp)
  apply ext_inner_right ℝ
  intro e
  let d : SpaceTime := (1,v z)
  let s : SpaceTime := (0,e)
  let L : Space →L[ℝ] ℝ := (innerSL ℝ (E := Space)).flip e
  have hle : EqOn (L ∘ spatialGradient ψ) (directional s ψ) O := by
    intro w hw
    exact spatialGradient_inner ((hψ.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)) e
  have hqD : ⟪materialDerivative v (spatialGradient ψ) z,e⟫ =
      directional d (directional s ψ) z :=
    (directional_map L d hqz).symm.trans (directional_congr hO d hle hz')
  have hj : velocityJacobian v z e = fderiv ℝ v z (0,e) := by
    have hs : HasFDerivAt (fun y => v (t,y)) ((fderiv ℝ v z).comp (inr ℝ ℝ Space)) x :=
      hvz.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    change fderiv ℝ (fun y => v (t,y)) x e = _
    rw [hs.fderiv]
    rfl
  have hVs : directional s V z = (0,velocityJacobian v z e) := by
    have hd : HasFDerivAt V ((0 : SpaceTime →L[ℝ] ℝ).prod (fderiv ℝ v z)) z :=
      (hasFDerivAt_const (1 : ℝ) z).prodMk hvz.hasFDerivAt
    rw [directional, hd.fderiv, hj]
    rfl
  have hdA : directional s (directional d ψ) z = directional s A z d := by
    change directional s (fun w => A w d) z = _
    rw [directional_clm_apply hAz (differentiableAt_const d)]
    simp [directional]
  have hgrad : ⟪spatialGradient (materialDerivative v ψ) z,e⟫ =
      directional s (directional d ψ) z + ⟪spatialGradient ψ z,velocityJacobian v z e⟫ := by
    rw [spatialGradient_inner hDψz, spatialGradient_inner hψz, hdA]
    change directional s (fun w => A w (V w)) z =
      directional s A z d + A z (0,velocityJacobian v z e)
    rw [directional_clm_apply hAz hVz, hVs]
  rw [hqD, directional_comm hO d s hψ hz', inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left, hgrad, add_sub_cancel_right]

end ChaplyginBlowup.Acoustic
