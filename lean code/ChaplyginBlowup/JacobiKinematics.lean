import ChaplyginBlowup.JacobiPhysicalCoefficients

/-! The actual differentiated momentum identity in the Jacobi equation. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 900000 in
/-- Differentiating the convective acceleration adds the square of the
spatial velocity gradient. -/
theorem velocityJacobian_materialDerivative {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v O) {z : SpaceTime} (hz : z ∈ O) :
    velocityJacobian (materialDerivative v v) z =
      materialDerivative v (velocityJacobian v) z + velocityJacobian v z * velocityJacobian v z := by
  let A := velocityJacobian v
  let F := fderiv ℝ v
  let W (w : SpaceTime) : SpaceTime := (1, v w)
  let D := W z
  have hA := velocityJacobian_contDiffOn hO hv
  have hF := hv.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hvz := (hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hAz := (hA.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hFz := (hF.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hW : HasFDerivAt W ((0 : SpaceTime →L[ℝ] ℝ).prod (F z)) z :=
    (hasFDerivAt_const (1 : ℝ) z).prodMk hvz.hasFDerivAt
  have hDv := materialDerivative_contDiffOn hO hv hv
  apply ContinuousLinearMap.ext
  intro p
  let S : SpaceTime := (0, p)
  let L := ContinuousLinearMap.apply ℝ Space p
  have hAeval : EqOn (L ∘ A) (directional S v) O := fun w hw =>
    velocityJacobian_apply ((hv.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)) p
  have hAD : directional D A z p = directional D (directional S v) z :=
    (directional_map L D hAz).symm.trans (directional_congr hO D hAeval hz)
  have hWS : directional S W z = (0, A z p) := by
    rw [directional, hW.fderiv, velocityJacobian_apply hvz]
    rfl
  have hMixed : directional S F z D = directional D (directional S v) z := by
    rw [← directional_comm hO S D hv hz]
    have h := directional_clm_apply hFz (differentiableAt_const D) S
    change directional S (directional D v) z =
      directional S F z D + F z (directional S (fun _ => D) z) at h
    simpa only [directional, fderiv_const_apply, zero_apply, map_zero, add_zero] using h.symm
  rw [velocityJacobian_apply ((hDv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
  change directional S (fun w => F w (W w)) z = directional D A z p + A z (A z p)
  have hApply : A z (A z p) = F z (0, A z p) := velocityJacobian_apply hvz (A z p)
  rw [directional_clm_apply hFz hW.differentiableAt, hWS, hMixed, hAD, hApply]

/-- The actual curvature agrees with the material derivative form of the
coefficient in the velocity equation. -/
theorem jacobiCurvature_eq_materialDerivative {O : Set SpaceTime} (hO : IsOpen O)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} (hρ : ContDiffOn ℝ ∞ ρ O)
    (hv : ContDiffOn ℝ ∞ v O) (hρ₀ : ∀ y ∈ O, ρ y ≠ 0) {z : SpaceTime} (hz : z ∈ O) :
    jacobiCurvature ρ v z = relativeMassResidual ρ v z • velocityJacobian v z -
      (materialDerivative v (velocityJacobian v) z + velocityJacobian v z * velocityJacobian v z) := by
  have hh : ContDiffOn ℝ ∞ (chaplyginEnthalpy ρ) O :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  have hg := spatialGradient_contDiffOn hO hh
  have hDv := materialDerivative_contDiffOn hO hv hv
  have he : ContDiffOn ℝ ∞ (momentumResidual ρ v) O := hDv.add hg
  have hJac : velocityJacobian (momentumResidual ρ v) z =
      velocityJacobian (materialDerivative v v) z + velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z := by
    apply ContinuousLinearMap.ext
    intro p
    rw [add_apply, velocityJacobian_apply ((he.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)),
      velocityJacobian_apply ((hDv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)),
      velocityJacobian_apply ((hg.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
    exact orderedDerivative_add hO [(0, p)] hDv hg hz
  rw [jacobiCurvature, hJac, velocityJacobian_materialDerivative hO hv hz]
  abel

end ChaplyginBlowup.Acoustic
