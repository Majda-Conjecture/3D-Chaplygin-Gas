import ChaplyginBlowup.JacobiKinematics

/-! The differentiated momentum identity uses only two joint derivatives
of the background. It identifies the actual material rate of the velocity
Jacobian without adding a derivative to the weighted estimate. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

private theorem directional_comm_of_contDiffTwo {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set X} (hO : IsOpen O) (d e : X) {u : X → E} (hu : ContDiffOn ℝ 2 u O) :
    EqOn (directional d (directional e u)) (directional e (directional d u)) O := by
  intro z hz
  have hTwo : ContDiffAt ℝ 2 u z := hu.contDiffAt (hO.mem_nhds hz)
  have hD := ((hu.fderiv_of_isOpen hO (m := 1) (by norm_num)).contDiffAt
    (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have he (a b : X) : directional a (directional b u) z = fderiv ℝ (fderiv ℝ u) z a b := by
    unfold directional
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  rw [he,he]
  exact (hTwo.isSymmSndFDerivAt (by simp)).eq d e

theorem velocityJacobian_contDiffOn_one_of_two {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v O) :
    ContDiffOn ℝ 1 (velocityJacobian v) O := by
  have h : ContDiffOn ℝ 1 (fun z => (fderiv ℝ v z).comp (inr ℝ ℝ Space)) O :=
    (hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_comp contDiffOn_const
  apply h.congr
  rintro ⟨t,x⟩ hz
  exact (((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv

set_option maxHeartbeats 900000 in
/-- Differentiating the convective acceleration adds the square of the
spatial velocity gradient. -/
theorem velocityJacobian_materialDerivative_of_contDiffTwo {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v O) {z : SpaceTime} (hz : z ∈ O) :
    velocityJacobian (materialDerivative v v) z =
      materialDerivative v (velocityJacobian v) z + velocityJacobian v z * velocityJacobian v z := by
  let A := velocityJacobian v
  let F := fderiv ℝ v
  let W (w : SpaceTime) : SpaceTime := (1, v w)
  let D := W z
  have hA := velocityJacobian_contDiffOn_one_of_two hO hv
  have hF := hv.fderiv_of_isOpen hO (m := 1) (by norm_num)
  have hvz := (hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hAz := (hA.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hFz := (hF.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hW : HasFDerivAt W ((0 : SpaceTime →L[ℝ] ℝ).prod (F z)) z :=
    (hasFDerivAt_const (1 : ℝ) z).prodMk hvz.hasFDerivAt
  have hDv : ContDiffOn ℝ 1 (materialDerivative v v) O :=
    hF.clm_apply (contDiffOn_const.prodMk (hv.of_le (by norm_num)))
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
    rw [← directional_comm_of_contDiffTwo hO S D hv hz]
    have h := directional_clm_apply hFz (differentiableAt_const D) S
    change directional S (directional D v) z =
      directional S F z D + F z (directional S (fun _ => D) z) at h
    simpa only [directional, fderiv_const_apply, zero_apply, map_zero, add_zero] using h.symm
  rw [velocityJacobian_apply ((hDv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
  change directional S (fun w => F w (W w)) z = directional D A z p + A z (A z p)
  have hApply : A z (A z p) = F z (0, A z p) := velocityJacobian_apply hvz (A z p)
  rw [directional_clm_apply hFz hW.differentiableAt, hWS, hMixed, hAD, hApply]

theorem spatialGradient_contDiffOn_one_of_two {O : Set SpaceTime} (hO : IsOpen O)
    {h : SpaceTime → ℝ} (hh : ContDiffOn ℝ 2 h O) :
    ContDiffOn ℝ 1 (spatialGradient h) O := by
  unfold spatialGradient
  exact (ContinuousLinearMap.contDiff _).comp_contDiffOn
    (hh.fderiv_of_isOpen hO (m := 1) (by norm_num))

theorem materialVelocityJacobian_eq_momentumResidual_of_contDiffTwo {O : Set SpaceTime}
    (hO : IsOpen O) {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v O) (hc : ContDiffOn ℝ 2 c O) {z : SpaceTime} (hz : z ∈ O) :
    let h := chaplyginEnthalpy (fun y => (c y)⁻¹)
    let e := momentumResidual (fun y => (c y)⁻¹) v
    materialDerivative v (velocityJacobian v) z =
      velocityJacobian e z-velocityJacobian (spatialGradient h) z-velocityJacobian v z*velocityJacobian v z := by
  intro h e
  have hh : ContDiffOn ℝ 2 h O := by
    have hForm : h = fun y => (1-c y^2)/2 := funext fun y => by simp [h,chaplyginEnthalpy]
    rw [hForm]
    exact (contDiffOn_const.sub (hc.pow 2)).div_const 2
  have hGrad := spatialGradient_contDiffOn_one_of_two hO hh
  have hD : ContDiffOn ℝ 1 (materialDerivative v v) O :=
    (hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const.prodMk (hv.of_le (by norm_num)))
  have hSub (F : SpaceTime → Space) (hF : ContDiffOn ℝ 1 F O) :
      DifferentiableAt ℝ (fun x => F (z.1,x)) z.2 :=
    ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero).comp z.2
      (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  have he : velocityJacobian e z = velocityJacobian (materialDerivative v v) z+
      velocityJacobian (spatialGradient h) z := by
    change fderiv ℝ (fun x => materialDerivative v v (z.1,x)+spatialGradient h (z.1,x)) z.2 = _
    exact fderiv_add (hSub _ hD) (hSub _ hGrad)
  rw [he,velocityJacobian_materialDerivative_of_contDiffTwo hO hv hz]
  abel

theorem velocityJacobian_timeDerivative_of_contDiffTwo {O : Set SpaceTime}
    (hO : IsOpen O) {v : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v O)
    {t : ℝ} {x : Space} (hz : (t,x) ∈ O) :
    HasDerivAt (fun s => velocityJacobian v (s,x))
      (velocityJacobian (directional (1,0) v) (t,x)) t := by
  let J := velocityJacobian v
  let z : SpaceTime := (t,x)
  have hJ := ((velocityJacobian_contDiffOn_one_of_two hO hv).contDiffAt
    (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have hV := hv.fderiv_of_isOpen hO (m := 1) (by norm_num)
  have hD : ContDiffOn ℝ 1 (directional (1,0) v) O := hV.clm_apply contDiffOn_const
  have hDt := (hD.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have h := hasDerivAt_timeSlice (z := z) hJ
  have hMixed : directional (1,0) J z = velocityJacobian (directional (1,0) v) z := by
    apply ContinuousLinearMap.ext
    intro p
    let L := ContinuousLinearMap.apply ℝ Space p
    have hL : EqOn (L ∘ J) (directional (0,p) v) O := fun w hw =>
      velocityJacobian_apply ((hv.contDiffAt (hO.mem_nhds hw)).differentiableAt (by norm_num)) p
    calc
      _ = directional (1,0) (L ∘ J) z := (directional_map L (1,0) hJ).symm
      _ = directional (1,0) (directional (0,p) v) z := directional_congr hO (1,0) hL hz
      _ = directional (0,p) (directional (1,0) v) z := directional_comm_of_contDiffTwo hO _ _ hv hz
      _ = _ := (velocityJacobian_apply hDt p).symm
  exact hMixed ▸ h

/-- The original curvature uses the same two derivatives of the physical
background as the material derivative of its velocity Jacobian. -/
theorem jacobiCurvature_eq_materialDerivative_of_contDiffTwo
    {U : Set SpaceTime} (hU : IsOpen U) {v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hρ₀ : ∀ y ∈ U, ρ y ≠ 0) {y : SpaceTime} (hy : y ∈ U) :
    jacobiCurvature ρ v y =
      relativeMassResidual ρ v y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y + velocityJacobian v y * velocityJacobian v y) := by
  have h := materialVelocityJacobian_eq_momentumResidual_of_contDiffTwo (c := fun z => (ρ z)⁻¹)
    hU hv (hρ.inv hρ₀) hy
  dsimp only at h
  simp only [inv_inv] at h
  unfold jacobiCurvature
  rw [h]
  abel

theorem jacobiCurvature_continuousOn_of_contDiffTwo {U : Set SpaceTime} (hU : IsOpen U)
    {v : SpaceTime → Space} {ρ : SpaceTime → ℝ} (hv : ContDiffOn ℝ 2 v U)
    (hρ : ContDiffOn ℝ 2 ρ U) (hρ₀ : ∀ y ∈ U, ρ y ≠ 0) :
    ContinuousOn (jacobiCurvature ρ v) U := by
  let J := velocityJacobian v
  have hJ : ContDiffOn ℝ 1 J U := velocityJacobian_contDiffOn_one_of_two hU hv
  have hD : ContinuousOn (materialDerivative v J) U :=
    ((hJ.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn).clm_apply
      (continuousOn_const.prodMk hv.continuousOn)
  have hΓ := (relativeMassResidual_contDiffOn_one_of_two hU hρ hv hρ₀).continuousOn
  exact ((hΓ.smul hJ.continuousOn).sub (hD.add (hJ.continuousOn.mul hJ.continuousOn))).congr
    (fun y hy => jacobiCurvature_eq_materialDerivative_of_contDiffTwo hU hv hρ hρ₀ hy)

end ChaplyginBlowup.Acoustic
