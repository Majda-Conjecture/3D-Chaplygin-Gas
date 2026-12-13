import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity
import ChaplyginBlowup.AcousticWeightedCoefficientTransport

/-! Material rates of the original skew and weight coefficients with two
joint derivatives. Higher orders only differentiate their spatial formulas. -/

noncomputable section

open Set InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem spatialHessian_adjoint_eq_of_contDiffTwo {O : Set SpaceTime} (hO : IsOpen O)
    {h : SpaceTime → ℝ} (hh : ContDiffOn ℝ 2 h O) {z : SpaceTime} (hz : z ∈ O) :
    (velocityJacobian (spatialGradient h) z).adjoint = velocityJacobian (spatialGradient h) z := by
  let g := spatialGradient h
  let M := velocityJacobian g z
  have hAt := hh.contDiffAt (hO.mem_nhds hz)
  have hg := spatialGradient_contDiffOn_one_of_two hO hh
  have hgz := (hg.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have hF := hh.fderiv_of_isOpen hO (m := 1) (by norm_num)
  have hFz := (hF.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have he (x y : Space) : ⟪M x,y⟫ = fderiv ℝ (fderiv ℝ h) z (0,x) (0,y) := by
    let L : Space →L[ℝ] ℝ := (innerSL ℝ (E := Space)).flip y
    have hp : EqOn (L ∘ g) (directional (0,y) h) O :=
      fun w hw => spatialGradient_inner ((hh.contDiffAt (hO.mem_nhds hw)).differentiableAt (by norm_num)) y
    change L (velocityJacobian g z x) = _
    rw [velocityJacobian_apply hgz,← directional_map L (0,x) hgz,
      directional_congr hO (0,x) hp hz]
    unfold directional
    rw [fderiv_clm_apply hFz (differentiableAt_const _)]
    simp
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  change ⟪M.adjoint x,y⟫ = ⟪M x,y⟫
  rw [adjoint_inner_left,← real_inner_comm x (M y),he y x,he x y]
  exact (hAt.isSymmSndFDerivAt (by simp)).eq (0,y) (0,x)

set_option maxHeartbeats 3800000 in
theorem materialDerivative_velocitySkew_eq_of_contDiffTwo {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} {h : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v O) (hh : ContDiffOn ℝ 2 h O) {z : SpaceTime} (hz : z ∈ O) :
    let M := velocityJacobian v z
    let e (w : SpaceTime) := materialDerivative v v w+spatialGradient h w
    let Q := velocityJacobian e z
    materialDerivative v (velocitySkew v) z = Q-Q.adjoint-(M*M-(M*M).adjoint) := by
  intro M e Q
  let A : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let W := velocityJacobian v
  let H := velocityJacobian (spatialGradient h) z
  have hV := hv.fderiv_of_isOpen hO (m := 1) (by norm_num)
  have hDv : ContDiffOn ℝ 1 (materialDerivative v v) O :=
    hV.clm_apply (contDiffOn_const.prodMk (hv.of_le (by norm_num)))
  have hG := spatialGradient_contDiffOn_one_of_two hO hh
  have hS (F : SpaceTime → Space) (hF : ContDiffOn ℝ 1 F O) :
      DifferentiableAt ℝ (fun x => F (z.1,x)) z.2 :=
    ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero).comp z.2
      (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  have hE : Q = velocityJacobian (materialDerivative v v) z+H :=
    fderiv_add (hS _ hDv) (hS _ hG)
  have hM : materialDerivative v W z = Q-H-M*M := by
    rw [hE,velocityJacobian_materialDerivative_of_contDiffTwo hO hv hz]
    dsimp only [M,W]
    abel
  have hW : DifferentiableAt ℝ W z := ((velocityJacobian_contDiffOn_one_of_two hO hv).contDiffAt
    (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have hSk : materialDerivative v (velocitySkew v) z =
      materialDerivative v W z-A (materialDerivative v W z) := by
    change directional (1,v z) (W-(A ∘ W)) z = _
    have hAw : DifferentiableAt ℝ (A ∘ W) z := (A.hasFDerivAt.comp z hW.hasFDerivAt).differentiableAt
    rw [directional,fderiv_sub hW hAw,ContinuousLinearMap.sub_apply]
    change directional (1,v z) W z-directional (1,v z) (A ∘ W) z = _
    rw [directional_map A (1,v z) hW]
    rfl
  rw [hSk,hM,map_sub,map_sub]
  change Q-H-M*M-(Q.adjoint-H.adjoint-(M*M).adjoint) = _
  rw [show H.adjoint = H from spatialHessian_adjoint_eq_of_contDiffTwo hO hh hz]
  abel

theorem materialDerivative_weightDrift_of_differentiable
    {v : SpaceTime → Space} {z : SpaceTime} (hv : DifferentiableAt ℝ v z)
    (a : ℝ) {R : ℝ} (hR : 0 < R) :
    let g (w : SpaceTime) := conjugatingLogGradient a R w.2
    materialDerivative v (fun w => ⟪v w,g w⟫) z =
      ⟪materialDerivative v v z,g z⟫+⟪v z,materialDerivative v g z⟫ := by
  intro g
  have hG : DifferentiableAt ℝ g z :=
    ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).differentiable (by simp) z
  unfold materialDerivative
  rw [(hv.hasFDerivAt.inner ℝ hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply]
  exact add_comm _ _

theorem velocitySkew_contDiffOn_one_of_contDiffTwo {O : Set SpaceTime}
    (hO : IsOpen O) {v : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v O) :
    ContDiffOn ℝ 1 (velocitySkew v) O := by
  let A := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv
  have h := velocityJacobian_contDiffOn_one_of_two hO hv
  exact h.sub (A.contDiff.comp_contDiffOn h)

theorem materialDerivative_velocitySkew_contDiff_slice {O : Set SpaceTime}
    (hO : IsOpen O) {t : ℝ} (ht : ∀ x : Space, (t,x) ∈ O)
    {v : SpaceTime → Space} {h : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v O) (hh : ContDiffOn ℝ 2 h O)
    (hV : ContDiff ℝ ∞ (fun x => v (t,x)))
    (hE : ContDiff ℝ ∞ (fun x => materialDerivative v v (t,x)+spatialGradient h (t,x))) :
    ContDiff ℝ ∞ (fun x => materialDerivative v (velocitySkew v) (t,x)) := by
  let J (x : Space) := velocityJacobian v (t,x)
  let Q (x : Space) := fderiv ℝ (fun y => materialDerivative v v (t,y)+spatialGradient h (t,y)) x
  let A := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv
  have hJ : ContDiff ℝ ∞ J := hV.fderiv_right (by simp)
  have hQ : ContDiff ℝ ∞ Q := hE.fderiv_right (by simp)
  have hJJ := hJ.mul hJ
  have hMain := (hQ.sub (A.contDiff.comp hQ)).sub (hJJ.sub (A.contDiff.comp hJJ))
  have hId : (fun x => materialDerivative v (velocitySkew v) (t,x)) =
      fun x => Q x-A (Q x)-(J x*J x-A (J x*J x)) :=
    funext fun x => materialDerivative_velocitySkew_eq_of_contDiffTwo hO hv hh (ht x)
  rw [hId]
  exact hMain

theorem materialDerivative_weightDrift_contDiff_slice {t : ℝ} {v : SpaceTime → Space}
    (hD : ∀ x : Space, DifferentiableAt ℝ v (t,x))
    (a : ℝ) {R : ℝ} (hR : 0 < R)
    (hV : ContDiff ℝ ∞ (fun x => v (t,x)))
    (hA : ContDiff ℝ ∞ (fun x => materialDerivative v v (t,x))) :
    ContDiff ℝ ∞ (fun x => materialDerivative v
      (fun w => ⟪v w,conjugatingLogGradient a R w.2⟫_ℝ) (t,x)) := by
  let L := conjugatingLogGradient a R
  have hL : ContDiff ℝ ∞ L := conjugatingLogGradient_contDiff a hR
  have hDL : ContDiff ℝ ∞ (fun x => fderiv ℝ L x (v (t,x))) :=
    (hL.fderiv_right (m := ∞) (by simp)).clm_apply hV
  have hId : (fun x => materialDerivative v (fun w => ⟪v w,L w.2⟫_ℝ) (t,x)) =
      fun x => ⟪materialDerivative v v (t,x),L x⟫_ℝ+⟪v (t,x),fderiv ℝ L x (v (t,x))⟫_ℝ := by
    funext x
    rw [materialDerivative_weightDrift_of_differentiable (hD x) a hR]
    rw [materialDerivative_conjugatingLogGradient a hR]
  rw [hId]
  exact (hA.inner ℝ hL).add (hV.inner ℝ hDL)

end ChaplyginBlowup.Acoustic
