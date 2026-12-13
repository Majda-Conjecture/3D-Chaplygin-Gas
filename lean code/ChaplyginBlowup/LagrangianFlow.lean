import ChaplyginBlowup.AcousticMassTransport
import ChaplyginBlowup.Piola
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The chain rule along the background flow and the evolution of its spatial Jacobian. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Matrix Topology

namespace ChaplyginBlowup.Acoustic

/-- A spatial flow on spacetime, with its time coordinate unchanged. -/
def flowLift (X : SpaceTime → Space) (z : SpaceTime) : SpaceTime := (z.1, X z)

theorem flowLift_hasFDerivAt {X : SpaceTime → Space} {z : SpaceTime}
    (hX : DifferentiableAt ℝ X z) :
    HasFDerivAt (flowLift X) ((fst ℝ ℝ Space).prod (fderiv ℝ X z)) z :=
  (fst ℝ ℝ Space).hasFDerivAt.prodMk hX.hasFDerivAt

theorem hasDerivAt_timeSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} {z : SpaceTime} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t => f (t, z.2)) (directional (1, 0) f z) z.1 := by
  obtain ⟨t, a⟩ := z
  exact hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t a))

theorem directional_flowLift_space {X v : SpaceTime → Space} {z : SpaceTime}
    (hX : DifferentiableAt ℝ X z) (hv : DifferentiableAt ℝ v (flowLift X z)) (e : Space) :
    directional (0, e) (v ∘ flowLift X) z =
      velocityJacobian v (flowLift X z) (velocityJacobian X z e) := by
  rw [velocityJacobian_apply hv, velocityJacobian_apply hX]
  unfold directional
  rw [(hv.hasFDerivAt.comp z (flowLift_hasFDerivAt hX)).fderiv]
  rfl

theorem directional_flowLift_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X v : SpaceTime → Space} {f : SpaceTime → E} {z : SpaceTime}
    (hX : DifferentiableAt ℝ X z) (hf : DifferentiableAt ℝ f (flowLift X z))
    (hflow : directional (1, 0) X z = v (flowLift X z)) :
    directional (1, 0) (f ∘ flowLift X) z = materialDerivative v f (flowLift X z) := by
  unfold directional
  rw [(hf.hasFDerivAt.comp z (flowLift_hasFDerivAt hX)).fderiv]
  change fderiv ℝ f (flowLift X z) (1, directional (1, 0) X z) = _
  rw [hflow]
  rfl

/-- The derivative of the actual spatial differential of a smooth flow is
`(∇v) ∘ X · ∇ₐX`. -/
theorem flowJacobian_time_of_contDiffTwo {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 1 v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    {z : SpaceTime} (hz : z ∈ O) :
    directional (1, 0) (velocityJacobian X) z =
      (velocityJacobian v (flowLift X z)).comp (velocityJacobian X z) := by
  have hXd (y : SpaceTime) (hy : y ∈ O) : DifferentiableAt ℝ X y :=
    (hX.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
  have hvd := (hv.contDiffAt (hU.mem_nhds (hmap hz))).differentiableAt (by norm_num)
  have hJ := ((jacobian_contDiffOn_one_of_two hO hX).contDiffAt
    (hO.mem_nhds hz)).differentiableAt (by norm_num)
  apply ContinuousLinearMap.ext
  intro e
  change directional (1, 0) (velocityJacobian X) z e =
    velocityJacobian v (flowLift X z) (velocityJacobian X z e)
  let ev : (Space →L[ℝ] Space) →L[ℝ] Space := ContinuousLinearMap.apply ℝ Space e
  change ev (directional (1, 0) (velocityJacobian X) z) = _
  rw [← directional_map ev (1, 0) hJ]
  have he : EqOn (ev ∘ velocityJacobian X) (directional (0, e) X) O :=
    fun y hy => velocityJacobian_apply (hXd y hy) e
  rw [directional_congr hO (1, 0) he hz, directional_comm_contDiffTwo hO (1, 0) (0, e) hX hz,
    directional_congr hO (0, e) hflow hz]
  exact directional_flowLift_space (hXd z hz) hvd e

theorem flowJacobian_time {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    {z : SpaceTime} (hz : z ∈ O) :
    directional (1, 0) (velocityJacobian X) z =
      (velocityJacobian v (flowLift X z)).comp (velocityJacobian X z) :=
  flowJacobian_time_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (by simp)) hmap hflow hz

private theorem hasDerivAt_det_mul {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) ((A * F t) i j) t) :
    HasDerivAt (fun s => (F s).det) (A.trace * (F t).det) t := by
  have h :=
    (((((hF 0 0).mul (hF 1 1)).mul (hF 2 2)).sub
      (((hF 0 0).mul (hF 1 2)).mul (hF 2 1))).sub
      (((hF 0 1).mul (hF 1 0)).mul (hF 2 2))).add
      (((hF 0 1).mul (hF 1 2)).mul (hF 2 0))
  have h := (h.add (((hF 0 2).mul (hF 1 0)).mul (hF 2 1))).sub
    (((hF 0 2).mul (hF 1 1)).mul (hF 2 0))
  let polynomial (s : ℝ) :=
    F s 0 0 * F s 1 1 * F s 2 2 - F s 0 0 * F s 1 2 * F s 2 1
      - F s 0 1 * F s 1 0 * F s 2 2 + F s 0 1 * F s 1 2 * F s 2 0
      + F s 0 2 * F s 1 0 * F s 2 1 - F s 0 2 * F s 1 1 * F s 2 0
  have hd : HasDerivAt polynomial _ t := h
  rw [show (fun s => (F s).det) = polynomial from funext fun s => Matrix.det_fin_three (F s)]
  convert hd using 1
  simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_three, Pi.mul_apply]
  ring

private theorem jacobian_eq_columns {q : Space → Space} {a : Space}
    (hq : DifferentiableAt ℝ q a) (i j : Fin 3) :
    Piola.jacobian q a i j = fderiv ℝ q a (axis j) i := by
  rw [Piola.jacobian_eq_matrix hq]
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, axis]

/-- The determinant used in the Piola transform satisfies the flow's scalar Jacobian ODE. -/
theorem flowDeterminant_hasDerivAt_of_contDiffTwo {O U : Set SpaceTime} (hO : IsOpen O)
    (hU : IsOpen U) {X v : SpaceTime → Space} (hX : ContDiffOn ℝ 2 X O)
    (hv : ContDiffOn ℝ 1 v U) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    HasDerivAt (fun s => (Piola.jacobian (fun b => X (s, b)) a).det)
      (spatialDivergence v (flowLift X (t, a)) *
        (Piola.jacobian (fun b => X (t, b)) a).det) t := by
  let Xmat (s : ℝ) := Piola.jacobian (fun b => X (s, b)) a
  let z := flowLift X (t, a)
  let vmat := Piola.jacobian (fun b => v (z.1, b)) z.2
  have hXd (y : SpaceTime) (hy : y ∈ O) : DifferentiableAt ℝ X y :=
    (hX.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
  have hvd : DifferentiableAt ℝ v z :=
    (hv.contDiffAt (hU.mem_nhds (hmap ht))).differentiableAt (by norm_num)
  have hxs (s : ℝ) (hs : (s, a) ∈ O) :
      DifferentiableAt ℝ (fun b => X (s, b)) a :=
    (hXd (s, a) hs).comp a (hasFDerivAt_prodMk_right s a).differentiableAt
  have hvs : DifferentiableAt ℝ (fun b => v (z.1, b)) z.2 :=
    hvd.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  have hJ := ((jacobian_contDiffOn_one_of_two hO hX).contDiffAt
    (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have hslice := hasDerivAt_timeSlice (z := (t, a)) hJ
  rw [flowJacobian_time_of_contDiffTwo hO hU hX hv hmap hflow ht] at hslice
  change HasDerivAt (fun s => (Xmat s).det) (spatialDivergence v z * (Xmat t).det) t
  have htrace : vmat.trace = spatialDivergence v z := by
    simp only [vmat, Matrix.trace, Matrix.diag, jacobian_eq_columns hvs,
      spatialDivergence, divergence]
  rw [← htrace]
  apply hasDerivAt_det_mul (A := vmat)
  intro i j
  let eval : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Space (axis j))
  have hev := eval.hasFDerivAt.comp_hasDerivAt t hslice
  have hvalue : eval ((velocityJacobian v z).comp (velocityJacobian X (t, a))) =
      (vmat * Xmat t) i j := by
    rw [show vmat = _ from Piola.jacobian_eq_matrix hvs,
      show Xmat t = _ from Piola.jacobian_eq_matrix (hxs t ht), ← LinearMap.toMatrix_comp]
    simp [eval, velocityJacobian, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, axis]
  rw [hvalue] at hev
  apply hev.congr_of_eventuallyEq
  have hs : ∀ᶠ s : ℝ in 𝓝 t, (s, a) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds ht)
  filter_upwards [hs] with s hs
  exact jacobian_eq_columns (hxs s hs) i j

theorem flowDeterminant_hasDerivAt {O U : Set SpaceTime} (hO : IsOpen O)
    (hU : IsOpen U) {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O)
    (hv : ContDiffOn ℝ ∞ v U) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    HasDerivAt (fun s => (Piola.jacobian (fun b => X (s, b)) a).det)
      (spatialDivergence v (flowLift X (t, a)) *
        (Piola.jacobian (fun b => X (t, b)) a).det) t :=
  flowDeterminant_hasDerivAt_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (by simp)) hmap hflow ht

end ChaplyginBlowup.Acoustic
