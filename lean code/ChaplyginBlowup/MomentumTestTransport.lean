import ChaplyginBlowup.AcousticMassTransport
import ChaplyginBlowup.AcousticMaterialGradient
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! The physical test transport commutes with spatial divergence after
subtracting the advective scalar flux. This identity uses only smooth tests. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

def transportTest (v φ : SpaceTime → Space) (z : SpaceTime) : Space :=
  materialDerivative v φ z+spatialDivergence v z • φ z

def gradientTransportTest (v φ : SpaceTime → Space) (z : SpaceTime) : Space :=
  transportTest v φ z-velocityJacobian v z (φ z)-spatialDivergence φ z • v z

theorem spatialDivergence_test_product {p : SpaceTime → ℝ} {u : SpaceTime → Space}
    {z : SpaceTime} (hp : DifferentiableAt ℝ p z) (hu : DifferentiableAt ℝ u z) :
    spatialDivergence (fun y => p y • u y) z =
      p z*spatialDivergence u z+fderiv ℝ p z (0,u z) := by
  obtain ⟨t,x⟩ := z
  have hP := hp.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hU := hu.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  change divergence (fun y => (p ∘ Prod.mk t) y • (u ∘ Prod.mk t) y) x =
    p (t,x)*divergence (u ∘ Prod.mk t) x+fderiv ℝ p (t,x) (0,u (t,x))
  rw [divergence_scalar_velocity hP.differentiableAt hU.differentiableAt,hP.fderiv]
  rfl

private theorem spatialDivergence_test_sub {u w : SpaceTime → Space} {z : SpaceTime}
    (hu : DifferentiableAt ℝ u z) (hw : DifferentiableAt ℝ w z) :
    spatialDivergence (u-w) z = spatialDivergence u z-spatialDivergence w z := by
  simp only [spatialDivergence,divergence_spatial_eq (hu.sub hw),
    divergence_spatial_eq hu,divergence_spatial_eq hw,fderiv_sub hu hw,
    sub_apply,PiLp.sub_apply,Finset.sum_sub_distrib]

set_option maxHeartbeats 4100000 in
theorem spatialDivergence_gradientTransportTest_of_contDiffTwo {O : Set SpaceTime} (hO : IsOpen O)
    {v φ : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v O) (hφ : ContDiffOn ℝ 2 φ O) :
    EqOn (spatialDivergence (gradientTransportTest v φ)) (timePartial (spatialDivergence φ)) O := by
  let γ := spatialDivergence v
  have hBg : EqOn (materialDerivative v (1 : SpaceTime → ℝ))
      (fun z => (γ z-spatialDivergence v z)*(1 : SpaceTime → ℝ) z) O := by
    intro z _
    simp [materialDerivative,γ]
  have hD := divergence_mass_displacement_of_contDiffTwo hO (contDiffOn_const (c := (1:ℝ))) hv hφ hBg
  let G (z : SpaceTime) := transportTest v φ z-velocityJacobian v z (φ z)
  let P := spatialDivergence φ
  let J (z : SpaceTime) := P z • v z
  have hEq : EqOn (spatialDivergence G)
      (fun z => materialDerivative v P z+spatialDivergence v z*P z) O := by
    simpa only [Pi.one_apply,one_smul,G,P,γ,transportTest] using hD
  have hP : ContDiffOn ℝ 1 P O := spatialDivergence_contDiffOn_one_of_two hO hφ
  have hv₁ : ContDiffOn ℝ 1 v O := hv.of_le (by norm_num)
  have hφ₁ : ContDiffOn ℝ 1 φ O := hφ.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 G O :=
    ((materialDerivative_contDiffOn_one_of_two hO hv₁ hφ).add
      ((spatialDivergence_contDiffOn_one_of_two hO hv).smul hφ₁)).sub
        ((velocityJacobian_contDiffOn_one_of_two hO hv).clm_apply hφ₁)
  intro z hz
  have hN := hO.mem_nhds hz
  have hDz := (hG.contDiffAt hN).differentiableAt (by simp)
  have hJz : DifferentiableAt ℝ J z := ((hP.smul hv₁).contDiffAt hN).differentiableAt (by simp)
  have hProd := spatialDivergence_test_product (p := P) (u := v)
    ((hP.contDiffAt hN).differentiableAt (by simp)) ((hv.contDiffAt hN).differentiableAt (by norm_num))
  change spatialDivergence J z = _ at hProd
  change spatialDivergence (G-J) z = timePartial P z
  rw [spatialDivergence_test_sub hDz hJz,hEq hz,hProd]
  unfold materialDerivative timePartial
  change fderiv ℝ P z (1,v z)+spatialDivergence v z*P z-
    (P z*spatialDivergence v z+fderiv ℝ P z (0,v z)) = fderiv ℝ P z (1,0)
  rw [show ((1,v z):SpaceTime) = (1,0)+(0,v z) by simp,map_add]
  ring

theorem spatialDivergence_gradientTransportTest {O : Set SpaceTime} (hO : IsOpen O)
    {v φ : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v O) (hφ : ContDiffOn ℝ ∞ φ O) :
    EqOn (spatialDivergence (gradientTransportTest v φ)) (timePartial (spatialDivergence φ)) O :=
  spatialDivergence_gradientTransportTest_of_contDiffTwo hO
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hφ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))

end ChaplyginBlowup.Acoustic
