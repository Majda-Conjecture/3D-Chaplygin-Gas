import ChaplyginBlowup.AcousticWeakBalanceC1Test
import ChaplyginBlowup.CoupledEnergyRepresentation
import ChaplyginBlowup.AcousticCoupledStrong
import ChaplyginBlowup.AcousticCommutatorPotentials

/-! Convert the actual weak density correction to the sound-speed
correction used in the symmetric Newton equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 7200000 in
/-- The scalar part of the same original weak pair, in sound-speed
coordinates. The divergence source includes the two exact coefficient
terms. Only a first joint derivative of the background sound speed is used. -/
theorem IsWeakChaplyginPair.soundSpeed_weakBalance
    {T : ℝ} {c p f : SpaceTime → ℝ} {v w F : SpaceTime → Space}
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F p w)
    (hc : ContDiffOn ℝ 1 c (Prod.fst ⁻¹' Ioo 0 T))
    (hc₀ : ∀ z : SpaceTime, z.1 ∈ Ioo 0 T → c z ≠ 0)
    (hp : LocallyIntegrableOn p (Prod.fst ⁻¹' Ioo 0 T) volume)
    (hFlux : LocallyIntegrableOn (fun z => vectorFlux (c z) (v z) (w z) (p z))
      (Prod.fst ⁻¹' Ioo 0 T) volume)
    (hSource : LocallyIntegrableOn (fun z => (c z)⁻¹^2*f z+
      2*(spatialDivergence v z-materialDerivative v c z/c z)*p z)
      (Prod.fst ⁻¹' Ioo 0 T) volume) :
    let σ (z : SpaceTime) := c z^2*p z
    WeakBalanceOn (Ioo 0 T) σ (fun z => c z • w z-σ z • v z)
      (fun z => f z+2*(spatialDivergence v z*σ z-⟪spatialGradient c z,w z⟫)) := by
  intro σ
  let S : Set SpaceTime := Prod.fst ⁻¹' Ioo 0 T
  let a (z : SpaceTime) := c z^2
  let A (z : SpaceTime) := vectorFlux (c z) (v z) (w z) (p z)
  let b (z : SpaceTime) := (c z)⁻¹^2*f z+
    2*(spatialDivergence v z-materialDerivative v c z/c z)*p z
  have hO : IsOpen S := isOpen_Ioo.preimage continuous_fst
  have hSquare : ContDiffOn ℝ 1 a S := hc.pow 2
  have hWeak : WeakBalanceOn (Ioo 0 T) p A b := hPair.1
  have hInside : ∀ᵐ z : SpaceTime ∂((TimeSobolev.timeMeasure T).prod (volume : Measure Space)),
      z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) :=
    ae_on_time_cylinder measurableSet_Ioo (ae_timeInterior T)
  apply (hWeak.mul_coefficient_contDiffOne isOpen_Ioo hp hFlux hSource hSquare).congr_slab
    EventuallyEq.rfl
  · filter_upwards [hInside] with z hz
    have hn := hc₀ z hz.1
    change c z^2 • vectorFlux (c z) (v z) (w z) (p z) = c z • w z-σ z • v z
    rw [vectorFlux,smul_sub,smul_smul,smul_smul]
    have hInv : c z^2*(c z)⁻¹ = c z := by field_simp
    rw [hInv]
  · filter_upwards [hInside] with z hz
    have hz' : z ∈ S := hz.1
    have hn := hc₀ z hz.1
    have hC := (hc.contDiffAt (hO.mem_nhds hz')).differentiableAt one_ne_zero
    have hDF : fderiv ℝ a z = (2*c z) • fderiv ℝ c z := by
      have h := fderiv_fun_mul hC hC
      rw [← two_smul ℝ (c z • fderiv ℝ c z),smul_smul,two_mul] at h
      simpa only [a,pow_two,two_mul] using h
    have hTime : timePartial a z = (2*c z)*timePartial c z := by
      simp only [timePartial,hDF,smul_apply,smul_eq_mul]
    have hGrad : spatialGradient a z = (2*c z) • spatialGradient c z := by
      apply ext_inner_right ℝ
      intro e
      have ha : DifferentiableAt ℝ a z := hC.pow 2
      rw [spatialGradient_inner ha, real_inner_smul_left,spatialGradient_inner hC,hDF,
        smul_apply,smul_eq_mul]
    change a z*b z+timePartial a z*p z-⟪spatialGradient a z,A z⟫ = _
    rw [hTime,hGrad,real_inner_smul_left,show A z = vectorFlux (c z) (v z) (w z) (p z) from rfl,
      vectorFlux,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    dsimp only [a,b,σ]
    rw [materialDerivative_scalar (v := v) hC,real_inner_comm (spatialGradient c z) (v z)]
    field_simp [hn]
    ring

end ChaplyginBlowup.Acoustic
