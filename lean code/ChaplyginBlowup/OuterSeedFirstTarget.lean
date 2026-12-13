import ChaplyginBlowup.OuterExactLayerHistory
import ChaplyginBlowup.SeedRadialBaseCutoff
import ChaplyginBlowup.NewtonianPoisson

/-! The initial delay uses the true derivative at zero of the compact
seed base field and the two prescribed initial directions. -/

noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

structure ExactOuterLayer.IsManuscriptSeed {μ z : ℝ} (L : ExactOuterLayer μ z 0) : Prop where
  target : L.target = 0
  parent : L.parentGradient = fderiv ℝ (Seed.seedBaseField (outerFrameScale z 0)) 0
  normal : L.normal = axis 0
  amplitude : L.amplitudeDirection = axis 1

theorem ExactOuterLayer.IsManuscriptSeed.frame_coefficients {μ z : ℝ}
    {L : ExactOuterLayer μ z 0} (h : L.IsManuscriptSeed) :
    L.coupling = 1 ∧ L.tilt = ((outerFrameScale z 0)^2)⁻¹ := by
  let X := outerFrameScale z 0
  have hM : L.parentGradient = Seed.baseMatrix X := h.parent.trans (Seed.seedBaseField_center X).1
  have hCross : EulerPacketCrossProduct.cross (axis 0) (axis 1) = axis 2 := by
    ext i
    fin_cases i <;> norm_num [EulerPacketCrossProduct.cross,cross_apply,axis,PiLp.single_apply,Pi.single_apply,
      show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide] <;> rfl
  have h₁ : L.coupling = 1 := by
    rw [ExactOuterLayer.coupling,hM,h.normal,h.amplitude]
    change ⟪axis 0,Seed.baseMatrix X (axis 1)⟫ = 1
    rw [real_inner_comm,Newtonian.inner_axis]
    norm_num [Seed.base_apply,axis,PiLp.single_apply,PiLp.smul_apply]
  refine ⟨h₁,?_⟩
  rw [ExactOuterLayer.tilt,h₁,div_one,hM,h.normal,h.amplitude]
  change ⟪EulerPacketCrossProduct.cross (axis 0) (axis 1),Seed.baseMatrix X (axis 1)⟫ = _
  rw [hCross,real_inner_comm,Newtonian.inner_axis]
  norm_num [Seed.base_apply,axis,PiLp.single_apply,PiLp.smul_apply,X] <;> rfl

theorem ExactOuterLayer.IsManuscriptSeed.first_target_clock {μ z : ℝ}
    {L : ExactOuterLayer μ z 0} (h : L.IsManuscriptSeed) (hz : 0 < z) :
    L.target+(outerFrameScale z 1/Real.sqrt (L.tilt*L.coupling*outerShearSize z 0))/μ =
      outerSlowWidth z 0/μ := by
  let X := z^4
  have hX : 0 < X := pow_pos hz _
  obtain ⟨hc,ht⟩ := h.frame_coefficients
  rw [h.target,zero_add,hc,ht]
  change (X/Real.sqrt ((X^2)⁻¹*1*X^1000))/μ = (X^498)⁻¹/μ
  have hProd : (X^2)⁻¹*1*X^1000 = (X^499)^2 := by
    rw [mul_one,show X^1000 = X^2*(X^499)^2 by ring,← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hX.ne'),one_mul]
  rw [hProd,Real.sqrt_sq (pow_nonneg hX.le _)]
  congr 1
  rw [show X^499 = X^498*X from pow_succ X 498]
  field_simp [hX.ne']

theorem ExactOuterLayerUpdate.first_physical_target {μ z K cost : ℝ} {q : ℕ}
    {L : ExactOuterLayer μ z 0} {L' : ExactOuterLayer μ z 1} (step : ExactOuterLayerUpdate q K cost L L')
    (h : L.IsManuscriptSeed) (hz : 0 < z) : L'.target = outerSlowWidth z 0/μ :=
  step.nextTarget.trans (h.first_target_clock hz)

end ChaplyginBlowup.Acoustic
