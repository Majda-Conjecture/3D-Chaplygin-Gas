import ChaplyginBlowup.SecondPacketClosedRadialInputs
import ChaplyginBlowup.FirstChildSecondAmplitudeLabelBounds
import ChaplyginBlowup.SecondPacketParentMeasuredInverse
import ChaplyginBlowup.SoundProfilePrimitiveLogBudget

/-! The low inverse constants are bounded on the actual second window.
The parameter involves only fixed low grades of the same parent. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Helmholtz

/-- The physical Jacobian bound is the scaled bound of the same slow
ray, without further assumptions on the open time collar. -/
theorem FirstChildSecondCenterData.inverse_velocity_jacobian_bound
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    ∀ v : SpaceTime → Space,
      EqOn v (Function.uncurry child.flow.v) (I ×ˢ (univ : Set Space)) →
      ∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ μ*secondPacketLowCoefficientCap μ z Cnext := by
  intro T I v same t x
  let y := (Φ t).symm x
  have hτ : μ*(t:ℝ) ∈ Icc 0 (μ*T) :=
    ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
  have scaled : μ • slowParticleVelocityGradient μ child.flow Φ (μ*t,y) =
      velocityJacobian v (t,x) := by
    rw [slowParticleVelocityGradient_eq_scaled,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    change fderiv ℝ (child.flow.v (μ*(t:ℝ)/μ)) (Φ (μ*(t:ℝ)/μ) y) = fderiv ℝ (fun a => v (t,a)) x
    rw [show μ*(t:ℝ)/μ = t by field_simp [hμ.ne'],(Φ t).apply_symm_apply x,
      eq_spatial_slice_of_eqOn same t.property]
    rfl
  rw [← scaled,norm_smul,Real.norm_of_nonneg hμ.le]
  exact mul_le_mul_of_nonneg_left (((center.1.low_label_coefficients hμ window) (μ*t) hτ).1 y).2.2.1 hμ.le

set_option maxRecDepth 13000 in
set_option maxHeartbeats 17500000 in
/-- A common (P) for the first spatial inverse slots and the radius
choice, using only the actual time, low geometry and low measured trace.
The signed gap remains the factor from this parent. -/
theorem FirstChildSecondCenterData.closed_inverse_low_parameters
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {C E K k : ℝ} {bLin : ℕ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hE : 0 ≤ E) :
    let T := child.nextPacketStop
    let hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    let I := Icc (0:ℝ) T
    let κ := 1-k*T^2/Real.pi^2
    let J := μ*secondPacketLowCoefficientCap μ z Cnext
    let P := 2+(1+T+T⁻¹)+C+massEstimateConstant+2*J+K+E
    (1/2:ℝ) ≤ κ →
    ∀ (A : ClosedSoundVelocityRepresentatives hT (1/2)
      (fun p : SpaceTime => (child.flow.ρ p.1 p.2)⁻¹) (Function.uncurry child.flow.v))
      (Bg : List Space → Trace T EnergySpace),
    (∀ (t : I) x, ‖A.V (t,x)‖ ≤ 1) →
    weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ E →
    let Kv := lpNorm (velocityJacobian A.V) ⊤ (slabVolume T)
    2 ≤ P ∧ 1+T+T⁻¹ ≤ P ∧ T ≤ P ∧ T/Real.pi ≤ P ∧
      C ≤ P ∧ massEstimateConstant ≤ P ∧ (1/2:ℝ)⁻¹ ≤ P ∧ κ⁻¹ ≤ P ∧
      (∀ᵐ w ∂slabVolume T, ‖A.V w‖ ≤ P ∧ ‖velocityJacobian A.V w‖ ≤ P) ∧
      Kv ≤ P ∧ 2*Kv ≤ P ∧ K ≤ P ∧
      weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ 2*P := by
  intro T hT I κ J P hκ A Bg vel low
  have hJ : 0 ≤ J := by unfold J secondPacketLowCoefficientCap; positivity
  have hp := massEstimateConstant_pos
  have invTime : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have twoP : 2 ≤ P := by dsimp only [P]; linarith only [hT.le,invTime,hC,hp,hJ,hK,hE]
  have timeP : 1+T+T⁻¹ ≤ P := by dsimp only [P]; linarith only [hC,hp,hJ,hK,hE]
  have TP : T ≤ P := by linarith only [timeP,invTime]
  have κP : κ⁻¹ ≤ P :=
    (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hκ).trans (by norm_num; exact twoP)
  have jac := center.inverse_velocity_jacobian_bound hμ window A.V A.velocity_agree
  have ae : ∀ᵐ w ∂slabVolume T, ‖A.V w‖ ≤ 1 ∧ ‖velocityJacobian A.V w‖ ≤ J :=
    ae_slab_of_forall_interior (T := T) fun p hp => ⟨vel ⟨p.1,Ioo_subset_Icc_self hp.1⟩ p.2,
      jac ⟨p.1,Ioo_subset_Icc_self hp.1⟩ p.2⟩
  have twoJ : 2*J ≤ P := by dsimp only [P]; linarith only [hT.le,invTime,hC,hp,hK,hE]
  have jacLp : lpNorm (velocityJacobian A.V) ⊤ (slabVolume T) ≤ J := by
    classical
    by_cases h : AEStronglyMeasurable (velocityJacobian A.V) (slabVolume T)
    · simpa only [lpNorm,if_pos h,eLpNorm_exponent_top,ENNReal.toReal_ofReal hJ] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound (ae.mono fun _ h => h.2))
    · simpa only [lpNorm,if_neg h] using hJ
  have jP : J ≤ P := by linarith only [twoJ,hJ]
  refine ⟨twoP,timeP,TP,?_,?_,?_,by norm_num; exact twoP,κP,
    ae.mono (fun _ h => ⟨h.1.trans (one_le_two.trans twoP),h.2.trans jP⟩),
    jacLp.trans jP,?_,?_,?_⟩
  · exact (div_le_self hT.le ((by norm_num : (1:ℝ) ≤ 3).trans Real.pi_gt_three.le)).trans TP
  · dsimp only [P]; linarith only [hT.le,invTime,hp,hJ,hK,hE]
  · dsimp only [P]; linarith only [hT.le,invTime,hC,hJ,hK,hE]
  · linarith only [jacLp,twoJ]
  · dsimp only [P]; linarith only [hT.le,invTime,hC,hp,hJ,hE]
  · apply low.trans
    dsimp only [P]
    linarith only [hT.le,invTime,hC,hp,hJ,hK,hE]

end ChaplyginBlowup.Seed
