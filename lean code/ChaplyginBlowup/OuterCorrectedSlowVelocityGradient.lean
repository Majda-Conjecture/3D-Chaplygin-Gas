import ChaplyginBlowup.SeedCorrectedPhysicalFirstDerivatives
import ChaplyginBlowup.OuterClosedJointCoefficientExtension
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement
import ChaplyginBlowup.PhysicalGradientFrobenius
import ChaplyginBlowup.OuterScaleWidths

/-! A layer-independent constant for the full slow velocity gradient.
The doubling of the shear absorbs the preceding layer, and the Newton
error is taken on the same closed physical slices as the finite sum. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

def outerPacketVelocityGradientCost : ℝ := 4*(64*Real.exp 6+1)+8

theorem outerPacketVelocityGradientCost_pos : 0 < outerPacketVelocityGradientCost := by
  unfold outerPacketVelocityGradientCost
  positivity

def OuterClosedSlowVelocityGradient (μ T shear : ℝ) (f : Flow) : Prop :=
  ∀ (t : Icc (0:ℝ) T) x,
    let M := μ⁻¹ • fderiv ℝ (f.v t) x
    ‖M‖ ≤ outerPacketVelocityGradientCost*shear ∧
      spatialMatrixFrobeniusNorm M ≤ 2*(outerPacketVelocityGradientCost*shear)

/-- Read the finite and corrected gradients with one uniform constant, for
any packet with doubled shear and a frequency paying its Newton error. -/
theorem ClosedSeedNewtonSolution.slow_gradient_of_finite_cap
    {μ T R err prior shear priorCost : ℝ} {q : ℕ} {Z : SpaceTime → SoundState}
    (correction : ClosedSeedNewtonSolution Z T (5/4) R err q) (hq : 1 ≤ q)
    (smooth : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space)))
    (hμ : 0 < μ) (herr : err ≤ 1) (oldNon : 0 ≤ prior) (oldCost : priorCost ≤ outerPacketVelocityGradientCost)
    (doubled : 2*prior ≤ shear) (mach : μ⁻¹ ≤ shear)
    (finite : ∀ (v : SpaceTime → Space), ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ Z) (Icc 0 T ×ˢ univ) →
      ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
        ‖velocityJacobian v w‖ ≤ μ*(priorCost*prior)+2*(64*Real.exp 6+1)*μ*shear+1) :
    OuterClosedSlowVelocityGradient μ T shear correction.flow := by
  obtain ⟨v,hv,_,same⟩ := exists_joint_contDiffTwo_extension_of_closed_smooth correction.solves.positiveTime smooth.fst
  have measured := finite v hv same
  have Cnon := outerPacketVelocityGradientCost_pos.le
  have old : priorCost*prior ≤ outerPacketVelocityGradientCost*(shear/2) := mul_le_mul oldCost
    (by linarith only [doubled]) oldNon Cnon
  intro t x M
  let J := fderiv ℝ (correction.flow.v t) x
  let V := velocityJacobian (Prod.fst ∘ Z) (t,x)
  have finiteAt : ‖V‖ ≤ μ*(priorCost*prior)+2*(64*Real.exp 6+1)*μ*shear+1 := by
    have h := measured (t,x) ⟨t.2,mem_univ x⟩
    simpa only [V,velocityJacobian,eq_spatial_slice_of_eqOn same t.2,Function.comp_apply] using h
  have weight : 1 ≤ conjugatingWeight (5/4) R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have error : ‖J-V‖ ≤ 3*err := (le_mul_of_one_le_left (norm_nonneg _) weight).trans
    (((correction.first_physical_jet_errors hq smooth).1 t x).1)
  have size : ‖J‖ ≤ μ*(priorCost*prior)+2*(64*Real.exp 6+1)*μ*shear+4 := by
    calc
      _ = ‖(J-V)+V‖ := by rw [sub_add_cancel]
      _ ≤ ‖J-V‖+‖V‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [error,finiteAt,herr]
  have bound : ‖M‖ ≤ outerPacketVelocityGradientCost*shear := calc
    _ = μ⁻¹*‖J‖ := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    _ ≤ μ⁻¹*(μ*(priorCost*prior)+2*(64*Real.exp 6+1)*μ*shear+4) :=
      mul_le_mul_of_nonneg_left size (inv_nonneg.mpr hμ.le)
    _ = priorCost*prior+2*(64*Real.exp 6+1)*shear+4*μ⁻¹ := by field_simp [hμ.ne']
    _ ≤ outerPacketVelocityGradientCost*(shear/2)+2*(64*Real.exp 6+1)*shear+4*shear := by
      linarith only [old,mach]
    _ = _ := by unfold outerPacketVelocityGradientCost; ring
  exact ⟨bound,(spatialMatrixFrobeniusNorm_le_two_opNorm M).trans (mul_le_mul_of_nonneg_left bound zero_le_two)⟩

/-- One initial Mach gate pays both gradient allowances at every
positive activation, uniformly in the layer number. -/
theorem outer_positive_slow_gradient_scales {μ z : ℝ} (hz : 3 ≤ z)
    (mach : μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4)) (j : ℕ) :
    2*outerShearSize z (j+1) ≤ outerShearSize z (j+2) ∧ μ⁻¹ ≤ outerShearSize z (j+2) := by
  have one : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 3).trans hz
  have large : z ≤ outerFastScale z j := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (le_self_pow₀ (one.trans ih) (by decide : (2:ℕ) ≠ 0))
  let y := outerFastScale z j
  have three : 3 ≤ y := hz.trans large
  have non : 0 ≤ y := zero_le_one.trans (one.trans large)
  have diff : 2 ≤ Real.exp (y^2-y) := calc
    _ ≤ 1+(y^2-y) := by nlinarith only [mul_nonneg (sub_nonneg.mpr three) non,three]
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (y^2-y)
  refine ⟨(mul_le_mul_of_nonneg_right diff (Real.exp_nonneg y)).trans_eq ?_,mach.trans (Real.exp_le_exp.mpr ?_)⟩
  · change Real.exp (y^2-y)*Real.exp y = Real.exp (y^2)
    rw [← Real.exp_add,sub_add_cancel]
  · change z^(3/2:ℝ)/4 ≤ y^2
    have h : z^(3/2:ℝ) ≤ z^2 := by
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (3/2:ℝ) ≤ 2)
    exact (div_le_self (Real.rpow_nonneg (zero_le_one.trans one) _) (by norm_num : (1:ℝ) ≤ 4)).trans
      (h.trans (pow_le_pow_left₀ (zero_le_one.trans one) large 2))

end ChaplyginBlowup.Seed
