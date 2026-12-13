import ChaplyginBlowup.FirstPacketScheduledVelocityGradient
import ChaplyginBlowup.FirstPacketPrincipalVelocityGradient
import ChaplyginBlowup.ExactPacketSpatialVelocityGradient
import ChaplyginBlowup.FirstChildGlobalSeedGradientScale
import ChaplyginBlowup.FirstPacketClosedSolutionOnExactFlow
import ChaplyginBlowup.FirstPacketExactOuterChildOnRay
import ChaplyginBlowup.OuterMachQuarterFrequency

/-! The full first corrected child and its own finite packet on their
common closed physical slab. Both matrix norms use one slow error. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

def FirstChildSpatialVelocityGradient {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v))
    (child : ExactOuterLayer μ z 1) (a : SpaceTime → Space) : Prop :=
  ∀ (t : Icc (0:ℝ) (S/μ)) (x : Space),
    let J := velocityJacobian (Function.uncurry child.flow.v) (t,x)
    let B := velocityJacobian (Function.uncurry old.flow.v) (t,x)
    let fast := ray.principalVelocityGradient (outerLayerFrequency z 0) a (t,x)
    let E := μ⁻¹ • (J-B-fast)
    ‖E‖ ≤ (outerLayerFrequency z 0)^(-(1/4):ℝ) ∧
      spatialMatrixFrobeniusNorm E ≤ (outerLayerFrequency z 0)^(-(1/4):ℝ) ∧
      μ⁻¹ • J = μ⁻¹ • B+μ⁻¹ • fast+E ∧
      ‖μ⁻¹ • J‖ ≤ (64*Real.exp 6+3)*outerShearSize z 1 ∧
      spatialMatrixFrobeniusNorm (μ⁻¹ • J) ≤ 2*((64*Real.exp 6+3)*outerShearSize z 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 20000000 in
theorem eventually_first_corrected_child_spatial_velocity_gradient
    (N : ℕ) (hN : 1 ≤ N) {Rm L Cf Cw price : ℝ} (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let G := 1+(1+Rm)*Real.log (X^L)
      let ℓ := Real.exp (-8*z)
      let K := Real.exp (Cf*G)
      ∀ {old : ExactOuterLayer μ z 0} (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v))
        (hμ : 0 < μ) {Rseed R : ℝ} {hf : 1 ≤ outerLayerFrequency z 0} {hR : 1 ≤ R}
        {q bLin b : ℕ} {hb : 6 ≤ b} {Rmean U Pparent P₀ Yquarter ε Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
        {child : ExactOuterLayer μ z 1},
        1 ≤ q → T ≤ 6*X^(-(498:ℝ))/μ → U ≤ price*z → ray.data.Θ ≤ 4*X^2 →
        ray.data.σ = Real.sqrt ((X^2)⁻¹) → ray.data.hchild = outerShearSize z 1 →
        WeightedSeedStateClass old.flow T (5/4) Rseed (Cw*G) →
        IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter ε X Ch
          εsolver Csolver Bphys γ Cq Dq child →
        ∃ (a : SpaceTime → Space) (V : ℕ → SoundProfile),
          FirstOuterPacketLeadingProfilesOn ray (fun w => (old.flow.ρ w.1 w.2)⁻¹) N a V ∧
            FirstChildSpatialVelocityGradient ray child a := by
  have finite := eventually_first_packet_finite_velocity_gradient_at_mach N hN (Cprofile := price) hRm hL hCf
  have base := eventually_first_parent_gradient_below_new_shear hRm hL Cw
  have quarter := eventually_outer_quarter_frequency_pays_mach_inverse
    (mul_pos hRm (zero_lt_one.trans_le hL)) (zero_lt_one : (0:ℝ) < 1)
  filter_upwards [finite,base,quarter] with μ cap parent frequency
  intro X z S T G ℓ K old ray hμ Rseed R hf hR q bLin b hb Rmean U Pparent P₀ Yquarter ε Ch εsolver
    Csolver Bphys γ Cq Dq child hq inside coeff theta sigma height weighted selected
  let freq := outerLayerFrequency z 0
  let Y := Real.exp (z^(3/2:ℝ)/4)
  obtain ⟨mach,oneY,scale,_,eight⟩ := frequency 0
  have four : 4 ≤ Y := (by norm_num : (4:ℝ) ≤ 8).trans ((div_le_one (zero_lt_one.trans_le oneY)).mp eight)
  have oneA : 1 ≤ outerShearSize z 1 := Real.one_le_exp (Real.rpow_nonneg (Real.rpow_nonneg hμ.le _) _)
  have unitError : freq^(-(1/4):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hf (by norm_num)
  obtain ⟨_,_,_,_,_,_,_,_,prepared⟩ := selected
  obtain ⟨_,_,_,_,_,_,a,V,leading,hg,_,P,_,_,cost,atSum,_,_,_,phase⟩ := prepared
  have finiteAt := cap ray inside theta sigma height leading P cost coeff
    (fun t => ⟨mul_pos leading.1 (hg t).1,(hg t).2⟩)
  obtain ⟨_,_,_,_,smooth,_⟩ := phase (freq := freq) (zero_lt_one.trans_le hf).ne'
  obtain ⟨correction,same,order⟩ := atSum.2.closed_newton_solution_on_field
  refine ⟨a,V,leading,?_⟩
  unfold FirstChildSpatialVelocityGradient
  intro t x J B fast E
  obtain ⟨tail,principal⟩ := finiteAt t x
  have actual := correction.slow_velocity_gradient_from_finite_packet hq order smooth hμ four scale mach
    (Function.uncurry old.flow.v) t x fast tail
  rw [same] at actual
  change ‖E‖ ≤ freq^(-(1/4):ℝ) ∧ spatialMatrixFrobeniusNorm E ≤ freq^(-(1/4):ℝ) ∧
    μ⁻¹ • J = μ⁻¹ • B+μ⁻¹ • fast+E at actual
  have oldBound : ‖μ⁻¹ • B‖ ≤ outerShearSize z 1 := parent weighted t x
  change ‖fast‖ ≤ (64*Real.exp 6+1)*μ*outerShearSize z 1 at principal
  have fastBound : ‖μ⁻¹ • fast‖ ≤ (64*Real.exp 6+1)*outerShearSize z 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    calc
      _ ≤ μ⁻¹*((64*Real.exp 6+1)*μ*outerShearSize z 1) := mul_le_mul_of_nonneg_left principal (inv_nonneg.mpr hμ.le)
      _ = _ := by rw [mul_comm (64*Real.exp 6+1) μ,mul_assoc,← mul_assoc,inv_mul_cancel₀ hμ.ne',one_mul]
  have global : ‖μ⁻¹ • J‖ ≤ (64*Real.exp 6+3)*outerShearSize z 1 := calc
    _ = ‖μ⁻¹ • B+μ⁻¹ • fast+E‖ := congrArg norm actual.2.2
    _ ≤ ‖μ⁻¹ • B‖+‖μ⁻¹ • fast‖+‖E‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by nlinarith only [oldBound,fastBound,actual.1.trans unitError,oneA]
  exact ⟨actual.1,actual.2.1,actual.2.2,global,
    (spatialMatrixFrobeniusNorm_le_two_opNorm _).trans (mul_le_mul_of_nonneg_left global zero_le_two)⟩

end ChaplyginBlowup.Seed
