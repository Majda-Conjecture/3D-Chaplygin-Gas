import ChaplyginBlowup.OuterSeedFirstRayLongitudinalCoefficients
import ChaplyginBlowup.FirstPacketParentHessianBudget
import ChaplyginBlowup.FirstPacketLowSpatialInputs

/-! Read the two spatial orders required by the finite enthalpy formula from
the actual parent sound and its own inverse-flow phase on the closed interval. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12500000 in
theorem exists_first_ray_parent_sound_and_phase_spatial_price :
    ∃ Csp : ℝ, 0 ≤ Csp ∧
      ∀ {μ S ℓ K R Bs Bt : ℝ} {u : Flow} (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
        1 ≤ K → 1 ≤ R → 0 ≤ Bs → 0 ≤ Bt →
        let T := S/μ
        let I := Icc (0:ℝ) T
        let slab := I ×ˢ (univ : Set Space)
        let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
        let φ (w : SpaceTime) := innerSL ℝ n₀ (Y w)
        let c (w : SpaceTime) := (u.ρ w.1 w.2)⁻¹
        let W (w : SpaceTime) : SoundState := (u.v w.1 w.2,c w)
        let Λ := 1+Real.log (1+T)+Real.log K+Bs+Bt
        let E := Real.exp (Csp*Λ)
        WeightedSeedStateClass u T (5/4) R Bs → ContDiffOn ℝ ∞ W slab →
        FirstOuterRayVelocityNormalTimeClass ray Bt →
        (∀ (t : I) x i, 1 ≤ i → i ≤ 2 →
          ‖iteratedFDeriv ℝ i (fun y : Space => (y,φ (t,y))) x‖ ≤ E^i) ∧
        ∀ (t : I) x, |c (t,x)| ≤ E ∧ ‖gradient (fun y => c (t,y)) x‖ ≤ E ∧
          ‖fderiv ℝ (gradient (fun y => c (t,y))) x‖ ≤ E := by
  obtain ⟨C,hC,classes⟩ := exists_first_ray_longitudinal_coefficient_class
  let Csp : ℝ := 1+(2:ℝ)^16*C+Real.log 4
  have hSp : 0 ≤ Csp := by dsimp only [Csp]; positivity
  refine ⟨Csp,hSp,?_⟩
  intro μ S ℓ K R Bs Bt u ray hK hR hBs hBt T I slab Y φ c W Λ E state smooth times
  obtain ⟨H,r,A,hH,hr,hA,cost,_,cJets,mJets,_⟩ := classes ray hK hR hBs hBt state smooth times
  have hΛ : 1 ≤ Λ := by
    dsimp only [Λ]
    linarith only [Real.log_nonneg (le_add_of_nonneg_right ray.time_pos.le),Real.log_nonneg hK,hBs,hBt]
  have parent : H*weight 2 A r ≤ E := first_packet_parent_order_two_cost (L := 1) hH hr le_rfl hΛ
    (by simpa only [Real.log_one,add_zero] using cost)
  have oneE : 1 ≤ E := Real.one_le_exp (mul_nonneg hSp (zero_le_one.trans hΛ))
  have phase : max 1 (H*weight 1 A r) ≤ E := max_le oneE
    ((mul_le_mul_of_nonneg_left (weight_mono_order hA hr (by decide : 1 ≤ 2)) (zero_le_one.trans hH)).trans parent)
  obtain ⟨sφ,sm,_,derivative,_,_,_⟩ := ray.closed_material_phase n₀
  obtain ⟨graph,sound⟩ := closed_parent_hessian_spatial_inputs ray.time_pos hA hr (zero_le_one.trans hH)
    (zero_le_one.trans hH) cJets mJets smooth.snd sφ sm derivative
  refine ⟨fun t x i hi h₂ => (graph t x i hi h₂).trans (pow_le_pow_left₀
    (zero_le_one.trans (le_max_left _ _)) phase i),?_⟩
  exact fun t x => ⟨(sound t x).1.trans parent,(sound t x).2.1.trans parent,(sound t x).2.2.trans parent⟩

end ChaplyginBlowup.Seed
