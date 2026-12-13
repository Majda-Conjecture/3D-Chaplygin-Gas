import ChaplyginBlowup.FirstPacketLeadingRadialAtScale

/-! Instantiate the first leading reserve using the actual exact seed's
Mach state bound and its original logarithmic particle-flow budget. -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic

/-- A single leading coefficient covers all actual first-profile
families on this ray and pays the original eighth radial reserve. -/
def FirstOuterRayLeadingRadialReserve
    {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (c : SpaceTime → ℝ) (ε : ℝ) : Prop :=
  let Ω := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
  let φ (q : SpaceTime) := innerSL ℝ
    (EulerPacketCrossProduct.cross (axis 0) (axis 1)) ((ray.maps q.1).symm q.2)
  let r := (ℓ/2)*K
  ∃ Alead : ℝ, 0 ≤ Alead ∧
    ENNReal.ofReal Alead*(ENNReal.ofReal (2*r)+
      (ENNReal.ofReal (S/μ))^(3/4:ℝ)*(ENNReal.ofReal (2*r))^(1/4:ℝ)) ≤ ENNReal.ofReal (ε/8) ∧
    ∀ (N : ℕ) (a : SpaceTime → Space) (V : ℕ → SoundProfile),
    FirstOuterPacketLeadingProfilesOn ray c N a V → ∀ θ q, q ∈ Ω →
      2*(|deriv (Angle.profile ℓ) θ| * ‖a q‖*‖fderivWithin ℝ φ Ω q‖) ≤ Alead

/-- The actual seed state supplies the velocity cap, and its logarithmic
flow budget supplies the polynomial cap. The original first-window
schedule supplies both time bounds; none is an independent fast estimate. -/
theorem eventually_first_outer_ray_radial_reserve_of_seed_state
    {Cflow Rm L Kstate ε : ℝ} (hCflow : 0 ≤ Cflow) (hRm : 0 ≤ Rm)
    (hL : 0 ≤ L) (hState : 0 ≤ Kstate) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let ℓ := Real.exp (-8*z)
      let G := 1+(1+Rm)*Real.log (X^L)
      let K := Real.exp (Cflow*G)
      ∀ {μ Tseed : ℝ} {f : Flow}, 0 < μ → μ ≤ 1 → S/μ ≤ Tseed →
      SeedMachStateBound Tseed μ Kstate f →
      ∀ ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun q => f.v q.1 q.2),
      ray.data.Θ ≤ 4*X^2 → ray.data.hchild = outerShearSize z 1 →
      FirstOuterRayLeadingRadialReserve ray (fun q => (f.ρ q.1 q.2)⁻¹) ε := by
  let B := max 1 (max (Real.exp Cflow) Kstate)
  let d := ⌈Cflow*(1+Rm)*L⌉₊
  filter_upwards [eventually_first_packet_leading_radial_reserve
    (show 1 ≤ B from le_max_left _ _) hε d,
    eventually_first_seed_ray_schedule 0 1 1 (by norm_num) 0] with X reserve schedule
  intro z S ℓ G K μ Tseed f hμ hμ₁ hWindow state ray hTheta hChild
  obtain ⟨hX,_,_,_,_,_,_,_,hStart,_,_,hS₁,_⟩ := schedule
  have hX₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 16).trans hX
  have flow : 1 ≤ K ∧ K ≤ B*X^d := by
    refine ⟨Real.one_le_exp (mul_nonneg hCflow (add_nonneg zero_le_one
      (mul_nonneg (by linarith only [hRm]) (Real.log_nonneg (Real.one_le_rpow hX₁ hL))))),?_⟩
    exact (firstSeedRay_label_bound_of_log_scale hX₁ Cflow Rm L (HLabel := K) le_rfl).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (pow_nonneg (zero_le_one.trans hX₁) _))
  have actual := reserve (Vcap := Kstate) ray hμ hμ₁ hS₁ flow.1 flow.2 hState
    ((show Kstate ≤ B from (le_max_right _ _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (one_le_pow₀ hX₁)))
    hTheta hStart hChild
  refine ⟨_,actual.1,actual.2.2.1,?_⟩
  refine fun N a V profiles => actual.2.2.2 profiles ?_
  exact fun q hq => (state ⟨q.1,⟨hq.1.1,hq.1.2.trans hWindow⟩⟩ q.2).1.trans
    (mul_le_of_le_one_right hState hμ₁)

end ChaplyginBlowup.Seed
