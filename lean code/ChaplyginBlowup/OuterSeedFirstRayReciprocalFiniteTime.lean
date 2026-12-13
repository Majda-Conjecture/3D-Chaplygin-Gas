import ChaplyginBlowup.OuterSeedFirstRayNormalFiniteTime
import ChaplyginBlowup.ProfilePhaseReciprocalBudget

/-! The inverse squared normal uses the nonvanishing margin of the
same physical ray and the actual closed time derivatives of that normal. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 7000000 in
/-- Read the reciprocal projection symbol from the actual closed normal.
One extra normal grade supplies the rate required by the Gram inverse. -/
theorem closed_normal_reciprocal_total_jets
    {T K H r A L : ℝ} {b : SpaceTime → Space} (hT : 0 < T) (N : ℕ)
    (hK : 0 < K) (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A) (hL : 1 ≤ L) :
    let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let inv (z : SpaceTime) := (⟪b z,b z⟫:ℝ)⁻¹
    let Hrate := H*L*((N:ℝ)+1)^2
    let radius := 2*r*(1+3*K^2*Hrate^2)
    let C := 2*K^2
    let J := 6*Hrate^2*((N:ℝ)+1)
    let L' := max L (1+9*C*J)
    ContDiffOn ℝ ∞ b slab → (∀ z ∈ slab, 1 ≤ K*‖b z‖) →
    ProfileTotalJetBound T b (N+1) 0 A r (fun j => H*profileTimeFactor L j) →
    ContDiffOn ℝ ∞ inv slab ∧
      ProfileTotalJetBound T inv (N+1) 0 A radius (fun j => C*profileTimeFactor L' j) := by
  intro slab inv Hrate radius C J L' hb hLow hB
  let I := Icc (0:ℝ) T
  let b₁ (z : SpaceTime) := derivWithin (fun t => b (t,z.2)) I z.1
  have hb₁ : ContDiffOn ℝ ∞ b₁ slab := by
    simpa only [iteratedDerivWithin_one] using profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hb 1
  have hRate (t : I) (x : Space) : HasDerivWithinAt (fun s => b (s,x)) (b₁ (t,x)) I (t:ℝ) := by
    have smooth := hb.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (show MapsTo (fun s : ℝ => (s,x)) I slab from fun s hs => ⟨hs,mem_univ _⟩)
    exact (smooth.differentiableOn (by simp) t t.property).hasDerivWithinAt
  have hHrate : H ≤ Hrate := by
    simpa only [Hrate,mul_assoc] using le_mul_of_one_le_right (zero_le_one.trans hH)
      (one_le_mul_of_one_le_of_one_le hL
        (one_le_pow₀ (n := 2) (le_add_of_nonneg_left (Nat.cast_nonneg N))))
  have hWiden : ProfileTotalJetBound T b N 0 A r (fun j => Hrate*profileTimeFactor L j) := by
    refine (show ProfileTotalJetBound T b N 0 A r (fun j => H*profileTimeFactor L j) from
      fun t j hj x m => hB t j (hj.trans (Nat.le_succ N)) x m).mono_budget (zero_le_one.trans hr) ?_
    exact fun j _ => mul_le_mul_of_nonneg_right hHrate (profileTimeFactor_nonneg (zero_le_one.trans hL) j)
  have hB₁ : ProfileTotalJetBound T b₁ N 1 A r (fun j => Hrate*profileTimeFactor L j) := by
    intro t j hj x m
    have hSlice : profileSlabTimeSlice T b₁ j t = profileSlabTimeSlice T b (j+1) t := by
      funext y
      change iteratedDerivWithin j (fun s => derivWithin (fun t => b (t,y)) I s) I t =
        iteratedDerivWithin (j+1) (fun s => b (s,y)) I t
      rw [iteratedDerivWithin_succ']
    rw [hSlice]
    have hBound := hB t (j+1) (Nat.succ_le_succ hj) x m
    have hCost : H*profileTimeFactor L (j+1) ≤ Hrate*profileTimeFactor L j := by
      have hj' : (j:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hj
      rw [profileTimeFactor_succ]
      calc
        _ = (H*L*((j:ℝ)+1)^2)*profileTimeFactor L j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj' 2) (by positivity))
          (profileTimeFactor_nonneg (zero_le_one.trans hL) j)
    have hOrder : m+(j+1)+0 = m+j+1 := by omega
    rw [hOrder] at hBound
    exact hBound.trans (mul_le_mul_of_nonneg_right hCost (by unfold weight; positivity))
  exact profile_phaseReciprocal_totalJetBound hT b b₁ N hA (zero_lt_one.trans_le hr)
    ((zero_le_one.trans hH).trans hHrate) (zero_le_one.trans hL) hK hb hb₁ hRate hLow hWiden hB₁

/-- Read the reciprocal projection symbol from the original first ray. -/
theorem FirstOuterRayPhysicalFlow.phase_normal_reciprocal_total_jets
    {μ S ℓ K H r A L : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (N : ℕ)
    (hK : 0 < K) (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A) (hL : 1 ≤ L) :
    let T := S/μ
    let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let b (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
    let inv (z : SpaceTime) := (⟪b z,b z⟫:ℝ)⁻¹
    let Hrate := H*L*((N:ℝ)+1)^2
    let radius := 2*r*(1+3*K^2*Hrate^2)
    let C := 2*K^2
    let J := 6*Hrate^2*((N:ℝ)+1)
    let L' := max L (1+9*C*J)
    ProfileTotalJetBound T b (N+1) 0 A r (fun j => H*profileTimeFactor L j) →
    ContDiffOn ℝ ∞ inv slab ∧
      ProfileTotalJetBound T inv (N+1) 0 A radius (fun j => C*profileTimeFactor L' j) := by
  intro T slab Y b inv Hrate radius C J L' hB
  apply closed_normal_reciprocal_total_jets ray.time_pos N hK hH hr hA hL ray.phase_normal_eulerian_rate.1 _ hB
  intro z hz
  have h := mul_le_mul_of_nonneg_left (ray.closed_phase_normal_bounds hK ⟨z.1,hz.1⟩ z.2).1 hK.le
  rwa [mul_inv_cancel₀ hK.ne'] at h

end ChaplyginBlowup.Seed
