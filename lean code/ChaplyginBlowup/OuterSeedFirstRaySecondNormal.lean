import ChaplyginBlowup.OuterSeedFirstRayTimeTensorClass
import ChaplyginBlowup.OuterSeedFirstPacketVelocityWords
import ChaplyginBlowup.ProfileTotalJetLinearAlgebra
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime

/-! Close the second Eulerian time grade of the actual phase normal
with the differential equation of that same transported covector. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)
local notation "Op" => Space →L[ℝ] Space

set_option maxHeartbeats 10000000 in
/-- The original inverse-map normal has two closed time grades without
enlarging the spatial exponent or radius of its first rates. Each term
of the transport equation spends exactly one total derivative. -/
theorem FirstOuterRayVelocityNormalTimeClass.second_normal_total_jets
    {μ S ℓ K budget : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    (data : FirstOuterRayVelocityNormalTimeClass ray budget) :
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let b (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
      Real.log H+Real.log r+A ≤ Real.log 12+2*budget ∧
      ProfileTotalJetBound (S/μ) v 2 0 A r (fun _ => H) ∧
      ProfileTotalJetBound (S/μ) b 2 0 A r (fun _ => H) := by
  intro Y b
  rcases data with ⟨H,r,A,hH,hr,hA,hLog,hV,hB⟩
  let T := S/μ
  let I := Icc (0:ℝ) T
  let slab := I ×ˢ (univ : Set Space)
  have hT := ray.time_pos
  have hSlab : UniqueDiffOn ℝ slab := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hr₀ := zero_le_one.trans hr
  have hH₀ := zero_le_one.trans hH
  have flowRate := ray.phase_normal_eulerian_rate
  have hb : ContDiffOn ℝ ∞ b slab := flowRate.1
  have hv : ContDiffOn ℝ ∞ v slab := ray.smooth_velocity
  have asTotal {u : SpaceTime → Space} {N : ℕ} (hu : ContDiffOn ℝ ∞ u slab)
      (h : ∀ j ≤ N, ∀ n (t : I) x,
        ‖iteratedFDeriv ℝ n (fun y => orderedDerivativeWithin slab
          (List.replicate j ((1,0):SpaceTime)) u (t,y)) x‖ ≤ H*weight n A r) :
      ProfileTotalJetBound T u N 0 A r (fun _ => H) := by
    intro t j hj x m
    have he : profileSlabTimeSlice T u j t = fun y => orderedDerivativeWithin slab
        (List.replicate j ((1,0):SpaceTime)) u (t,y) :=
      funext fun y => (orderedDerivativeWithin_slab_timeSlice hT hu j t y).symm
    rw [he,Nat.add_zero]
    exact (h j hj m t x).trans
      (mul_le_mul_of_nonneg_left (weight_mono_order hA hr (Nat.le_add_right m j)) hH₀)
  have hTotV := asTotal hv hV
  have hTotB := asTotal hb hB
  let adj : Op →L[ℝ] Op :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  let L : Op →L[ℝ] Op := -adj
  let M := -(ContinuousLinearMap.id ℝ Op)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro J
    change ‖-J.adjoint‖ ≤ 1*‖J‖
    rw [norm_neg,adjoint.norm_map,one_mul]
  have hM : ‖M‖ ≤ 1 := by
    apply M.opNorm_le_bound zero_le_one
    intro J
    change ‖-J‖ ≤ 1*‖J‖
    rw [norm_neg,one_mul]
  let Jv := velocityJacobian v
  let Jb := velocityJacobian b
  have hvj : ContDiffOn ℝ ∞ Jv slab := (closedSlab_spatialJacobian_time_derivative hT hv).1
  have hbj : ContDiffOn ℝ ∞ Jb slab := (closedSlab_spatialJacobian_time_derivative hT hb).1
  have hV₁ : ProfileTotalJetBound T v 1 0 A r (fun _ => H) := by
    intro t k hk x m
    exact hTotV t k (hk.trans (by decide)) x m
  have hLJ := ((hV₁.spatialDifferential hT hv).map hT L hvj).mono_budget hr₀
    (fun _ _ => mul_le_of_le_one_left hH₀ hL)
  have hMJ := ((hTotB.spatialDifferential hT hb).map hT M hbj).mono_budget hr₀
    (fun _ _ => mul_le_of_le_one_left hH₀ hM)
  let F (z : SpaceTime) := (L (Jv z)) (b z)
  let G (z : SpaceTime) := (M (Jb z)) (v z)
  have hF : ContDiffOn ℝ ∞ F slab := (L.contDiff.comp_contDiffOn hvj).clm_apply hb
  have hG : ContDiffOn ℝ ∞ G slab := (M.contDiff.comp_contDiffOn hbj).clm_apply hv
  have hFJ := hLJ.clm_apply hT hA hr₀ (fun _ => hH₀) (fun _ => hH₀)
    (L.contDiff.comp_contDiffOn hvj) hb hTotB
  have hGJ := hMJ.clm_apply hT hA hr₀ (fun _ => hH₀) (fun _ => hH₀)
    (M.contDiff.comp_contDiffOn hbj) hv hV₁
  let H' := 12*H^2
  have hHH' : H ≤ H' := (le_self_pow₀ hH (by decide : (2:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  have hN (k : ℕ) (hk : k ≤ 1) :
      (∑ _j ∈ Finset.range (k+1), 3*(H*H)) + (∑ _j ∈ Finset.range (k+1), 3*(H*H)) ≤ H' := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · dsimp only [H']
      simp only [Nat.zero_add,Finset.sum_range_one]
      nlinarith only [sq_nonneg H]
    · dsimp only [H']
      simp only [Finset.sum_range_succ]
      ring_nf
      rfl
  have hRhs : ProfileTotalJetBound T (fun z => F z+G z) 1 1 A r (fun _ => H') :=
    (hFJ.add hT hF hG hGJ).mono_budget hr₀ hN
  have hRate (t : I) (x : Space) :
      HasDerivWithinAt (fun s => b (s,x)) (F (t,x)+G (t,x)) I (t:ℝ) := by
    have hx : ((t:ℝ),x) ∈ slab := ⟨t.property,mem_univ _⟩
    have hLine : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I t :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
    have hMap : MapsTo (fun s : ℝ => (s,x)) I slab := fun _ hs => ⟨hs,mem_univ _⟩
    have h := (hb.differentiableOn (by simp) (t,x) hx).hasFDerivWithinAt.comp_hasDerivWithinAt
      (t:ℝ) hLine hMap
    have he : fderivWithin ℝ b slab (t,x) (1,0) = F (t,x)+G (t,x) :=
      (flowRate.2 hx).trans (sub_eq_add_neg _ _)
    rw [he] at h
    exact h
  have hB₀ : ProfileTotalJetBound T b 0 0 A r (fun _ => H) := by
    intro t k hk x m
    exact hTotB t k (hk.trans (by decide)) x m
  have hTotB₂ := profileTotalJetBound_succ_of_rate hT hRate
    (hB₀.mono_budget hr₀ (fun _ _ => hHH')) hRhs
  refine ⟨H',r,A,hH.trans hHH',hr,hA,?_,hTotV.mono_budget hr₀ (fun _ _ => hHH'),hTotB₂⟩
  dsimp only [H']
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (zero_lt_one.trans_le hH).ne'),Real.log_pow]
  norm_num
  linarith only [hLog,Real.log_nonneg hr,hA]

end ChaplyginBlowup.Seed
