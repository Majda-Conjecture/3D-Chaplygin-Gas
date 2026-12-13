import ChaplyginBlowup.ProfileCovectorTotalBudgets
import ChaplyginBlowup.OuterSeedFirstRaySecondNormal
import ChaplyginBlowup.SeedClosedParentMeasuredWords
import ChaplyginBlowup.ClosedParentSoundTensorTime

/-! The same exact parent supplies the higher Eulerian time grades of
the original inverse-map phase normal needed by the finite expansion. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 14000000 in
/-- At a prescribed finite order, the actual phase normal gains its next
closed time grade from the same parent's Eulerian velocity. -/
theorem exists_first_ray_normal_finite_time_budgets (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ S ℓ K R B Tparent : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => u.v z.1 z.2)),
      1 ≤ K → 1 ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let v (z : SpaceTime) := u.v z.1 z.2
      let c (z : SpaceTime) := (u.ρ z.1 z.2)⁻¹
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      let normal (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
      WeightedSeedStateClass u T (5/4) R B →
      ContDiffOn ℝ ∞ (fun z => (v z,c z)) (I ×ˢ (univ : Set Space)) →
      ∃ H r A L : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
        Real.log H+Real.log r+A+Real.log L ≤ C*(1+Real.log (1+T)+Real.log K+B) ∧
        ProfileTotalJetBound T v N 0 A r (fun _ => H) ∧
        ProfileTotalJetBound T normal (N+1) 0 A r (fun j => H*profileTimeFactor L j) := by
  obtain ⟨Cx,hCx,spatial⟩ := exists_first_ray_particle_spatial_class
  obtain ⟨Cb,hCb,base⟩ := exists_first_ray_velocity_normal_time_class_of_state
  obtain ⟨Cp,hCp,parent⟩ := exists_exactParent_cylinderWords_to_order N
  let Cn := Real.log 12+2*Cb*(1+Cx)
  let Cbase := Cn+Cp+Real.log 2+Real.log 4
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have h7 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 7)
  have h12 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 12)
  refine ⟨2*Cbase+Real.log 7,by dsimp only [Cbase,Cn]; positivity,?_⟩
  intro μ S ℓ K R B Tparent u ray hK hR hParent sol T I v c Y normal state smooth
  have hT := ray.time_pos
  have hB : 0 ≤ B := by
    obtain ⟨_,H₀,r₀,A₀,_,_,_,hH₀,hr₀,hA₀,hCost,_⟩ := state
    exact (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hCost
  let Λ := 1+Real.log (1+T)+Real.log K+B
  have hLogT := Real.log_nonneg (le_add_of_nonneg_right hT.le : 1 ≤ 1+T)
  have hLogK := Real.log_nonneg hK
  have hΛ : 1 ≤ Λ := by dsimp only [Λ]; linarith only [hLogT,hLogK,hB]
  have hBΛ : 1+B ≤ Λ := by dsimp only [Λ]; linarith only [hLogT,hLogK]
  have maps : FirstOuterRaySelectedSpatialClass (R := R) ray (Cx*Λ) :=
    spatial ray hK (by norm_num) (by norm_num) hR state smooth
  obtain ⟨Hb,rb,Ab,hHb,hrb,hAb,hLogN,_,hNormal⟩ :=
    (base ray state smooth maps).second_normal_total_jets
  obtain ⟨Hp,rp,Ap,hHp,hrp,hAp,hLogP,hWords⟩ :=
    parent hT hParent (by norm_num) (zero_lt_one.trans_le hR) le_rfl sol state smooth
  have hV := (hWords.full_state_total_jets hT hrp (zero_le_one.trans hHp) smooth).2.2
  let H := Hb*(Hp+1)
  let r := rb*(4*rp)
  let A := Ab+Ap
  let L := 1+6*H
  have hHp₁ : 1 ≤ Hp+1 := by linarith only [hHp]
  have hrp₁ : 1 ≤ 4*rp := by linarith only [hrp]
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hHb hHp₁
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hrb hrp₁
  have hA : 0 ≤ A := add_nonneg hAb hAp
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hBaseCost : Real.log Hb+Real.log rb+Ab ≤ Cn*Λ := by
    have hPay := mul_le_mul_of_nonneg_left (add_le_add_right hBΛ (Cx*Λ)) hCb.le
    have hConst := mul_le_mul_of_nonneg_left hΛ h12
    dsimp only [Cn]
    nlinarith only [hLogN,hPay,hConst]
  have hParentCost : Real.log Hp+Real.log rp+Ap ≤ Cp*Λ :=
    hLogP.trans (mul_le_mul_of_nonneg_left hBΛ hCp.le)
  have hLogHp : Real.log (Hp+1) ≤ Real.log 2+Real.log Hp := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : Hp ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith only [hHp])
  have hLog : Real.log H+Real.log r+A ≤ Cbase*Λ := by
    dsimp only [H,r,A]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity)]
    have hSmall := mul_le_mul_of_nonneg_left hΛ (add_nonneg h2 h4)
    dsimp only [Cbase]
    nlinarith only [hBaseCost,hParentCost,hLogHp,hSmall]
  have hLogL : Real.log L ≤ Real.log 7+Real.log H := by
    rw [← Real.log_mul (by norm_num : (7:ℝ) ≠ 0) (by positivity : H ≠ 0)]
    apply Real.log_le_log (zero_lt_one.trans_le hL)
    dsimp only [L]
    linarith only [hH]
  have hCost : Real.log H+Real.log r+A+Real.log L ≤ (2*Cbase+Real.log 7)*Λ := by
    have hSmall := mul_le_mul_of_nonneg_left hΛ h7
    nlinarith only [hLog,hLogL,hSmall,Real.log_nonneg hr,hA]
  have raiseNormal (n : ℕ) : Hb*weight n Ab rb ≤ H*weight n A r := by
    have hH' := le_mul_of_one_le_right (zero_le_one.trans hHb) hHp₁
    have hr' := le_mul_of_one_le_right (zero_le_one.trans hrb) hrp₁
    have hA' : Ab ≤ A := le_add_of_nonneg_right hAp
    have := zero_le_one.trans hHb
    have := zero_le_one.trans hrb
    unfold weight
    gcongr
  have raiseParent (n : ℕ) : (Hp+1)*weight n Ap (4*rp) ≤ H*weight n A r := by
    have hH' := le_mul_of_one_le_left (zero_le_one.trans hHp₁) hHb
    have hr' := le_mul_of_one_le_left (zero_le_one.trans hrp₁) hrb
    have hA' : Ap ≤ A := le_add_of_nonneg_left hAb
    have := zero_le_one.trans hHp₁
    have := zero_le_one.trans hrp₁
    unfold weight
    gcongr
  have velocity : ProfileTotalJetBound T v N 0 A r (fun _ => H) :=
    fun t j hj x m => (hV t j hj x m).trans (raiseParent (m+j))
  have first : ProfileMixedJetBound T normal 0 A r H := profileMixedJetBound_zero_iff.mpr fun t x n =>
    (hNormal t 0 (by decide) x n).trans (raiseNormal n)
  have hFactor (j : ℕ) : 1 ≤ profileTimeFactor L j := by
    have hFact : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hFact)
  have hNormalAll := profile_covector_total_budgets hT v normal N hA (zero_le_one.trans hr)
    (zero_le_one.trans hH) (zero_le_one.trans hH) (zero_le_one.trans hL)
    (show 6*H ≤ L by dsimp only [L]; linarith) ray.smooth_velocity
    ray.phase_normal_eulerian_rate.1 ray.phase_normal_eulerian_rate.2 first
    (velocity.mono_budget (zero_le_one.trans hr) (fun j _ =>
      le_mul_of_one_le_right (zero_le_one.trans hH) (hFactor j)))
  exact ⟨H,r,A,L,hH,hr,hA,hL,hCost,velocity,hNormalAll⟩

end ChaplyginBlowup.Seed
