import ChaplyginBlowup.ProfileLagrangianSpatialCost
import ChaplyginBlowup.OuterSeedFlowSpatialClass
import ChaplyginBlowup.SeedClosedParentMeasuredWords
import ChaplyginBlowup.ClosedParentSoundTensorTime

/-! All finite time grades of the actual first ray use the same exact
parent, forward map, inverse map, and closed window. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

set_option maxHeartbeats 12000000 in
/-- The selected parent's weighted class and the original flow equations
pay the four Lagrangian coefficient arrays at every finite time order. -/
theorem exists_first_ray_lagrangian_total_budgets :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ S ℓ K R B Tparent : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => u.v z.1 z.2)),
      1 ≤ K → 1 ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let v (z : SpaceTime) := u.v z.1 z.2
      let c (z : SpaceTime) := (u.ρ z.1 z.2)⁻¹
      let X (z : SpaceTime) := ray.maps z.1 z.2
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      WeightedSeedStateClass u T (5/4) R B →
      ContDiffOn ℝ ∞ (fun z => (v z,c z)) (I ×ˢ (univ : Set Space)) →
      ∃ H r A L : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
        Real.log H+Real.log r+A+Real.log L ≤ C*(1+Real.log (1+T)+Real.log K+B) ∧
        ∀ N, let budget j := H*profileTimeFactor L j
          ProfileTotalJetBound T (velocityJacobian X) N 0 A r budget ∧
          ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 A r budget ∧
          ProfileTotalJetBound T (v ∘ flowLift X) N 0 A r budget ∧
          ProfileTotalJetBound T (c ∘ flowLift X) N 0 A r budget := by
  obtain ⟨Cx,hCx,spatial⟩ := exists_first_ray_particle_spatial_class
  obtain ⟨Cp,hCp,parent⟩ := exists_exactParent_cylinderWords_to_order 0
  obtain ⟨Ct,hCt,time⟩ := exists_lagrangian_total_budgets_of_spatial
  let Cbase := Cx+Cp+Real.log 2+Real.log 4
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  refine ⟨Ct*(1+Cbase),by dsimp only [Cbase]; positivity,?_⟩
  intro μ S ℓ K R B Tparent u ray hK hR hParent sol T I v c X Y state smooth
  have hT := ray.time_pos
  have hB : 0 ≤ B := by
    obtain ⟨_,H₀,r₀,A₀,_,_,_,hH₀,hr₀,hA₀,hCost,_⟩ := state
    exact (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hCost
  obtain ⟨Hx,rx,Ax,hHx,hrx,hAx,hLogX,_,hMaps⟩ :=
    spatial ray hK (by norm_num) (by norm_num) hR state smooth
  obtain ⟨Hp,rp,Ap,hHp,hrp,hAp,hLogP,hWords⟩ :=
    parent hT hParent (by norm_num) (zero_lt_one.trans_le hR) le_rfl sol state smooth
  obtain ⟨_,hC,hV⟩ := hWords.full_state_total_jets hT hrp (zero_le_one.trans hHp) smooth
  let H := Hx*(Hp+1)
  let r := rx*(4*rp)
  let A := Ax+Ap
  let Λ := 1+Real.log (1+T)+Real.log K+B
  have hHp₁ : 1 ≤ Hp+1 := by linarith only [hHp]
  have hrp₁ : 1 ≤ 4*rp := by linarith only [hrp]
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hHx hHp₁
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hrx hrp₁
  have hA : 0 ≤ A := add_nonneg hAx hAp
  have hΛ : 1 ≤ Λ := by
    have hLogT := Real.log_nonneg (le_add_of_nonneg_right hT.le : 1 ≤ 1+T)
    have hLogK := Real.log_nonneg hK
    dsimp only [Λ]
    linarith only [hLogT,hLogK,hB]
  have hParentCost : Real.log Hp+Real.log rp+Ap ≤ Cp*Λ := by
    apply hLogP.trans (mul_le_mul_of_nonneg_left ?_ hCp.le)
    have hLogT := Real.log_nonneg (le_add_of_nonneg_right hT.le : 1 ≤ 1+T)
    have hLogK := Real.log_nonneg hK
    dsimp only [Λ]
    linarith only [hLogT,hLogK]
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
    nlinarith only [hLogX,hParentCost,hLogHp,hSmall]
  have raiseMaps (n : ℕ) : Hx*weight n Ax rx ≤ H*weight n A r := by
    have hH' := le_mul_of_one_le_right (zero_le_one.trans hHx) hHp₁
    have hr' := le_mul_of_one_le_right (zero_le_one.trans hrx) hrp₁
    have hA' : Ax ≤ A := le_add_of_nonneg_right hAp
    have := zero_le_one.trans hHx
    have := zero_le_one.trans hrx
    unfold weight
    gcongr
  have raiseParent (n : ℕ) : (Hp+1)*weight n Ap (4*rp) ≤ H*weight n A r := by
    have hH' := le_mul_of_one_le_left (zero_le_one.trans hHp₁) hHx
    have hr' := le_mul_of_one_le_left (zero_le_one.trans hrp₁) hrx
    have hA' : Ap ≤ A := le_add_of_nonneg_left hAx
    have := zero_le_one.trans hHp₁
    have := zero_le_one.trans hrp₁
    unfold weight
    gcongr
  have hSound : EqOn (soundResidual v c) 0 (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) := by
    have hOld := soundJetResidualWithin_zero_of_exact_parent hT hParent sol smooth
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
    have hOS : O ⊆ I ×ˢ (univ : Set Space) := prod_mono Ioo_subset_Icc_self Subset.rfl
    intro z hz
    have hd := ((smooth.mono hOS).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have h := hOld (hOS hz)
    change soundJetResidual (v z,c z)
      (fderivWithin ℝ (fun w => (v w,c w)) (I ×ˢ (univ : Set Space)) z) = 0 at h
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hO.mem_nhds hz) hOS),
      soundJetResidual_eq_soundResidual hd.fst hd.snd] at h
    exact h
  have velocity : ProfileMixedJetBound T v 0 A r H := profileMixedJetBound_zero_iff.mpr fun t x n => by
    exact (hV t 0 le_rfl x n).trans (raiseParent n)
  have speed : ProfileMixedJetBound T c 0 A r H := profileMixedJetBound_zero_iff.mpr fun t x n => by
    exact (hC t 0 le_rfl x n).trans (raiseParent n)
  obtain ⟨D,ρ,α,L,hD,hρ,hα,hL,hCost,hAll⟩ := time hT hH hr hA X Y v c
    ray.smooth_forward ray.smooth_inverse ray.smooth_velocity smooth.snd ray.regular.path_rate
    (fun t x => (ray.maps t).symm_apply_apply x) (fun t x => (ray.maps t).apply_symm_apply x)
    hSound (fun n hn t x => ⟨((hMaps n hn t x).1).trans (raiseMaps n),
      ((hMaps n hn t x).2).trans (raiseMaps n)⟩) velocity speed
  refine ⟨D,ρ,α,L,hD,hρ,hα,hL,hCost.trans ?_,hAll⟩
  calc
    Ct*(1+Real.log H+Real.log r+A) ≤ Ct*((1+Cbase)*Λ) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hLog,hΛ]) hCt.le
    _ = _ := by ring

end ChaplyginBlowup.Seed
