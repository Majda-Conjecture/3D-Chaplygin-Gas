import ChaplyginBlowup.OuterSeedFirstRayReciprocalFiniteTime

/-! The normal and its inverse squared norm share the actual parent's
finite-order logarithmic budget and a common derivative radius. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- Logarithmic cost of the reciprocal of the nonvanishing phase normal. -/
theorem phaseReciprocal_log_budget (N : ℕ) {H r A L K B : ℝ}
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hCost : Real.log H+Real.log r+A+Real.log L ≤ B) :
    let Hrate := H*L*((N:ℝ)+1)^2
    let radius := 2*r*(1+3*K^2*Hrate^2)
    let C := 2*K^2
    let J := 6*Hrate^2*((N:ℝ)+1)
    let L' := max L (1+9*C*J)
    Real.log (H*C)+Real.log radius+A+Real.log L' ≤
      6*B+6*Real.log K+9*Real.log ((N:ℝ)+1)+Real.log 2+Real.log 8+Real.log 109 := by
  intro Hrate radius C J L'
  let M := (N:ℝ)+1
  have hM : 1 ≤ M := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hRate : 1 ≤ Hrate := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hH hL) (one_le_pow₀ hM)
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hRate2 : 1 ≤ Hrate^2 := one_le_pow₀ hRate
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num) hK2
  have hRadius : 0 < radius := by dsimp only [radius]; positivity
  have hL' : 1 ≤ L' := hL.trans (le_max_left _ _)
  have hLogRate : Real.log Hrate = Real.log H+Real.log L+2*Real.log M := by
    dsimp only [Hrate,M]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
  have hLogHC : Real.log (H*C) = Real.log H+Real.log 2+2*Real.log K := by
    dsimp only [C]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
      (by positivity),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  have hLogRadius : Real.log radius ≤ Real.log 8+Real.log r+2*Real.log K+2*Real.log Hrate := by
    have hZ : 1 ≤ K^2*Hrate^2 := one_le_mul_of_one_le_of_one_le hK2 hRate2
    have hUpper : radius ≤ 8*r*K^2*Hrate^2 := calc
      _ ≤ 2*r*(4*(K^2*Hrate^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hZ]) (by positivity)
      _ = _ := by ring
    apply (Real.log_le_log hRadius hUpper).trans_eq
    rw [Real.log_mul (by positivity : 8*r*K^2 ≠ 0) (by positivity : Hrate^2 ≠ 0),
      Real.log_mul (by positivity : 8*r ≠ 0) (by positivity : K^2 ≠ 0),
      Real.log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity : r ≠ 0),Real.log_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
  have hLogL : Real.log L' ≤ Real.log 109+Real.log L+2*Real.log K+2*Real.log Hrate+Real.log M := by
    let Z := K^2*Hrate^2*M
    have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK2 hRate2) hM
    have hZ109 : 1 ≤ 109*Z := one_le_mul_of_one_le_of_one_le (by norm_num) hZ
    have hBase : 1+9*C*J ≤ 109*Z := by dsimp only [C,J,Z,M]; nlinarith only [hZ]
    have hUpper : L' ≤ 109*L*K^2*Hrate^2*M := calc
      _ ≤ L*(109*Z) := max_le (le_mul_of_one_le_right (zero_le_one.trans hL) hZ109)
        (hBase.trans (le_mul_of_one_le_left (zero_le_one.trans hZ109) hL))
      _ = _ := by dsimp only [Z]; ring
    have h := Real.log_le_log (zero_lt_one.trans_le hL') hUpper
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num : (109:ℝ) ≠ 0)
        (by positivity),Real.log_pow,Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  rw [hLogHC]
  rw [hLogRate] at hLogRadius hLogL
  have hLogH := Real.log_nonneg hH
  have hLogr := Real.log_nonneg hr
  have hLogL₀ := Real.log_nonneg hL
  have hLogK := Real.log_nonneg hK
  nlinarith only [hCost,hLogRadius,hLogL,hLogH,hLogr,hA,hLogL₀,hLogK]

set_option maxHeartbeats 14000000 in
/-- One exact parent produces both actual phase coefficients through
the required finite time grade, with constants chosen before Mach. -/
theorem exists_first_ray_normal_inverse_finite_time_class (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ S ℓ K R B Tparent : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => u.v z.1 z.2)),
      1 ≤ K → 1 ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let v (z : SpaceTime) := u.v z.1 z.2
      let c (z : SpaceTime) := (u.ρ z.1 z.2)⁻¹
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      let normal (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
      let inv (z : SpaceTime) := (⟪normal z,normal z⟫:ℝ)⁻¹
      WeightedSeedStateClass u T (5/4) R B →
      ContDiffOn ℝ ∞ (fun z => (v z,c z)) (I ×ˢ (univ : Set Space)) →
      ∃ H r A L : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
        Real.log H+Real.log r+A+Real.log L ≤ C*(1+Real.log (1+T)+Real.log K+B) ∧
        ProfileTotalJetBound T v N 0 A r (fun _ => H) ∧
        ProfileTotalJetBound T normal (N+1) 0 A r (fun j => H*profileTimeFactor L j) ∧
        ProfileTotalJetBound T inv (N+1) 0 A r (fun j => H*profileTimeFactor L j) := by
  obtain ⟨Cn,hCn,normalData⟩ := exists_first_ray_normal_finite_time_budgets N
  let C₀ := 9*Real.log ((N:ℝ)+1)+Real.log 2+Real.log 8+Real.log 109
  have hC₀ : 0 ≤ C₀ := by
    have := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N))
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 109)
    dsimp only [C₀]
    positivity
  refine ⟨6*Cn+6+C₀,by positivity,?_⟩
  intro μ S ℓ K R B Tparent u ray hK hR hParent sol T I v c Y normal inv state smooth
  obtain ⟨H,r,A,L,hH,hr,hA,hL,hCost,hV,hNormal⟩ := normalData ray hK hR hParent sol state smooth
  let Λ := 1+Real.log (1+T)+Real.log K+B
  have hB : 0 ≤ B := by
    obtain ⟨_,H₀,r₀,A₀,_,_,_,hH₀,hr₀,hA₀,hLog,_⟩ := state
    exact (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hLog
  have hLogT := Real.log_nonneg (le_add_of_nonneg_right ray.time_pos.le : 1 ≤ 1+T)
  have hLogK := Real.log_nonneg hK
  have hΛ : 1 ≤ Λ := by dsimp only [Λ]; linarith only [hB,hLogT,hLogK]
  have hKΛ : Real.log K ≤ Λ := by dsimp only [Λ]; linarith only [hB,hLogT]
  let Hrate := H*L*((N:ℝ)+1)^2
  let radius := 2*r*(1+3*K^2*Hrate^2)
  let Cinv := 2*K^2
  let J := 6*Hrate^2*((N:ℝ)+1)
  let L' := max L (1+9*Cinv*J)
  have hCinv : 1 ≤ Cinv := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  have hRadius : r ≤ radius := by
    dsimp only [radius]
    nlinarith only [mul_nonneg (zero_le_one.trans hr) (sq_nonneg K),
      mul_nonneg (mul_nonneg (zero_le_one.trans hr) (sq_nonneg K)) (sq_nonneg Hrate),hr]
  have hL' : 1 ≤ L' := hL.trans (le_max_left _ _)
  have hH' : 1 ≤ H*Cinv := one_le_mul_of_one_le_of_one_le hH hCinv
  have hCost' : Real.log (H*Cinv)+Real.log radius+A+Real.log L' ≤ (6*Cn+6+C₀)*Λ := by
    have bound := phaseReciprocal_log_budget N hH hr hA hL hK hCost
    have small := mul_le_mul_of_nonneg_left hΛ hC₀
    dsimp only [C₀] at small ⊢
    nlinarith only [bound,small,hKΛ]
  have hInv := (ray.phase_normal_reciprocal_total_jets N (zero_lt_one.trans_le hK) hH hr hA hL hNormal).2
  have liftFactor (j : ℕ) : H*profileTimeFactor L j ≤ (H*Cinv)*profileTimeFactor L' j := by
    have hHL := le_mul_of_one_le_right (zero_le_one.trans hH) hCinv
    have hTime : profileTimeFactor L j ≤ profileTimeFactor L' j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hL) (le_max_left _ _) j) (sq_nonneg _)
    exact mul_le_mul hHL hTime (profileTimeFactor_nonneg (zero_le_one.trans hL) j)
      (zero_le_one.trans hH')
  refine ⟨H*Cinv,radius,A,L',hH',hr.trans hRadius,hA,hL',hCost',?_,?_,?_⟩
  · exact (hV.mono_radius (zero_le_one.trans hr) hRadius (fun _ _ => zero_le_one.trans hH)).mono_budget
      (zero_le_one.trans (hr.trans hRadius)) (fun _ _ => le_mul_of_one_le_right (zero_le_one.trans hH) hCinv)
  · exact (hNormal.mono_radius (zero_le_one.trans hr) hRadius (fun j _ =>
      mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hL) j))).mono_budget
        (zero_le_one.trans (hr.trans hRadius)) (fun j _ => liftFactor j)
  · exact hInv.mono_budget (zero_le_one.trans (hr.trans hRadius)) (fun j _ =>
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans hCinv) hH)
        (profileTimeFactor_nonneg (zero_le_one.trans hL') j))

end ChaplyginBlowup.Seed
