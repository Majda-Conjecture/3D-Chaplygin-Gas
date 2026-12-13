import ChaplyginBlowup.OuterSeedFirstRayForwardJacobianTime
import ChaplyginBlowup.SeedClosedParentSoundWords

/-! A common bound for the actual coefficients in the first
longitudinal solve on the original parent and particle maps. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- The four inputs of the first longitudinal step share one prefactor,
one spatial radius, and one derivative exponent. -/
def FirstOuterRayLongitudinalCoefficientClass {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (c : SpaceTime → ℝ) (budget : ℝ) : Prop :=
  let T := S/μ
  let I := Icc (0:ℝ) T
  let X (z : SpaceTime) := ray.maps z.1 z.2
  let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
  let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
  let W (z : SpaceTime) : SoundState := (v z,c z)
  ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ budget ∧
    ProfileTotalJetBound T (velocityJacobian X) 2 0 A r (fun _ => H) ∧
    ProfileTotalJetBound T c 2 0 A r (fun _ => H) ∧
    ProfileTotalJetBound T m 2 0 A r (fun _ => H) ∧
    ∀ (t : I) j, j ≤ 2 → ∀ l y, ‖orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (W ∘ Prod.fst)) j t) y l‖ ≤ H*weight (l+j) A r

private theorem enlarge_weight_cap (n : ℕ) {h H r R a A : ℝ}
    (hh : 0 ≤ h) (hH : h ≤ H) (hr : 0 ≤ r) (hR : r ≤ R) (ha : a ≤ A) :
    h*weight n a r ≤ H*weight n A R := by
  have := hh.trans hH
  have := hr.trans hR
  unfold weight
  gcongr

set_option maxHeartbeats 12000000 in
/-- Recover the required coefficient arrays from the actual exact
parent's weighted state and the same ray's velocity and normal. -/
theorem exists_first_ray_longitudinal_coefficient_class :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ S ℓ K R Bs Bt : ℝ} {f : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => f.v z.1 z.2)),
        1 ≤ K → 1 ≤ R → 0 ≤ Bs → 0 ≤ Bt →
        let T := S/μ
        let I := Icc (0:ℝ) T
        let c (z : SpaceTime) := (f.ρ z.1 z.2)⁻¹
        let W (z : SpaceTime) := (f.v z.1 z.2,c z)
        WeightedSeedStateClass f T (5/4) R Bs →
        ContDiffOn ℝ ∞ W (I ×ˢ (univ : Set Space)) →
        FirstOuterRayVelocityNormalTimeClass ray Bt →
        FirstOuterRayLongitudinalCoefficientClass ray c (C*(1+Real.log (1+T)+Real.log K+Bs+Bt)) := by
  have spatial := exists_first_ray_particle_spatial_class
  rcases spatial with ⟨Cx,hCx,maps⟩
  have forward := exists_first_ray_forwardJacobian_total_jets
  rcases forward with ⟨Cj,hCj,jets⟩
  let Cp := 1+2*Real.log 2
  let Cb := 2+Real.log 12
  let C := Cp+Cb+Cj*(1+Cx+Cb)
  have hCp : 0 < Cp := by dsimp only [Cp]; positivity
  have hCb : 0 < Cb := by dsimp only [Cb]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro μ S ℓ K R Bs Bt f ray hK hR hBs hBt T I c W state smooth times
  have hCdata := state.closed_parent_sound_words ray.time_pos (by norm_num) smooth
  rcases hCdata with ⟨Hp,rp,Ap,hHp,hrp,hAp,hLogP,hCJ,hW⟩
  rcases times.second_normal_total_jets with ⟨Hb,rb,Ab,hHb,hrb,hAb,hLogB,hV,hM⟩
  have hMapData := maps ray hK (by norm_num : 0 ≤ (5:ℝ)/4) (by norm_num) hR state smooth
  rcases hMapData with ⟨Hx,rx,Ax,hHx,hrx,hAx,hLogX,_,hMaps⟩
  let Hv := Hx*Hb
  let rv := rx*rb
  let Av := Ax+Ab
  have hHv := one_le_mul_of_one_le_of_one_le hHx hHb
  have hrv := one_le_mul_of_one_le_of_one_le hrx hrb
  have hAv := add_nonneg hAx hAb
  have raiseX (n : ℕ) := enlarge_weight_cap n (a := Ax) (A := Av) (zero_le_one.trans hHx)
    (le_mul_of_one_le_right (zero_le_one.trans hHx) hHb) (zero_le_one.trans hrx)
    (le_mul_of_one_le_right (zero_le_one.trans hrx) hrb) (le_add_of_nonneg_right hAb)
  have raiseV (n : ℕ) := enlarge_weight_cap n (a := Ab) (A := Av) (zero_le_one.trans hHb)
    (le_mul_of_one_le_left (zero_le_one.trans hHb) hHx) (zero_le_one.trans hrb)
    (le_mul_of_one_le_left (zero_le_one.trans hrb) hrx) (le_add_of_nonneg_left hAx)
  have hForward := jets ray hHv hrv hAv
    (fun n hn t x => ((hMaps n hn t x).1).trans (raiseX n))
    (fun j hj n t x => (by simpa only [Nat.add_zero] using hV t j (hj.trans (by decide)) x n :
        ‖iteratedFDeriv ℝ n (profileSlabTimeSlice T (fun z => f.v z.1 z.2) j t) x‖ ≤
          Hb*weight (n+j) Ab rb).trans (raiseV (n+j)))
  rcases hForward with ⟨Hj,rj,Aj,hHj,hrj,hAj,hLogJ,hDX⟩
  let H := Hp*Hb*Hj
  let r := rp*rb*rj
  let A := Ap+Ab+Aj
  let Λ := 1+Real.log (1+T)+Real.log K+Bs+Bt
  have hH := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hHp hHb) hHj
  have hr := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hrp hrb) hrj
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hLgT := Real.log_nonneg (le_add_of_nonneg_right ray.time_pos.le : 1 ≤ 1+T)
  have hLgK := Real.log_nonneg hK
  have hΛ : 1 ≤ Λ := by dsimp only [Λ]; linarith only [hLgT,hLgK,hBs,hBt]
  have hSpendP : Real.log Hp+Real.log rp+Ap ≤ Cp*Λ := by
    dsimp only [Cp]
    nlinarith only [hLogP,hΛ,show Bs ≤ Λ by dsimp only [Λ]; linarith only [hLgT,hLgK,hBt],
      mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (sub_nonneg.mpr hΛ)]
  have hSpendB : Real.log Hb+Real.log rb+Ab ≤ Cb*Λ := by
    dsimp only [Cb]
    nlinarith only [hLogB,hΛ,show Bt ≤ Λ by dsimp only [Λ]; linarith only [hLgT,hLgK,hBs],
      mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 12)) (sub_nonneg.mpr hΛ)]
  have hSpendX : Real.log Hx+Real.log rx+Ax ≤ Cx*Λ :=
    hLogX.trans (mul_le_mul_of_nonneg_left (by dsimp only [Λ]; linarith only [hBt]) hCx.le)
  have hVR : Real.log Hv+Real.log rv+Av ≤ (Cx+Cb)*Λ := by
    dsimp only [Hv,rv,Av]
    rw [Real.log_mul (zero_lt_one.trans_le hHx).ne' (zero_lt_one.trans_le hHb).ne',
      Real.log_mul (zero_lt_one.trans_le hrx).ne' (zero_lt_one.trans_le hrb).ne']
    nlinarith only [hSpendX,hSpendB]
  have hSpendJ : Real.log Hj+Real.log rj+Aj ≤ Cj*(1+Cx+Cb)*Λ := by
    have hPay : 1+Real.log Hv+Real.log rv+Av ≤ (1+Cx+Cb)*Λ := by
      nlinarith only [hVR,hΛ]
    exact hLogJ.trans ((mul_le_mul_of_nonneg_left hPay hCj.le).trans_eq (by ring))
  have hLog : Real.log H+Real.log r+A ≤ C*Λ := by
    dsimp only [H,r,A,C]
    rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hHj).ne',
      Real.log_mul (zero_lt_one.trans_le hHp).ne' (zero_lt_one.trans_le hHb).ne',
      Real.log_mul (by positivity) (zero_lt_one.trans_le hrj).ne',
      Real.log_mul (zero_lt_one.trans_le hrp).ne' (zero_lt_one.trans_le hrb).ne']
    nlinarith only [hSpendP,hSpendB,hSpendJ]
  have wP (n : ℕ) : Hp*weight n Ap rp ≤ H*weight n A r :=
    enlarge_weight_cap n (zero_le_one.trans hHp)
      ((le_mul_of_one_le_right (zero_le_one.trans hHp) hHb).trans
        (le_mul_of_one_le_right (by positivity) hHj)) (zero_le_one.trans hrp)
      ((le_mul_of_one_le_right (zero_le_one.trans hrp) hrb).trans
        (le_mul_of_one_le_right (by positivity) hrj))
      (by dsimp only [A]; linarith only [hAb,hAj])
  have wB (n : ℕ) : Hb*weight n Ab rb ≤ H*weight n A r :=
    enlarge_weight_cap n (zero_le_one.trans hHb)
      ((le_mul_of_one_le_left (zero_le_one.trans hHb) hHp).trans
        (le_mul_of_one_le_right (by positivity) hHj)) (zero_le_one.trans hrb)
      ((le_mul_of_one_le_left (zero_le_one.trans hrb) hrp).trans
        (le_mul_of_one_le_right (by positivity) hrj))
      (by dsimp only [A]; linarith only [hAp,hAj])
  have wJ (n : ℕ) : Hj*weight n Aj rj ≤ H*weight n A r :=
    enlarge_weight_cap n (zero_le_one.trans hHj)
      (le_mul_of_one_le_left (zero_le_one.trans hHj) (one_le_mul_of_one_le_of_one_le hHp hHb))
      (zero_le_one.trans hrj)
      (le_mul_of_one_le_left (zero_le_one.trans hrj) (one_le_mul_of_one_le_of_one_le hrp hrb))
      (by dsimp only [A]; linarith only [hAp,hAb])
  exact ⟨H,r,A,hH,hr,hA,hLog,fun t j hj y l => (hDX t j hj y l).trans (wJ _),
    fun t j hj y l => (hCJ t j hj y l).trans (wP _),fun t j hj y l => (hM t j hj y l).trans (wB _),
    fun t j hj l y => (hW t j hj l y).trans (wP _)⟩

end ChaplyginBlowup.Seed
