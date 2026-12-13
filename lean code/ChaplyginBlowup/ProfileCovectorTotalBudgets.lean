import ChaplyginBlowup.ProfileTotalJetLinearAlgebra
import ChaplyginBlowup.ProfileTotalJetTimeFactors
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.AcousticWeightedForces

/-! Finite closed-time derivatives of a transported phase covector use
the actual Eulerian velocity and one total spatial derivative per step. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight

local notation "Op" => Space →L[ℝ] Space

set_option maxHeartbeats 5000000 in
/-- A covector satisfying its closed transport equation inherits the
same total-order derivative weight as the velocity. -/
theorem profile_covector_total_budgets {T a r Hv Hb L : ℝ} (hT : 0 < T)
    (v b : SpaceTime → Space) (N : ℕ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hHv : 0 ≤ Hv) (hHb : 0 ≤ Hb) (hL : 0 ≤ L) (hGrow : 6*Hv ≤ L) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S →
    EqOn (fun z => fderivWithin ℝ b S z (1,0))
      (fun z => -((velocityJacobian v z).adjoint (b z))-velocityJacobian b z (v z)) S →
    ProfileMixedJetBound T b 0 a r Hb →
    ProfileTotalJetBound T v N 0 a r (fun k => Hv*profileTimeFactor L k) →
    ProfileTotalJetBound T b (N+1) 0 a r (fun k => Hb*profileTimeFactor L k) := by
  intro I S hv hb equation hBase hV
  let BV (k : ℕ) := Hv*profileTimeFactor L k
  let BB (k : ℕ) := Hb*profileTimeFactor L k
  have posV (k : ℕ) : 0 ≤ BV k := mul_nonneg hHv (profileTimeFactor_nonneg hL k)
  have posB (k : ℕ) : 0 ≤ BB k := mul_nonneg hHb (profileTimeFactor_nonneg hL k)
  have hZero := hBase.total_zero (K := BB) (by simp [BB,profileTimeFactor])
  let adj : Op →L[ℝ] Op :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  let M : Op →L[ℝ] Op := -adj
  let Q := -(ContinuousLinearMap.id ℝ Op)
  have hM : ‖M‖ ≤ 1 := by
    apply M.opNorm_le_bound zero_le_one
    intro J
    change ‖-J.adjoint‖ ≤ 1*‖J‖
    rw [norm_neg,adjoint.norm_map,one_mul]
  have hQ : ‖Q‖ ≤ 1 := by
    apply Q.opNorm_le_bound zero_le_one
    intro J
    change ‖-J‖ ≤ 1*‖J‖
    rw [norm_neg,one_mul]
  let Jv := velocityJacobian v
  let Jb := velocityJacobian b
  have hvj : ContDiffOn ℝ ∞ Jv S := (closedSlab_spatialJacobian_time_derivative hT hv).1
  have hbj : ContDiffOn ℝ ∞ Jb S := (closedSlab_spatialJacobian_time_derivative hT hb).1
  let F (z : SpaceTime) := M (Jv z) (b z)
  let G (z : SpaceTime) := Q (Jb z) (v z)
  have hF : ContDiffOn ℝ ∞ F S := (M.contDiff.comp_contDiffOn hvj).clm_apply hb
  have hG : ContDiffOn ℝ ∞ G S := (Q.contDiff.comp_contDiffOn hbj).clm_apply hv
  have hRate (t : I) (x : Space) :
      HasDerivWithinAt (fun s => b (s,x)) (F (t,x)+G (t,x)) I (t:ℝ) := by
    have hx : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have hLine : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I t :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
    have hMap : MapsTo (fun s : ℝ => (s,x)) I S := fun _ hs => ⟨hs,mem_univ _⟩
    have h := (hb.differentiableOn (by simp) (t,x) hx).hasFDerivWithinAt.comp_hasDerivWithinAt
      (t:ℝ) hLine hMap
    have he : fderivWithin ℝ b S (t,x) (1,0) = F (t,x)+G (t,x) :=
      (equation hx).trans (sub_eq_add_neg _ _)
    rwa [he] at h
  have hAll (q : ℕ) (hq : q ≤ N+1) : ProfileTotalJetBound T b q 0 a r BB := by
    induction q with
    | zero => exact hZero
    | succ j ih =>
      have hj := Nat.le_of_succ_le_succ hq
      have hBj := ih (hj.trans (Nat.le_succ N))
      have hVj : ProfileTotalJetBound T v j 0 a r BV :=
        fun t k hk x m => hV t k (hk.trans hj) x m
      have hMV := ((hVj.spatialDifferential hT hv).map hT M hvj).mono_budget hr
        (fun k _ => mul_le_of_le_one_left (posV k) hM)
      have hQB := ((hBj.spatialDifferential hT hb).map hT Q hbj).mono_budget hr
        (fun k _ => mul_le_of_le_one_left (posB k) hQ)
      have hFJ := hMV.clm_apply hT ha hr posV posB (M.contDiff.comp_contDiffOn hvj) hb hBj
      have hGJ := hQB.clm_apply hT ha hr posB posV (Q.contDiff.comp_contDiffOn hbj) hv hVj
      refine profileTotalJetBound_succ_of_rate hT (v := fun z => F z+G z) hRate hZero ?_
      refine (hFJ.add hT hF hG hGJ).mono_budget hr fun k _ => ?_
      have hSumF := sum_profileTimeFactors_mul_le hL hHv hHb k 0
      have hSumG := sum_profileTimeFactors_mul_le hL hHb hHv k 0
      simp only [pow_zero,mul_one,Nat.zero_add,pow_one] at hSumF hSumG
      have hSum :
          (∑ i ∈ Finset.range (k+1), 3*(BV i*BB (k-i)))+
            (∑ i ∈ Finset.range (k+1), 3*(BB i*BV (k-i))) ≤
          (6*Hv*Hb)*((k:ℝ)+1)*profileTimeFactor L k := by
        dsimp only [BV,BB]
        nlinarith only [hSumF,hSumG]
      have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      have hStep : 6*Hv*Hb*((k:ℝ)+1) ≤ Hb*L*((k:ℝ)+1)^2 := calc
        _ ≤ (Hb*L)*((k:ℝ)+1) := by
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrow hHb)
            (show 0 ≤ (k:ℝ)+1 by positivity)
          nlinarith only [h]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hk]) (mul_nonneg hHb hL)
      exact hSum.trans ((mul_le_mul_of_nonneg_right hStep (profileTimeFactor_nonneg hL k)).trans_eq (by
        dsimp only [BB]
        rw [profileTimeFactor_succ]
        ring))
  exact hAll (N+1) le_rfl

end ChaplyginBlowup.Ray
