import ChaplyginBlowup.ProfileGramRatesWithin
import ChaplyginBlowup.ProfileTotalJetRates
import ChaplyginBlowup.ProfileTotalJetTimeFactors
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The inverse rate costs one total derivative. Starting with the spatial
inverse budget, time induction preserves the radius and weight exponent. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight Variational

variable {D R : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R]

theorem ProfileTotalJetBound.mono_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a r r' : ℝ} {N p : ℕ} {M : ℝ × D → E} {H : ℕ → ℝ}
    (h : ProfileTotalJetBound T M N p a r H) (hr : 0 ≤ r) (hrr' : r ≤ r') (hH : ∀ k ≤ N, 0 ≤ H k) :
    ProfileTotalJetBound T M N p a r' H := by
  intro t k hk x m
  refine (h t k hk x m).trans (mul_le_mul_of_nonneg_left ?_ (hH k hk))
  unfold weight
  gcongr

set_option maxHeartbeats 3700000 in
theorem profile_ringInverse_totalJetBound {T a r H J L : ℝ} (hT : 0 < T) (M dM : ℝ × D → R) (N : ℕ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hGrow : 9*H*J ≤ L) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set D)
    let inv (z : ℝ × D) := Ring.inverse (M z)
    ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ dM S → (∀ z ∈ S, IsUnit (M z)) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => M (s,x)) (dM (t,x)) I (t:ℝ)) →
    ProfileMixedJetBound T inv 0 a r H →
    ProfileTotalJetBound T dM N 1 a r (fun k => J*profileTimeFactor L k) →
    ContDiffOn ℝ ∞ inv S ∧ ProfileTotalJetBound T inv (N+1) 0 a r (fun k => H*profileTimeFactor L k) := by
  intro I S inv hM hdM hUnit hRate hBase hBound
  have hInv : ContDiffOn ℝ ∞ inv S := by
    intro z hz
    obtain ⟨e,he⟩ := hUnit z hz
    have hi : ContDiffAt ℝ ∞ (Ring.inverse : R → R) (M z) := he ▸ contDiffAt_ringInverse (𝕜 := ℝ) e
    exact hi.comp_contDiffWithinAt z (hM z hz)
  refine ⟨hInv,?_⟩
  have hZero := hBase.total_zero (K := fun k => H*profileTimeFactor L k) (by simp [profileTimeFactor])
  let B := ContinuousLinearMap.mul ℝ R
  have hB : ‖B‖ ≤ 1 := opNorm_mul_le ℝ R
  let minus := -ContinuousLinearMap.id ℝ R
  have hMinus : ‖minus‖ ≤ 1 := (norm_neg (ContinuousLinearMap.id ℝ R)).le.trans norm_id_le
  let BInv (k : ℕ) := H*profileTimeFactor L k
  let BM (k : ℕ) := J*profileTimeFactor L k
  let BInner (k : ℕ) := (3*J*H)*((k:ℝ)+1)^1*profileTimeFactor L k
  have hPosI (k : ℕ) : 0 ≤ BInv k := mul_nonneg hH (profileTimeFactor_nonneg hL k)
  have hPosM (k : ℕ) : 0 ≤ BM k := mul_nonneg hJ (profileTimeFactor_nonneg hL k)
  have hPosInner (k : ℕ) : 0 ≤ BInner k := mul_nonneg (by positivity) (profileTimeFactor_nonneg hL k)
  have hInnerSmooth : ContDiffOn ℝ ∞ (fun z => dM z*inv z) S := hdM.mul hInv
  have hOuterSmooth : ContDiffOn ℝ ∞ (fun z => inv z*(dM z*inv z)) S := hInv.mul hInnerSmooth
  have hInvRate (t : I) (x : D) : HasDerivWithinAt (fun s => inv (s,x))
      ((minus ∘ fun z => inv z*(dM z*inv z)) (t,x)) I (t:ℝ) := by
    simpa only [Function.comp_apply,minus,neg_apply,id_apply,mul_assoc] using
      hasDerivWithinAt_ringInverse_of_isUnit (hRate t x) (hUnit (t,x) ⟨t.property,mem_univ x⟩)
  have hAll (k : ℕ) (hk : k ≤ N+1) : ProfileTotalJetBound T inv k 0 a r BInv := by
    induction k with
    | zero => exact hZero
    | succ j ih =>
      have hj := Nat.le_of_succ_le_succ hk
      have hIj := ih (hj.trans (Nat.le_succ N))
      have hDj : ProfileTotalJetBound T dM j 1 a r BM := fun t k hkj x m => hBound t k (hkj.trans hj) x m
      have hInner : ProfileTotalJetBound T (fun z => dM z*inv z) j 1 a r BInner := by
        have hb := ProfileTotalJetBound.bilinear hT B hB ha hr hPosM hPosI hdM hInv hDj hIj
        refine hb.mono_budget hr fun k _ => ?_
        simpa only [BM,BInv,BInner,pow_zero,mul_one,Nat.zero_add] using sum_profileTimeFactors_mul_le hL hJ hH k 0
      have hOuter := ProfileTotalJetBound.bilinear hT B hB ha hr hPosI hPosInner hInv hInnerSmooth hIj hInner
      have hNeg := hOuter.map hT minus hOuterSmooth
      refine profileTotalJetBound_succ_of_rate hT (v := minus ∘ fun z => inv z*(dM z*inv z)) hInvRate hZero ?_
      refine hNeg.mono_budget hr fun k _ => ?_
      have hSum := sum_profileTimeFactors_mul_le hL hH (show 0 ≤ 3*J*H by positivity) k 1
      have hk₀ := profileTimeFactor_nonneg hL k
      calc
        _ ≤ ∑ i ∈ Finset.range (k+1), 3*(BInv i*BInner (k-i)) :=
          mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num)
            (mul_nonneg (hPosI _) (hPosInner _))) hMinus
        _ ≤ 3*H*(3*J*H)*((k:ℝ)+1)^2*profileTimeFactor L k := hSum
        _ = H*(9*H*J)*((k:ℝ)+1)^2*profileTimeFactor L k := by ring
        _ ≤ (H*L)*((k:ℝ)+1)^2*profileTimeFactor L k := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrow hH) (sq_nonneg _)) hk₀
        _ = _ := by change _ = H*profileTimeFactor L (k+1); rw [profileTimeFactor_succ]; ring
  exact hAll (N+1) le_rfl

end ChaplyginBlowup.Ray
