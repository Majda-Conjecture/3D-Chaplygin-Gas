import ChaplyginBlowup.ProfileTransverseGramTotalJet

/-! The reciprocal squared phase norm is the inverse Gram scalar of
the one-dimensional phase frame. Its finite time-grade cost is the
same inverse estimate already used by the transverse frame. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight Variational

set_option maxHeartbeats 8000000 in
theorem profile_phaseReciprocal_totalJetBound {T a r H L K : ℝ} (hT : 0 < T)
    (b b₁ : SpaceTime → Space) (N : ℕ) (ha : 0 ≤ a) (hr : 0 < r) (hH : 0 ≤ H) (hL : 0 ≤ L) (hK : 0 < K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (j : ℕ) := H*profileTimeFactor L j
    let inv (z : SpaceTime) := (⟪b z,b z⟫:ℝ)⁻¹
    ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ b₁ S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => b (s,x)) (b₁ (t,x)) I (t:ℝ)) →
    (∀ z ∈ S, 1 ≤ K*‖b z‖) →
    ProfileTotalJetBound T b N 0 a r W → ProfileTotalJetBound T b₁ N 1 a r W →
    let radius := 2*r*(1+3*K^2*H^2)
    let C := 2*K^2
    let J := 6*H^2*((N:ℝ)+1)
    let L' := max L (1+9*C*J)
    ContDiffOn ℝ ∞ inv S ∧ ProfileTotalJetBound T inv (N+1) 0 a radius (fun j => C*profileTimeFactor L' j) := by
  intro I S W inv hb hb₁ hRate hLow hB hB₁ radius C J L'
  let Lq := (toSpanSingletonLIE ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let Q := Lq ∘ b
  let Q₁ := Lq ∘ b₁
  let U (z : SpaceTime) := Ring.inverse (gramOperator (Q z))
  have hLimit : ‖Lq‖ ≤ 1 := Lq.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact ((toSpanSingletonLIE ℝ Space).norm_map x).le
  have hQ : ContDiffOn ℝ ∞ Q S := Lq.contDiff.comp_contDiffOn hb
  have hQ₁ : ContDiffOn ℝ ∞ Q₁ S := Lq.contDiff.comp_contDiffOn hb₁
  have hQR (t : I) (x : Space) : HasDerivWithinAt (fun s => Q (s,x)) (Q₁ (t,x)) I (t:ℝ) :=
    Lq.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (hRate t x)
  have hW (k : ℕ) : 0 ≤ W k := mul_nonneg hH (profileTimeFactor_nonneg hL k)
  have hQj : ProfileTotalJetBound T Q N 0 a r W :=
    (hB.map hT Lq hb).mono_budget hr.le (fun j _ => mul_le_of_le_one_left (hW j) hLimit)
  have hQ₁j : ProfileTotalJetBound T Q₁ N 1 a r W :=
    (hB₁.map hT Lq hb₁).mono_budget hr.le (fun j _ => mul_le_of_le_one_left (hW j) hLimit)
  have hFiber (z : SpaceTime) (hz : z ∈ S) (u : ℝ) : ‖u‖ ≤ K*‖Q z u‖ := by
    change ‖u‖ ≤ K*‖u • b z‖
    rw [norm_smul]
    calc
      ‖u‖ = ‖u‖*1 := (mul_one _).symm
      _ ≤ ‖u‖*(K*‖b z‖) := mul_le_mul_of_nonneg_left (hLow z hz) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨hU,hUj⟩ := profile_transverseGramInverse_totalJetBound hT Q Q₁ ha hr hH hL hK
    hQ hQ₁ hQR hFiber hQj hQ₁j
  let ev := ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
  have hEv : ‖ev‖ ≤ 1 := ev.opNorm_le_bound zero_le_one fun A => by
    change ‖A 1‖ ≤ 1*‖A‖
    rw [one_mul]
    simpa only [norm_one,mul_one] using A.le_opNorm (1:ℝ)
  have hEq : EqOn inv (ev ∘ U) S := by
    intro z hz
    let G := gramOperator (Q z)
    have hG : IsUnit G := (gramOperator_isUnit_and_inverse_norm_le_of_frameBound (Q z) hK (hFiber z hz)).1
    have hOne : G 1 = ⟪b z,b z⟫ := by
      have h := gramOperator_inner (Q z) (1:ℝ) 1
      change ⟪G 1, (1:ℝ)⟫ = ⟪(1:ℝ) • b z,(1:ℝ) • b z⟫ at h
      simpa only [RCLike.inner_apply,conj_trivial,mul_one,one_mul,one_smul] using h
    have hVal (x : ℝ) : G x = x*⟪b z,b z⟫ := by
      have h := G.map_smul x (1:ℝ)
      rw [smul_eq_mul,mul_one,hOne,smul_eq_mul] at h
      exact h
    have hInv := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) (Ring.mul_inverse_cancel G hG)
    change G (U z 1) = 1 at hInv
    rw [hVal] at hInv
    change (⟪b z,b z⟫:ℝ)⁻¹ = U z 1
    exact (eq_inv_of_mul_eq_one_left hInv).symm
  have hUC : ContDiffOn ℝ ∞ (ev ∘ U) S := ev.contDiff.comp_contDiffOn hU
  have hC (j : ℕ) : 0 ≤ C*profileTimeFactor L' j := by
    exact mul_nonneg (by dsimp only [C]; positivity) (profileTimeFactor_nonneg (hL.trans (le_max_left _ _)) j)
  have hρ : 0 ≤ radius := by dsimp only [radius]; positivity
  have hMapped := (hUj.map hT ev hU).mono_budget hρ (fun j _ => mul_le_of_le_one_left (hC j) hEv)
  refine ⟨hUC.congr hEq,?_⟩
  intro t j hj x m
  have hSliced : profileSlabTimeSlice T inv j t = profileSlabTimeSlice T (ev ∘ U) j t := by
    funext x
    exact iteratedDerivWithin_congr (fun s hs => hEq (show (s,x) ∈ S from ⟨hs,mem_univ x⟩)) t.property
  rw [hSliced]
  exact hMapped t j hj x m

end ChaplyginBlowup.Acoustic
