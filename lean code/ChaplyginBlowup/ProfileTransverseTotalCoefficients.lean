import ChaplyginBlowup.ProfileTransverseGramTotalJet

/-! Total-order bounds for the actual transverse generator and the
actual projected forcing on the same closed time interval. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight Variational

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 4400000 in
theorem profile_transverseCoefficients_totalJetBound {T a r H L₀ K : ℝ} {N p : ℕ} (hT : 0 < T)
    (Q Q₁ : ℝ × D → E →L[ℝ] F) (f : ℝ × D → F) (Hf : ℕ → ℝ)
    (ha : 0 ≤ a) (hr : 0 < r) (hH : 0 ≤ H) (hL₀ : 0 ≤ L₀) (hK : 0 < K) (hHf : ∀ k, 0 ≤ Hf k) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set D)
    let B (k : ℕ) := H*profileTimeFactor L₀ k
    ContDiffOn ℝ ∞ Q S → ContDiffOn ℝ ∞ Q₁ S → ContDiffOn ℝ ∞ f S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => Q (s,x)) (Q₁ (t,x)) I (t:ℝ)) →
    (∀ z ∈ S, ∀ u, ‖u‖ ≤ K*‖Q z u‖) →
    ProfileTotalJetBound T Q N 0 a r B → ProfileTotalJetBound T Q₁ N 1 a r B →
    ProfileTotalJetBound T f N p a r Hf →
    let P (z : ℝ × D) := (Ring.inverse (gramOperator (Q z))).comp (Q z).adjoint
    let A (z : ℝ × D) := -(2:ℝ) • (P z).comp (Q₁ z)
    let g (z : ℝ × D) := P z (f z)
    let R := 2*r*(1+3*K^2*H^2)
    let C := 2*K^2
    let L := max L₀ (1+9*C*(6*H^2*((N:ℝ)+1)))
    let CQ (k : ℕ) := H*profileTimeFactor L k
    let CI (k : ℕ) := C*profileTimeFactor L k
    let CP (k : ℕ) := ∑ j ∈ range (k+1), 3*(CI j*CQ (k-j))
    let CA (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(CP j*CQ (k-j)))
    let Cg (k : ℕ) := ∑ j ∈ range (k+1), 3*(CP j*Hf (k-j))
    ContDiffOn ℝ ∞ P S ∧ ContDiffOn ℝ ∞ A S ∧ ContDiffOn ℝ ∞ g S ∧
    ProfileTotalJetBound T P N 0 a R CP ∧ ProfileTotalJetBound T A N 1 a R CA ∧
    ProfileTotalJetBound T g N p a R Cg := by
  intro I S B hQ hQ₁ hf hRate hFiber hB hB₁ hF P A g R C L CQ CI CP CA Cg
  let U (z : ℝ × D) := Ring.inverse (gramOperator (Q z))
  obtain ⟨hU,hI⟩ := profile_transverseGramInverse_totalJetBound hT Q Q₁ ha hr hH hL₀ hK
    hQ hQ₁ hRate hFiber hB hB₁
  have hR : r ≤ R := by
    have hBprod : 0 ≤ 3*K^2*H^2 := by positivity
    have hOne : 1 ≤ 2*(1+3*K^2*H^2) := by linarith only [hBprod]
    calc
      r = r*1 := (mul_one r).symm
      _ ≤ r*(2*(1+3*K^2*H^2)) := mul_le_mul_of_nonneg_left hOne hr.le
      _ = R := by dsimp only [R]; ring
  have hR₀ := hr.le.trans hR
  have hL : 0 ≤ L := hL₀.trans (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK₀ (k : ℕ) : 0 ≤ B k := mul_nonneg hH (profileTimeFactor_nonneg hL₀ k)
  have hCQ (k : ℕ) : 0 ≤ CQ k := mul_nonneg hH (profileTimeFactor_nonneg hL k)
  have hCI (k : ℕ) : 0 ≤ CI k := mul_nonneg hC (profileTimeFactor_nonneg hL k)
  have hCP (k : ℕ) : 0 ≤ CP k := sum_nonneg fun j _ => mul_nonneg (by norm_num) (mul_nonneg (hCI j) (hCQ _))
  have hTime (k : ℕ) : B k ≤ CQ k := by
    apply mul_le_mul_of_nonneg_left _ hH
    unfold profileTimeFactor
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL₀ (le_max_left _ _) _) (sq_nonneg _)
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContDiffOn ℝ ∞ (fun z => (Q z).adjoint) S := adj.contDiff.comp_contDiffOn hQ
  have hP : ContDiffOn ℝ ∞ P S := hU.clm_comp hAdj
  have hAS : ContDiffOn ℝ ∞ (fun z => (P z).comp (Q₁ z)) S := hP.clm_comp hQ₁
  have hA : ContDiffOn ℝ ∞ A S := hAS.const_smul (-(2:ℝ))
  have hg : ContDiffOn ℝ ∞ g S := hP.clm_apply hf
  have hQb : ProfileTotalJetBound T Q N 0 a R CQ :=
    (hB.mono_radius hr.le hR fun k _ => hK₀ k).mono_budget hR₀ fun k _ => hTime k
  have hQ₁b : ProfileTotalJetBound T Q₁ N 1 a R CQ :=
    (hB₁.mono_radius hr.le hR fun k _ => hK₀ k).mono_budget hR₀ fun k _ => hTime k
  have hUb : ProfileTotalJetBound T U N 0 a R CI := fun t k hk x m => hI t k (hk.trans (Nat.le_succ N)) x m
  have hAdjb := hQb.adjoint hT hR₀ hCQ hQ
  have hPb : ProfileTotalJetBound T P N 0 a R CP :=
    hUb.clm_comp hT ha hR₀ hCI hCQ hU hAdj hAdjb
  have hRaw := hPb.clm_comp hT ha hR₀ hCP hCQ hP hQ₁ hQ₁b
  let twoNeg := (-(2:ℝ)) • ContinuousLinearMap.id ℝ (E →L[ℝ] E)
  have hNorm : ‖twoNeg‖ ≤ 2 := by
    refine twoNeg.opNorm_le_bound (by norm_num) fun M => ?_
    change ‖(-(2:ℝ)) • M‖ ≤ 2*‖M‖
    refine ((-(2:ℝ)) • M).opNorm_le_bound (by positivity) fun x => ?_
    rw [smul_apply,norm_smul,norm_neg,Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    exact (mul_le_mul_of_nonneg_left (M.le_opNorm x) (by norm_num)).trans_eq (mul_assoc _ _ _).symm
  have hAb : ProfileTotalJetBound T A N 1 a R CA :=
    (hRaw.map hT twoNeg hAS).mono_budget hR₀ fun k _ => mul_le_mul_of_nonneg_right hNorm
      (sum_nonneg fun j _ => mul_nonneg (by norm_num) (mul_nonneg (hCP j) (hCQ _)))
  have hFb := hF.mono_radius hr.le hR fun k _ => hHf k
  have hgb : ProfileTotalJetBound T g N p a R Cg := by
    simpa only [Nat.zero_add] using hPb.clm_apply hT ha hR₀ hCP hHf hP hf hFb
  exact ⟨hP,hA,hg,hPb,hAb,hgb⟩

end ChaplyginBlowup.Ray
