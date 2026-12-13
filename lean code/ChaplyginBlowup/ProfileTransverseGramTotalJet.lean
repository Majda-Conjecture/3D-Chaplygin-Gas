import ChaplyginBlowup.ProfileTotalJetRingInverse
import ChaplyginBlowup.ProfileTotalJetLinearAlgebra
import ChaplyginBlowup.DerivativeWeightRingInverseRecurrence
import ChaplyginBlowup.GramInverseFrameBound

/-! The Gram inverse used in the transverse equation has mixed bounds
from the actual frame and its one-sided rate. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight Variational

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem ProfileTotalJetBound.adjoint {T a r : ℝ} {N p : ℕ} {H : ℕ → ℝ}
    {Q : ℝ × D → E →L[ℝ] F} (hT : 0 < T) (hr : 0 ≤ r) (hH : ∀ k, 0 ≤ H k)
    (hQ : ContDiffOn ℝ ∞ Q (Icc (0:ℝ) T ×ˢ (univ : Set D))) (h : ProfileTotalJetBound T Q N p a r H) :
    ProfileTotalJetBound T (fun z => (Q z).adjoint) N p a r H := by
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have ha : ‖adj‖ ≤ 1 := adj.opNorm_le_bound zero_le_one fun M => by
    change ‖M.adjoint‖ ≤ 1*‖M‖
    simp
  exact (h.map hT adj hQ).mono_budget hr fun k _ => mul_le_of_le_one_left (hH k) ha

set_option maxHeartbeats 4800000 in
theorem profile_transverseGramInverse_totalJetBound {T a r H L₀ K : ℝ} {N : ℕ} (hT : 0 < T)
    (Q Q₁ : ℝ × D → E →L[ℝ] F) (ha : 0 ≤ a) (hr : 0 < r) (hH : 0 ≤ H) (hL₀ : 0 ≤ L₀) (hK : 0 < K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set D)
    let B (k : ℕ) := H*profileTimeFactor L₀ k
    ContDiffOn ℝ ∞ Q S → ContDiffOn ℝ ∞ Q₁ S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => Q (s,x)) (Q₁ (t,x)) I (t:ℝ)) →
    (∀ z ∈ S, ∀ u, ‖u‖ ≤ K*‖Q z u‖) →
    ProfileTotalJetBound T Q N 0 a r B → ProfileTotalJetBound T Q₁ N 1 a r B →
    let U (z : ℝ × D) := Ring.inverse (gramOperator (Q z))
    let R := 2*r*(1+3*K^2*H^2)
    let C := 2*K^2
    let J := 6*H^2*((N:ℝ)+1)
    let L := max L₀ (1+9*C*J)
    ContDiffOn ℝ ∞ U S ∧ ProfileTotalJetBound T U (N+1) 0 a R (fun k => C*profileTimeFactor L k) := by
  intro I S B hQ hQ₁ hRate hFiber hB hB₁ U R C J L
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let A := adj ∘ Q
  let A₁ := adj ∘ Q₁
  let M (z : ℝ × D) := gramOperator (Q z)
  let d₁ (z : ℝ × D) := (A₁ z).comp (Q z)
  let d₂ (z : ℝ × D) := (A z).comp (Q₁ z)
  let dM (z : ℝ × D) := d₁ z+d₂ z
  have hA : ContDiffOn ℝ ∞ A S := adj.contDiff.comp_contDiffOn hQ
  have hA₁ : ContDiffOn ℝ ∞ A₁ S := adj.contDiff.comp_contDiffOn hQ₁
  have hM : ContDiffOn ℝ ∞ M S := hA.clm_comp hQ
  have hd₁ : ContDiffOn ℝ ∞ d₁ S := hA₁.clm_comp hQ
  have hd₂ : ContDiffOn ℝ ∞ d₂ S := hA.clm_comp hQ₁
  have hdM : ContDiffOn ℝ ∞ dM S := hd₁.add hd₂
  have hB₀ (k : ℕ) : 0 ≤ B k := mul_nonneg hH (profileTimeFactor_nonneg hL₀ k)
  have hAdj : ProfileTotalJetBound T A N 0 a r B := hB.adjoint hT hr.le hB₀ hQ
  have hAdj₁ : ProfileTotalJetBound T A₁ N 1 a r B := hB₁.adjoint hT hr.le hB₀ hQ₁
  let CB (k : ℕ) := ∑ j ∈ range (k+1), 3*(B j*B (k-j))
  have hMJet : ProfileTotalJetBound T M N 0 a r CB :=
    hAdj.clm_comp hT ha hr.le hB₀ hB₀ hA hQ hB
  have hD₁Jet : ProfileTotalJetBound T d₁ N 1 a r CB :=
    hAdj₁.clm_comp hT ha hr.le hB₀ hB₀ hA₁ hQ hB
  have hD₂Jet : ProfileTotalJetBound T d₂ N 1 a r CB :=
    hAdj.clm_comp hT ha hr.le hB₀ hB₀ hA hQ₁ hB₁
  have hDJets : ProfileTotalJetBound T dM N 1 a r (fun k => CB k+CB k) := hD₁Jet.add hT hd₁ hd₂ hD₂Jet
  have hUnitNorm (z : ℝ × D) (hz : z ∈ S) : IsUnit (M z) ∧ ‖U z‖ ≤ K^2 :=
    gramOperator_isUnit_and_inverse_norm_le_of_frameBound (Q z) hK (hFiber z hz)
  have hU (z : ℝ × D) (hz : z ∈ S) : IsUnit (M z) := (hUnitNorm z hz).1
  have hD (t : I) (x : D) : HasDerivWithinAt (fun s => M (s,x)) (dM (t,x)) I (t:ℝ) :=
    gramOperator_hasDerivWithinAt (hRate t x)
  have hR₁ : r ≤ R := by
    have hBprod : 0 ≤ 3*K^2*H^2 := by positivity
    have hOne : 1 ≤ 2*(1+3*K^2*H^2) := by linarith only [hBprod]
    calc
      r = r*1 := (mul_one r).symm
      _ ≤ r*(2*(1+3*K^2*H^2)) := mul_le_mul_of_nonneg_left hOne hr.le
      _ = R := by dsimp only [R]; ring
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hL : 0 ≤ L := hL₀.trans (le_max_left _ _)
  have hGrow : 9*C*J ≤ L := (le_add_of_nonneg_left zero_le_one).trans (le_max_right _ _)
  have hSlice (t : I) : profileSlabTimeSlice T M 0 t = fun y => M (t,y) := by
    funext y
    change iteratedDerivWithin 0 (fun s => M (s,y)) I t = M (t,y)
    rw [iteratedDerivWithin_zero]
  have hCB : CB 0 = 3*H^2 := by simp [CB,B,profileTimeFactor,pow_two]
  have hInv₀ : ProfileMixedJetBound T U 0 a R C := by
    apply (profileMixedJetBound_zero_iff (u := U)).mpr
    intro t x m
    have hSmooth : ContDiff ℝ ∞ (fun y => M (t,y)) := by
      rw [← hSlice t]
      exact profileSlabTimeSlice_contDiff hT hM 0 t
    have hData (j : ℕ) (_ : 0 < j) :
        ‖iteratedFDerivWithin ℝ j (fun y => M (t,y)) univ x‖ ≤ (3*H^2)*weight j a r := by
      have h := hMJet t 0 (Nat.zero_le N) x j
      simpa only [hSlice t,hCB,iteratedFDerivWithin_univ,Nat.add_zero] using h
    have hI := norm_iteratedFDerivWithin_ringInverse_le_weight_recurrence uniqueDiffOn_univ (mem_univ x)
      (fun y => M (t,y)) hSmooth.contDiffOn (fun y _ => hU (t,y) ⟨t.property,mem_univ y⟩)
      ha (show 0 ≤ 3*H^2 by positivity) (sq_nonneg K) hr (hUnitNorm (t,x) ⟨t.property,mem_univ x⟩).2 hData m
    have hRadius : 2*r*(1+K^2*(3*H^2)) = R := by dsimp only [R]; ring
    rw [hRadius] at hI
    have hR : 0 ≤ R := hr.le.trans hR₁
    have hW : 0 ≤ weight m a R := by unfold weight; positivity
    refine (by simpa only [iteratedFDerivWithin_univ] using hI :
      ‖iteratedFDeriv ℝ m (fun y => U (t,y)) x‖ ≤ C*‖(1 : E →L[ℝ] E)‖*weight m a R).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC norm_id_le) hW
  have hD_bound : ProfileTotalJetBound T dM N 1 a r (fun k => J*profileTimeFactor L k) := by
    refine hDJets.mono_budget hr.le fun k hk => ?_
    have hSum : CB k ≤ 3*H*H*((k:ℝ)+1)*profileTimeFactor L₀ k := by
      simpa only [CB,B,pow_zero,mul_one,Nat.zero_add,pow_one] using sum_profileTimeFactors_mul_le hL₀ hH hH k 0
    have hnk : (k:ℝ) ≤ (N:ℝ) := by exact_mod_cast hk
    have hκ : profileTimeFactor L₀ k ≤ profileTimeFactor L k := by
      unfold profileTimeFactor
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL₀ (le_max_left _ _) _) (sq_nonneg _)
    calc
      _ ≤ (3*H*H*((k:ℝ)+1)*profileTimeFactor L₀ k)+(3*H*H*((k:ℝ)+1)*profileTimeFactor L₀ k) :=
        add_le_add hSum hSum
      _ = (6*H^2*((k:ℝ)+1))*profileTimeFactor L₀ k := by ring
      _ ≤ J*profileTimeFactor L k := mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add hnk (le_refl (1:ℝ))) (by positivity)) hκ
        (profileTimeFactor_nonneg hL₀ k) hJ
  have hD_budget := hD_bound.mono_radius hr.le hR₁ fun k _ => mul_nonneg hJ (profileTimeFactor_nonneg hL k)
  exact profile_ringInverse_totalJetBound hT M dM N ha (hr.le.trans hR₁) hC hJ hL hGrow hM hdM hU hD hInv₀ hD_budget

end ChaplyginBlowup.Ray
