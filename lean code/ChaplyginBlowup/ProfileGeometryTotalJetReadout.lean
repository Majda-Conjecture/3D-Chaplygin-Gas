import ChaplyginBlowup.ProfileLagrangianTotalBudgets
import ChaplyginBlowup.TransverseFrameLabelLift
import ChaplyginBlowup.TransverseLabelAngleDerivativeNorm

/-! The actual frame, its time rate, and inverse transport coefficient
preserve the total grades in the original label-angle coordinates. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ProfileTotalJetBound.labelAngleLift {T a r : ℝ} {u : SpaceTime → E} {N p : ℕ} {H : ℕ → ℝ}
    (hT : 0 < T) (hr : 0 ≤ r) (hH : ∀ k, 0 ≤ H k)
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set Space))) (h : ProfileTotalJetBound T u N p a r H) :
    ∀ (t : Icc (0:ℝ) T) k, k ≤ N → ∀ (x : Space × ℝ) m,
      ‖orderedWordJet transverseLabelAngleAxis
        (fun y : Space × ℝ => iteratedDerivWithin k (fun s => u (s,y.1)) (Icc 0 T) t) x m‖ ≤
        H k*weight (m+k+p) a (2*r) := by
  intro t k hk x m
  let f := profileSlabTimeSlice T u k t
  have hf := profileSlabTimeSlice_contDiff hT hu k t
  obtain ⟨hF,hD⟩ := norm_iteratedFDerivWithin_labelAngleLift_le isOpen_univ f hf.contDiffOn
  have hSet : Prod.fst ⁻¹' (univ : Set Space) = (univ : Set (Space × ℝ)) := preimage_univ
  rw [hSet] at hF hD
  have hAxis (i : Fin 4) : ‖transverseLabelAngleAxis i‖ ≤ 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [transverseLabelAngleAxis,Fin.lastCases_last]
      simp [Prod.norm_def]
    · simp [transverseLabelAngleAxis,Fin.lastCases_castSucc,Prod.norm_def,axis,PiLp.norm_single]
  have hJet := norm_orderedWordJet_le_of_iteratedFDerivWithin isOpen_univ (mem_univ x)
    transverseLabelAngleAxis zero_le_one hAxis _ hF m
  have hs : Real.sqrt (Fintype.card (Fin 4)) = (2:ℝ) := by rw [Fintype.card_fin]; norm_num
  rw [hs,mul_one] at hJet
  have hFB : ‖iteratedFDerivWithin ℝ m (fun y : Space × ℝ => f y.1) univ x‖ ≤ H k*weight (m+k+p) a r :=
    (hD x (mem_univ x) m).trans (by simpa only [iteratedFDerivWithin_univ] using h t k hk x.1 m)
  refine hJet.trans ((mul_le_mul_of_nonneg_right hFB (by positivity)).trans ?_)
  have hPow : (2:ℝ)^m ≤ 2^(m+k+p) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hW : 0 ≤ weight (m+k+p) a r := by unfold weight; positivity
  calc
    _ ≤ (H k*weight (m+k+p) a r)*2^(m+k+p) := mul_le_mul_of_nonneg_left hPow (mul_nonneg (hH k) hW)
    _ = _ := by simp only [weight,mul_pow]; ring

set_option maxHeartbeats 2600000 in
theorem profile_geometry_totalJetBudgets_of_flowData {T a r H L : ℝ} (hT : 0 < T)
    (X Y v : SpaceTime → Space) (R : E →L[ℝ] Space) (N : ℕ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hH : 0 ≤ H) (hL : 0 ≤ L) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let F := velocityJacobian X
    let G := velocityJacobian Y ∘ flowLift X
    let V := v ∘ flowLift X
    let K (k : ℕ) := H*profileTimeFactor L k
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, Y (t,X (t,x)) = x) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    ProfileTotalJetBound T F N 0 a r K → ProfileTotalJetBound T G N 0 a r K →
    ProfileTotalJetBound T V N 0 a r K →
    let Q (z : SpaceTime) := (F z).comp R
    let Q₁ (z : SpaceTime) := (velocityJacobian v (flowLift X z)).comp (Q z)
    let A (z : SpaceTime) : Space × ℝ := (G z (V z),0)
    ProfileTotalJetBound T Q N 0 a r (fun k => ‖R‖*K k) ∧
    ProfileTotalJetBound T Q₁ N 1 a r (fun k => ‖R‖*K k) ∧
    ProfileTotalJetBound T A N 0 a r (fun k => 3*H*H*((k:ℝ)+1)*profileTimeFactor L k) := by
  intro I S F G V K hX hY hv hPath hYX hXY hFj hGj hVj Q Q₁ A
  obtain ⟨hV,hF,hG,hRates⟩ := profile_lagrangianFlowDifferentials hT X Y v hX hY hv hPath hYX hXY
  let J := (compL ℝ E Space Space).flip R
  have hJ : ‖J‖ ≤ ‖R‖ := J.opNorm_le_bound (norm_nonneg R) fun B =>
    (B.opNorm_comp_le R).trans_eq (mul_comm _ _)
  have hK (k : ℕ) : 0 ≤ K k := mul_nonneg hH (profileTimeFactor_nonneg hL k)
  have hQ : ProfileTotalJetBound T Q N 0 a r (fun k => ‖R‖*K k) :=
    (hFj.map hT J hF).mono_budget hr fun k _ => mul_le_mul_of_nonneg_right hJ (hK k)
  let DV := velocityJacobian V
  have hDV : ContDiffOn ℝ ∞ DV S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hV 0).1
  have hDVj : ProfileTotalJetBound T DV N 1 a r K := hVj.spatialDifferential hT hV
  have hDQj := (hDVj.map hT J hDV).mono_budget hr fun k _ => mul_le_mul_of_nonneg_right hJ (hK k)
  have hEq (t : I) (x : Space) : Q₁ (t,x) = (J ∘ DV) (t,x) := by
    obtain ⟨_,hGF,hM,_,_⟩ := hRates t x
    change ((velocityJacobian v (flowLift X (t,x)) * velocityJacobian X (t,x))).comp R =
      (velocityJacobian V (t,x)).comp R
    rw [hM,mul_assoc,hGF,mul_one]
  have hQ₁ : ProfileTotalJetBound T Q₁ N 1 a r (fun k => ‖R‖*K k) := by
    intro t k hk x m
    have he : profileSlabTimeSlice T Q₁ k t = profileSlabTimeSlice T (J ∘ DV) k t := by
      funext y
      unfold profileSlabTimeSlice
      exact iteratedDerivWithin_congr (fun s hs => hEq ⟨s,hs⟩ y) t.property
    rw [he]
    exact hDQj t k hk x m
  let B : (Space →L[ℝ] Space) →L[ℝ] Space →L[ℝ] Space := (ContinuousLinearMap.apply ℝ Space).flip
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun M => by
    refine (B M).opNorm_le_bound (by positivity) fun u => ?_
    simpa only [B,flip_apply,apply_apply,one_mul] using M.le_opNorm u
  let inc := inl ℝ Space ℝ
  have hInc : ‖inc‖ ≤ 1 := inc.opNorm_le_bound zero_le_one fun x => by simp [inc,Prod.norm_def]
  have hGV := ProfileTotalJetBound.bilinear hT B hB ha hr hK hK hG hV hGj hVj
  let C (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
  have hGV' : ProfileTotalJetBound T (fun z => G z (V z)) N 0 a r C := by
    apply hGV.mono_budget hr
    intro k _
    simpa only [K,C,pow_zero,mul_one,Nat.zero_add,pow_one] using sum_profileTimeFactors_mul_le hL hH hH k 0
  refine ⟨hQ,hQ₁,?_⟩
  exact (hGV'.map hT inc (hG.clm_apply hV)).mono_budget hr fun k _ =>
    mul_le_of_le_one_left (mul_nonneg (by positivity : 0 ≤ 3*H*H*((k:ℝ)+1)) (profileTimeFactor_nonneg hL k)) hInc

end ChaplyginBlowup.Ray
