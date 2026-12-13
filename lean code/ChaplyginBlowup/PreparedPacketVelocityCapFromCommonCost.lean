import ChaplyginBlowup.SoundProfileClosedVelocityJacobian
import ChaplyginBlowup.SoundProfileClosedStateCost

/-! A fixed physical velocity-Jacobian cap on the actual finite phase graph.
The logarithmic gate pays only the slow and higher packet terms. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option synthInstance.maxHeartbeats 850000 in
set_option maxHeartbeats 14000000 in
theorem ClosedSoundProfilePrefix.preparedVelocityCap_of_commonCost
    {T w R Peak freq Dₐ Dφ F Pfast Jold P₀ U UA Ξ Ldata : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp
      (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (hU : 1 ≤ U) (hAU : UA ≤ U) (hPeakU : Peak ≤ Real.exp U) (hCommon : P.CommonCostBound U UA)
    (hData : U ≤ Ldata*Ξ) (hFd : F*Dₐ ≤ Real.exp U) (hφCost : 1+Dφ ≤ Real.exp U)
    (hOld : 0 ≤ Jold) (hFast : 0 ≤ Pfast) (hP₀ : Jold+Pfast+2 ≤ P₀) :
    let Lf := soundFibreEquiv.symm.toContinuousLinearMap
    let Cstate := 20+5*(N:ℝ)+‖Lf‖
    let Jcap := Jold+Pfast+1
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Z (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
      (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    ((Cstate+7)*Ldata)*Ξ ≤ Real.log freq →
    0 ≤ Jcap ∧ Jcap+1 ≤ P₀ ∧ Jcap ≤ P₀^276 ∧
    ∀ v₁ : SpaceTime → Space, ContDiff ℝ 2 v₁ → EqOn v₁ (Prod.fst ∘ Z) S →
      (∀ z ∈ O, DifferentiableAt ℝ v z ∧ ‖velocityJacobian v z‖ ≤ Jold) →
      (∀ z ∈ O, DifferentiableAt ℝ a z ∧ DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ f (freq*φ z) ∧
        ‖fderiv ℝ a z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧ |f (freq*φ z)| ≤ F ∧
        |deriv f (freq*φ z)| * ‖a z‖*‖fderiv ℝ φ z‖ ≤ Pfast) →
      ∀ z ∈ S, ‖velocityJacobian v₁ z‖ ≤ Jcap := by
  intro Lf Cstate Jcap S O Z hGate
  have hJcap : 0 ≤ Jcap := by dsimp only [Jcap]; positivity
  have hReserve : Jcap+1 ≤ P₀ := by dsimp only [Jcap]; linarith only [hP₀]
  have hP₀' : 1 ≤ P₀ := (le_add_of_nonneg_left hJcap).trans hReserve
  refine ⟨hJcap,hReserve,?_,?_⟩
  · exact ((le_add_of_nonneg_right zero_le_one).trans hReserve).trans
      (le_self_pow₀ hP₀' (by decide : 276 ≠ 0))
  intro v₁ hv₁ hRep hv hWave z hz
  let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
  let Bflow := ‖Lf‖*Bword*weight 1 P.A P.r
  let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
  have hState := P.stateCaps_le_exp_of_commonCost hU hPeak hPeakU hCommon hAU
  have hBflow : 0 ≤ Bflow := hState.1
  have hNflow : (N:ℝ)*Bflow ≤ Real.exp (Cstate*U) := hState.2.2.1
  have hCard : ((Finset.Icc 2 N).card:ℝ) ≤ N := by
    exact_mod_cast (show (Finset.Icc 2 N).card ≤ N by rw [Nat.card_Icc]; omega)
  have hC : C ≤ Real.exp (Cstate*U) := (mul_le_mul_of_nonneg_right hCard hBflow).trans hNflow
  have hm : T/2 ∈ Ioo (0:ℝ) T := ⟨by linarith only [hT],by linarith only [hT]⟩
  have hdφ := (norm_nonneg _).trans (hWave (T/2,0) ⟨hm,mem_univ _⟩).2.2.2.2.1
  have hφ₀ : 0 ≤ 1+Dφ := by positivity
  have hCstate : 0 ≤ Cstate := by dsimp only [Cstate]; positivity
  have hFive : 5 ≤ Real.exp (5*U) :=
    (le_mul_of_one_le_right (by norm_num) hU).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hSlow : 5*C*(1+Dφ) ≤ Real.exp ((Cstate+6)*U) := calc
    _ ≤ (5*Real.exp (Cstate*U))*Real.exp U :=
      mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num)) hφCost hφ₀ (by positivity)
    _ ≤ Real.exp (5*U)*Real.exp (Cstate*U)*Real.exp U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFive (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have hSum : F*Dₐ+5*C*(1+Dφ) ≤ Real.exp ((Cstate+7)*U) := calc
    _ ≤ Real.exp U+Real.exp ((Cstate+6)*U) := add_le_add hFd hSlow
    _ ≤ 2*Real.exp ((Cstate+6)*U) := by
      rw [two_mul]
      have hExponent : U ≤ (Cstate+6)*U :=
        le_mul_of_one_le_left (zero_le_one.trans hU) (by linarith only [hCstate])
      exact add_le_add (Real.exp_le_exp.mpr hExponent) le_rfl
    _ ≤ Real.exp U*Real.exp ((Cstate+6)*U) :=
      mul_le_mul_of_nonneg_right (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hFreq : Real.exp ((Cstate+7)*U) ≤ freq := by
    rw [← Real.exp_log (zero_lt_one.trans_le hf)]
    apply Real.exp_le_exp.mpr
    rw [mul_assoc] at hGate
    exact (mul_le_mul_of_nonneg_left hData (by positivity)).trans hGate
  have hRem : (F*Dₐ+5*C*(1+Dφ))*freq⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hSum.trans hFreq) (by positivity)).trans_eq
      (mul_inv_cancel₀ (zero_lt_one.trans_le hf).ne')
  have hVel := P.closedVelocityJacobian_le hN hT hf hPeak hAmp v₁ hv₁ hRep hv hWave z hz
  exact hVel.trans (add_le_add (le_refl (Jold+Pfast)) hRem)

end ChaplyginBlowup.Acoustic
