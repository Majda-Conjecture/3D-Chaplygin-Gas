import ChaplyginBlowup.WeightedCompleteFlowFromSoundClass
import ChaplyginBlowup.WeightedParticleFlowZeroFromSoundTrace
import ChaplyginBlowup.CompleteFlowCostOrderEnvelope
import ChaplyginBlowup.ClosedFlowZeroOrderEnvelope
import ChaplyginBlowup.ManuscriptFlowOrderShift

/-! Both directions of the displacement on the actual complete flow
have a common order bound from the same physical velocity trace. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight TimeSobolev

set_option maxHeartbeats 14000000 in
theorem completeFlow_weightedDisplacement_orderEnvelope
    {T : ℝ} (hT : 0 < T) (Φ : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiff ℝ 2 v) (hc : Continuous c) (Pv : ClosedBackgroundSobolevPath hT v 0)
    {K a R L M P H A Kder C G : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hM : 0 ≤ M) (hP : 2 ≤ P)
    (hH : 1 ≤ H) (hA : 0 ≤ A) (hKder : 1 ≤ Kder) (hC : 1 ≤ C) (hG : 1 ≤ G)
    (d : ℕ) (hTcap : 1+T ≤ P^d) (hKcap : K ≤ P^d) (hLcap : L ≤ P^d) (hDcap : 1+M*T/R ≤ P^d)
    (hPlog : Real.log P ≤ C*G)
    (hVlog : Real.log H+Real.log Kder+A+2 ≤ C*G)
    (hMatlog : Real.log (max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖) ≤ C*G)
    (U : List Space → Trace T EnergySpace) (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t)) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (s t : I) (x : Space) := Φ t ((Φ s).symm x)
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let C' := (16*((d:ℝ)+1)+(2:ℝ)^16*(9*(d:ℝ)+23))*C
    ClosedSlabFlowRegularity T X v → (∀ x, Φ 0 x = x) →
    (∀ z ∈ S, ‖velocityJacobian X z‖ ≤ K ∧ ‖inverseFlowJacobian X z‖ ≤ K) →
    (∀ s : I, ContDiff ℝ ∞ ((Φ s).symm : Space → Space)) →
    (∀ (t : I) x, ‖v (t,x)‖ ≤ M ∧ ‖velocityJacobian v (t,x)‖ ≤ L) →
    (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
    (∀ m, ‖spatialSobolevTraceSize U m‖ ≤ H*weight m A Kder) →
    ∀ (m : ℕ) (s t : I), let W := iteratedFDeriv ℝ m (fun x => Y s t x-x)
      MemLp W 2 μ ∧ lpNorm W 2 μ ≤ Real.exp (C'*G*((m:ℝ)+1)^16) := by
  intro I S X Y μ C' hFlow hStart hJac hInv hLow hRep hSize m s t W
  let u (s : I) (x : Space) := soundPerturbation v c (s,x)
  have hu : ∀ s, Continuous (u s) := by
    intro s
    exact (energyPairMap.continuous.comp ((hc.sub continuous_const).prodMk hv.continuous)).comp
      (continuous_const.prodMk continuous_id)
  have hVel (t : I) (x : Space) : (u t x).snd = v (t,x) := rfl
  have hG₀ := zero_le_one.trans hG
  cases m with
  | zero =>
    have hMeasZero : (fun x => X (t, (Φ s).symm x)-x) = fun x => Y s t x-x := rfl
    have h₀ := completeFlow_zeroDisplacement_weightedBound_of_soundTrace hT hFlow hStart hv Pv hK
      (fun z hz => (hJac z hz).1) (fun z hz => (hJac z hz).2) (fun s => ((Φ s).symm : Space → Space)) hInv
      (fun s x => (Φ s).apply_symm_apply x) (fun s x => (Φ s).symm_apply_apply x)
      ha (zero_lt_one.trans_le hR) (zero_le_one.trans hL) hM (fun s x => (hLow s x).1)
      (fun s x => (hLow s x).2) c (U []) hRep s t
    let D := 1+M*T/R
    let C₀ := ((d:ℝ)+1)*C
    have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) hC
    have hPow : P^d ≤ Real.exp (C₀*G) := by
      rw [← Real.exp_log (zero_lt_two.trans_le hP),← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hPlog (Nat.cast_nonneg (α := ℝ) d)
      have hCG : 0 ≤ C*G := mul_nonneg (zero_le_one.trans hC) hG₀
      dsimp only [C₀]
      nlinarith only [h,hCG]
    have hBase : ‖U []‖ ≤ H := by
      have h := norm_coordinate_traceWord_le_sobolevTraceSize U (le_rfl : 0≤0) (fun i : Fin 0 => i.elim0)
      exact (by simpa only [List.ofFn_zero,List.map_nil] using h : ‖U []‖ ≤ ‖spatialSobolevTraceSize U 0‖).trans
        (by simpa [weight] using hSize 0)
    have hBaseExp : ‖U []‖ ≤ Real.exp (C₀*G) := by
      have hLog : Real.log H ≤ C*G := le_trans
        (by linarith only [Real.log_nonneg hKder,hA]) hVlog
      refine hBase.trans ?_
      rw [← Real.exp_log (zero_lt_one.trans_le hH)]
      apply Real.exp_le_exp.mpr
      exact hLog.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (zero_le_one.trans hC) (le_add_of_nonneg_left (Nat.cast_nonneg _))) hG₀)
    have hT₁ : T ≤ P^d := (le_add_of_nonneg_left zero_le_one).trans hTcap
    have hD : 1 ≤ D := by
      dsimp only [D]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hM hT.le) (zero_le_one.trans hR))
    have hBound := closedFlow_zeroDisplacementCost_le_exp hT.le ha ha' hC₀ hG hD hK (norm_nonneg (U []))
      (hT₁.trans hPow) (hDcap.trans hPow) (hKcap.trans hPow) hBaseExp
    have hDist : |(t:ℝ)-(s:ℝ)| ≤ T := abs_le.mpr ⟨by linarith only [t.property.1,s.property.2],
      by linarith only [t.property.2,s.property.1]⟩
    have hBound' := h₀.2.trans ((mul_le_mul_of_nonneg_right hDist (by positivity)).trans hBound)
    have hC' : 16*C₀ ≤ C' := by
      dsimp only [C₀,C']
      calc
        _ = (16*((d:ℝ)+1))*C := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (zero_le_one.trans hC)
    have hExp : Real.exp (16*C₀*G) ≤ Real.exp (C'*G) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC' hG₀)
    rw [hMeasZero] at h₀ hBound'
    have hCont : Continuous W := by
      dsimp only [W]
      rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ Space Space).symm.continuous.comp
        (((Φ t).continuous.comp (Φ s).symm.continuous).sub continuous_id)
    have hPoint (x : Space) : ‖W x‖ = ‖Y s t x-x‖ := norm_iteratedFDeriv_zero
    have hMem := h₀.1.congr_norm hCont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => (hPoint x).symm)
    refine ⟨hMem,?_⟩
    rw [← lpNorm_norm hMem.1,show (fun x => ‖W x‖) = fun x => ‖Y s t x-x‖ from funext hPoint,
      lpNorm_norm h₀.1.1]
    simpa only [Nat.cast_zero,zero_add,one_pow,mul_one] using hBound'.trans hExp
  | succ m =>
    let r := m+2
    let j : Fin r := ⟨m,by dsimp only [r]; omega⟩
    let Cmat := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let Lᵥ := WithLp.sndL 2 ℝ ℝ Space
    have hLv : ‖Lᵥ‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) x
    have hMat : 1 ≤ Cmat := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
    have hWeight : H*weight r A Kder ≤ Real.exp (C*G*((r:ℝ)+1)^16) :=
      (scaledWeight_le_orderEnvelope hH hKder hA r).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hVlog (by positivity)))
    have hBound := completeFlow_weightedDisplacementCost_le_orderEnvelope hC hG (one_le_two.trans hP)
      (by unfold weight; positivity : 0 ≤ H*weight r A Kder) hT.le
      hMat (norm_nonneg Lᵥ) hLv d r hTcap hPlog hMatlog hWeight
    obtain ⟨hMem,hVal⟩ := completeFlow_weighted_displacement_of_soundClass hT Φ v hv Pv hK ha ha' hR
      hL hM hP (zero_le_one.trans hH) hA hKder d r (by dsimp only [r]; omega) hTcap hKcap hLcap hDcap U hU
      hFlow hStart hJac hInv hLow u hu hRep hVel hSize j s t
    have hShift := manuscriptFlow_orderEnvelope_shift_le (C := (9*(d:ℝ)+23)*C) (by positivity) hG
      (m := m+1) (j := r) (s := 1) le_rfl
    have hC' : (2:ℝ)^16*((9*(d:ℝ)+23)*C) ≤ C' := by
      dsimp only [C']
      calc
        _ = ((2:ℝ)^16*(9*(d:ℝ)+23))*C := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (zero_le_one.trans hC)
    have hExp : Real.exp (((2:ℝ)^16*((9*(d:ℝ)+23)*C))*G*(((m+1:ℕ):ℝ)+1)^16) ≤
        Real.exp (C'*G*((m.succ:ℝ)+1)^16) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hG₀) (by positivity))
    have hShift' : Real.exp ((9*(d:ℝ)+23)*C*G*((r:ℝ)+1)^16) ≤
        Real.exp (((2:ℝ)^16*((9*(d:ℝ)+23)*C))*G*(((m+1:ℕ):ℝ)+1)^16) := by
      simpa only [Nat.cast_one,show (1:ℝ)+1=2 by norm_num,mul_assoc] using hShift
    exact ⟨hMem,hVal.trans (hBound.trans (hShift'.trans hExp))⟩

end ChaplyginBlowup.Acoustic
