import ChaplyginBlowup.ManuscriptExactFlowLowBudget
import ChaplyginBlowup.WeightedCompleteFlowDisplacementEnvelope

/-! The complete displacement bound for the actual exact trial state,
with a constant fixed before the frequency and on its own physical weight. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev DerivativeWeight

set_option maxHeartbeats 13000000 in
theorem exists_manuscriptExactFlow_displacementClass
    {dLow Bphys Cvel : ℝ} (hLow : 0 ≤ dLow) (hPhys : 0 ≤ Bphys) (hVel : 1 ≤ Cvel) :
    ∃ Cdisp : ℝ, 1 ≤ Cdisp ∧
    ∀ {T d D ν Cinv κ₀ Qmax ε C G a R : ℝ} {bLin : ℕ}
      {c : SpaceTime → ℝ} {v : SpaceTime → Space} {Bg : List Space → Trace T EnergySpace}
      (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
      (hT : 0 < T),
      0 < d → d ≤ D → 0 ≤ ν → ν < 1 → 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → T ≤ R → 1 ≤ G →
      ContDiff ℝ 2 v → Continuous c → ClosedBackgroundSobolevPath hT v 0 →
      ∀ (Φ : ℝ → Space ≃ₜ Space) (U : List Space → Trace T EnergySpace),
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t)) →
      ∀ {H K A : ℝ}, 1 ≤ H → 1 ≤ K → 0 ≤ A → Real.log H+Real.log K+A ≤ Cvel*G →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := Φ z.1 z.2
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      ClosedSlabFlowRegularity T X v → (∀ x, Φ 0 x = x) →
      (∀ z ∈ S, ‖velocityJacobian X z‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X z‖ ≤ g.flow_bound) →
      (∀ s : I, ContDiff ℝ ∞ ((Φ s).symm : Space → Space)) →
      (∀ (t : I) x, χ x*‖iteratedFDeriv ℝ 1 (fun y => v (t,y)) x‖ ≤ Real.exp (Cvel*G*(2:ℝ)^16)) →
      (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => χ x • soundPerturbation v c (t,x)) →
      (∀ m, angularFourierFactor*‖spatialSobolevTraceSize U m‖ ≤ H*weight m A K) →
      ∀ (m : ℕ) (s t : I), let W := iteratedFDeriv ℝ m (fun x => Φ t ((Φ s).symm x)-x)
        MemLp W 2 μ ∧ lpNorm W 2 μ ≤ Real.exp (Cdisp*G*((m:ℝ)+1)^16) := by
  let B := 1+dLow*Bphys
  let J := Cvel*(2:ℝ)^16
  let M := Real.log (max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖)
  let C₀ := 3+B+J+max 0 M
  have hB : 1 ≤ B := le_add_of_nonneg_right (mul_nonneg hLow hPhys)
  have hTwo : 1 ≤ (2:ℝ)^16 := by norm_num
  have hJ : Cvel ≤ J := le_mul_of_one_le_right (zero_le_one.trans hVel) hTwo
  have hJ₀ : 0 ≤ J := zero_le_one.trans (hVel.trans hJ)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hMC : 0 ≤ max 0 M := le_max_left _ _
  have hC₀ : 3 ≤ C₀ := by dsimp only [C₀]; linarith only [hB₀,hJ₀,hMC]
  have hC₁ : 1 ≤ C₀ := (by norm_num : (1:ℝ) ≤ 3).trans hC₀
  have hBC : B ≤ C₀ := by dsimp only [C₀]; linarith only [hJ₀,hMC]
  have hJC : J+2 ≤ C₀ := by dsimp only [C₀]; linarith only [hB₀,hMC]
  have hCdisp : 1 ≤ (32+(2:ℝ)^16*32)*C₀ :=
    one_le_mul_of_one_le_of_one_le (by norm_num) hC₁
  refine ⟨(32+(2:ℝ)^16*32)*C₀,hCdisp,?_⟩
  intro T d D ν Cinv κ₀ Qmax ε C G a R bLin c v Bg g hT hd hdD hν hν' ha ha' hR hTR hG hvc hc Pv
    Φ U hU H K A hH hK hA hCost I S X χ μ hReg hStart hJac hInv hV hRep hTrace
  obtain ⟨_,hDuration,hF,hDist,hV₀⟩ := g.flow_bounds_le_exp hT hd hdD hν hν' hTR hLow hPhys hG
  let P := Real.exp (C₀*G)
  let L := Real.exp (J*G)
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hP : 2 ≤ P := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans
      ((by norm_num : (2:ℝ)-1 ≤ 1).trans (hC₁.trans (le_mul_of_one_le_right (zero_le_one.trans hC₁) hG)))
  have hPC : Real.exp (B*G) ≤ P := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hBC hG₀)
  have hL : 1 ≤ L := Real.one_le_exp (mul_nonneg hJ₀ hG₀)
  have hLP : L ≤ P := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2)).trans hJC) hG₀)
  have hPlog : Real.log P ≤ C₀*G := (Real.log_exp _).le
  have hVlog : Real.log H+Real.log K+A+2 ≤ C₀*G := by
    calc
      _ ≤ Cvel*G+2 := add_le_add hCost le_rfl
      _ ≤ (J+2)*G := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hJ hG₀)
          (le_mul_of_one_le_right zero_le_two hG)
      _ ≤ _ := mul_le_mul_of_nonneg_right hJC hG₀
  have hMat : M ≤ C₀*G :=
    (le_max_right _ _).trans ((le_mul_of_one_le_right hMC hG).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith only [hB₀,hJ₀]) hG₀))
  have hD : 0 ≤ D := hd.le.trans hdD
  have hVL (t : I) (x : Space) : ‖v (t,x)‖ ≤ D ∧ ‖velocityJacobian v (t,x)‖ ≤ L := by
    have hχ : 1 ≤ χ x := by
      change 1 ≤ (1+‖x‖^2/R^2)^(a/2)
      exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
    have h := (le_mul_of_one_le_left (norm_nonneg _) hχ).trans (hV t x)
    refine ⟨hV₀ t x,?_⟩
    change ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L
    simpa only [norm_iteratedFDeriv_one,L,show Cvel*G*(2:ℝ)^16 = J*G by dsimp only [J]; ring] using h
  have hFourier : 1 ≤ angularFourierFactor := by
    unfold angularFourierFactor
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by linarith only [Real.pi_gt_three]))
  have hSize (m : ℕ) : ‖spatialSobolevTraceSize U m‖ ≤ H*weight m A K :=
    (le_mul_of_one_le_left (norm_nonneg _) hFourier).trans (hTrace m)
  have hd₁ : 1+T ≤ P^1 := by simpa only [pow_one] using hDuration.trans hPC
  have hK₁ : g.flow_bound ≤ P^1 := by simpa only [pow_one] using hF.trans hPC
  have hL₁ : L ≤ P^1 := by simpa only [pow_one] using hLP
  have hD₁ : 1+D*T/R ≤ P^1 := by simpa only [pow_one] using hDist.trans hPC
  intro m s t
  have h := completeFlow_weightedDisplacement_orderEnvelope hT Φ hvc hc Pv
    g.flow_bound_lower ha ha' hR hL hD hP hH hA hK hC₁ hG 1 hd₁ hK₁ hL₁ hD₁
    hPlog hVlog hMat U hU hReg hStart hJac hInv hVL hRep hSize m s t
  have hConst : (16*((1:ℝ)+1)+(2:ℝ)^16*(9*(1:ℝ)+23))*C₀ = (32+(2:ℝ)^16*32)*C₀ := by norm_num
  simpa only [Nat.cast_one,hConst] using h

end ChaplyginBlowup.Acoustic
