import ChaplyginBlowup.AcousticFiniteFeedbackTimeL2Budget

/-! Use one bound for all derivative words of a pressure source. The
fixed-order bound uses bounded coefficients, and the high-order
bound charges the high coefficient norm only to the fixed field norm. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 16000000 in
theorem exists_finiteAcousticFeedback_timeL2Comm_through_order
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T a R : ℝ} (_hR : 0 < R) {b m : ℕ}, (b < m → 4 ≤ b) → b ≤ m →
    ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (Q : ℝ → Space → AcousticFibre →L[ℝ] AcousticFibre)
      (_hQ : ∀ t, ContDiff ℝ ∞ (Q t))
      (A : ℝ → List Space → EnergySpace →L[ℝ] EnergySpace),
    (∀ t (l : List Space), l.length ≤ m → ∀ u : EnergySpace,
      (A t l u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (Q t) x (u x)) →
    ∀ (U : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo m U →
    ∀ {D B₀ B₁ S₀ S₁ : ℝ}, 0 ≤ D → 0 < B₀ → 0 ≤ B₁ → 0 ≤ S₀ → 0 ≤ S₁ →
    (∀ᵐ t ∂timeMeasure T, ∀ J : List (Fin 3), J ≠ [] → J.length ≤ b → ‖A t (J.map axis)‖ ≤ D) →
    (b < m → ∀ᵐ t ∂timeMeasure T,
      let d (l : List Space) := orderedDerivative l
        (fun x => hilbertOperatorEntries B (Q t x-M (conjugatingLogGradient a R x)))
      (∀ l : List Space, l.length ≤ m → MemLp (d l) 2 (volume : Measure Space)) ∧
      (∀ J : List (Fin 3), J.length ≤ b → lpNorm (d (J.map axis)) 2 volume ≤ B₀) ∧
      ∀ J : List (Fin 3), J.length ≤ m → lpNorm (d (J.map axis)) 2 volume ≤ B₁) →
    ‖timeSpatialWordControl U b‖ ≤ S₀ →
    (∀ j ≤ m, ‖timeSpatialWordControl U j‖ ≤ S₁) →
    let E := ‖M‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))
    let dom (I : List (Fin 3)) (g : TimeL2 T ℝ) := ∀ᵐ t ∂timeMeasure T,
      ‖spatialWeakCommutator (A t) (fun j => U j t) (I.map axis)‖ ≤ ‖g t‖
    (∀ I : List (Fin 3), I.length ≤ b →
      ∃ g : TimeL2 T ℝ, dom I g ∧ ‖g‖ ≤ (2:ℝ)^b*D*S₀) ∧
    ∀ I : List (Fin 3), I.length ≤ m → ∃ g : TimeL2 T ℝ, dom I g ∧
      ‖g‖ ≤ (2:ℝ)^m*((D+C*‖hilbertMatrixAction B‖*B₀+E)*S₁+C*‖hilbertMatrixAction B‖*B₁*S₀) := by
  obtain ⟨C,hC,hTame⟩ := exists_tame_finiteAcousticFeedback_timeL2Comm_budget B
  refine ⟨C,hC,?_⟩
  intro T a R hR b m hb hbm M Q hQ A hRep U hU D B₀ B₁ S₀ S₁ hD hB₀ hB₁ hS₀ hS₁
    hLow hCoeff hControl₀ hControl E dom
  let K := C*‖hilbertMatrixAction B‖
  have hK : 0 ≤ K := mul_nonneg hC.le (norm_nonneg (hilbertMatrixAction B))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  constructor
  · intro I hI
    obtain ⟨g,hg,he⟩ := acousticFeedback_timeL2Comm_domination_fixedOrder hD b I hI A U hLow
    refine ⟨g,hg,he.le.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hI) hD)
      hControl₀ (norm_nonneg (timeSpatialWordControl U b)) (by positivity)
  · intro I hI
    by_cases hSmall : I.length ≤ b
    · obtain ⟨g,hg,he⟩ := acousticFeedback_timeL2Comm_domination_fixedOrder hD b I hSmall A U hLow
      refine ⟨g,hg,he.le.trans ?_⟩
      calc
        _ ≤ (2:ℝ)^m*D*S₁ := mul_le_mul
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hI) hD)
          (hControl b hbm) (norm_nonneg (timeSpatialWordControl U b)) (by positivity)
        _ = (2:ℝ)^m*(D*S₁) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_right (show D ≤ D+K*B₀+E from
            (le_add_of_nonneg_right (mul_nonneg hK hB₀.le)).trans (le_add_of_nonneg_right hE)) hS₁)
            (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hK hB₁) hS₀))) (by positivity)
    · let k := I.length
      let e := ‖M‖*(|a| * (max 1 (R⁻¹))^(k+1)*(2:ℝ)^((k+1)^2))
      have hk : b < k := Nat.lt_of_not_ge hSmall
      have hbₘ : b < m := hk.trans_le hI
      have he : 0 ≤ e := by dsimp only [e]; positivity
      have hStatic : e ≤ E := by
        dsimp only [e,E]
        have hr : (max 1 (R⁻¹))^(k+1) ≤ (max 1 (R⁻¹))^(m+1) :=
          pow_le_pow_right₀ (le_max_left _ _) (Nat.succ_le_succ hI)
        have hExp : (k+1)^2 ≤ (m+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ hI) _
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
          (pow_le_pow_right₀ (by norm_num) hExp) (by positivity) (by positivity)) (norm_nonneg M)
      obtain ⟨g,hg,hBound⟩ := hTame (a := a) hR (hb hbₘ) I hk hI M Q hQ A hRep U hU hB₀ hB₁ (by
        filter_upwards [hCoeff hbₘ] with t ht
        exact ⟨fun l hl => ht.1 l (hl.trans hI),ht.2.1,fun J hJ => ht.2.2 J (hJ.trans hI)⟩)
      have hBound' : ‖g‖ ≤ (2:ℝ)^k*((K*B₀+e)*‖timeSpatialWordControl U (k-1)‖+
          K*B₁*‖timeSpatialWordControl U b‖) := by
        refine hBound.trans_eq ?_
        dsimp only [K,e,k]
        ring
      have hLower := hControl (k-1) ((Nat.sub_le _ _).trans hI)
      have hCoef : K*B₀+e ≤ D+K*B₀+E :=
        add_le_add (le_add_of_nonneg_left hD) hStatic
      refine ⟨g,hg,hBound'.trans ?_⟩
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hI) _
        (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hK hB₀.le) he)
            (norm_nonneg (timeSpatialWordControl U (k-1))))
          (mul_nonneg (mul_nonneg hK hB₁) (norm_nonneg (timeSpatialWordControl U b)))) (by positivity)
      exact add_le_add
        (mul_le_mul hCoef hLower (norm_nonneg (timeSpatialWordControl U (k-1)))
          (add_nonneg (add_nonneg hD (mul_nonneg hK hB₀.le)) hE))
        (mul_le_mul_of_nonneg_left hControl₀ (mul_nonneg hK hB₁))

end ChaplyginBlowup.Acoustic
