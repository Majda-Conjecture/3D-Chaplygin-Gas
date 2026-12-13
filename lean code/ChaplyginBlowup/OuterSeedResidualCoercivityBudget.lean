import ChaplyginBlowup.OuterSeedEffectiveJacobiMargin

/-! Pay the Newton coercivity budgets on the same closed seed with the
original Mach relation and the actual finite-sum residual. -/
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem seed_time_ge_six_at_mach {X μ freq L Rm : ℝ}
    (hx : 1 ≤ X) (hm : 0 < μ) (hD : 498 ≤ Rm*L)
    (hfreq : freq = X^L) (hmach : μ = freq^(-Rm)) :
    6 ≤ (6*X^(-(498:ℝ)))/μ := by
  apply (le_div_iff₀ hm).mpr
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [hmach,hfreq,← Real.rpow_mul (zero_le_one.trans hx)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hD])

private theorem mass_integral_le_of_closed_bound {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (bound : ∀ t ∈ Icc (0:ℝ) T, ∀ x, |relativeMassResidual (fun z => (c z)⁻¹) v (t,x)| ≤ M) :
    ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M := by
  let f (t : ℝ) := lpNorm (fun x => relativeMassResidual (fun z => (c z)⁻¹) v (t,x)) ⊤ (volume : Measure Space)
  change (∫ t in (0:ℝ)..T, f t) ≤ _
  by_cases h : IntervalIntegrable f volume 0 T
  · have hLp (t : ℝ) (ht : t ∈ Icc 0 T) : f t ≤ M := by
      let q (x : Space) := relativeMassResidual (fun z => (c z)⁻¹) v (t,x)
      change lpNorm q ⊤ volume ≤ M
      by_cases meas : AEStronglyMeasurable q (volume : Measure Space)
      · have upper : eLpNormEssSup q volume ≤ ENNReal.ofReal M :=
          eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
            simpa only [Real.norm_eq_abs,q] using bound t ht x)
        simpa only [lpNorm,if_pos meas,eLpNorm_exponent_top,ENNReal.toReal_ofReal hM] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
      · rw [lpNorm_of_not_aestronglyMeasurable meas]
        exact hM
    calc
      _ ≤ ∫ _ in (0:ℝ)..T, M := intervalIntegral.integral_mono_on hT h intervalIntegrable_const hLp
      _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  · rw [intervalIntegral.integral_undef h]
    exact mul_nonneg hT hM

set_option maxHeartbeats 15000000 in
theorem PreparedFiniteSeedHistory.newton_coercivity_budget
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 < C ∧ ∀ N q : ℕ, 2 ≤ N →
    ∃ k j : ℕ, ∀ {X τ μ freq : ℝ},
    2 ≤ X → 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 → 48 ≤ freq →
    X^k ≤ freq → X^j*((freq⁻¹)^N*freq) ≤ μ →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, 1 ≤ b →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    ∀ G : SpaceTime → SoundState, ContDiff ℝ 2 G → EqOn G U S →
    let v (z : SpaceTime) := (G z).fst
    let c (z : SpaceTime) := (G z).snd
    let ρ (z : SpaceTime) := (c z)⁻¹
    let M₀ := μ^2/freq
    let Q₀ := C*μ^2
    (∀ (t : I) x, 1/2 ≤ c (t,x) ∧
      |relativeMassResidual ρ v (t,x)| ≤ M₀ ∧
      ‖velocityJacobian (momentumResidual ρ v) (t,x)‖ ≤ μ^2 ∧
      ∀ e : Space, ⟪effectiveJacobiCurvature ρ v (t,x) e,e⟫_ℝ ≤ Q₀*‖e‖^2) ∧
    ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M₀ ∧
    T*M₀ ≤ 1/8 ∧ 0 ≤ M₀ ∧ M₀ ≤ 1 ∧ Q₀*T^2/Real.pi^2 ≤ 1/8 := by
  obtain ⟨τ₁,C,hτ₁,hC,curvature⟩ := PreparedFiniteSeedHistory.effective_jacobi_margin
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  refine ⟨min τ₁ 6,C,lt_min hτ₁ (by norm_num),hC,?_⟩
  intro N q hN
  obtain ⟨k,j,curve⟩ := curvature N q hN
  obtain ⟨kE,residual⟩ := PreparedFiniteSeedHistory.physical_residual_jacobian_at_frequency
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt N q
  refine ⟨k,max j kE,?_⟩
  intro X τ μ freq hX ht short hμ hu hf hfreq pay w φ m a P₂ V K data b hb grades
    T I S W U G sG agree v c ρ M₀ Q₀
  have hf1 : 1 ≤ freq := (by norm_num : (1:ℝ) ≤ 48).trans hf
  have fp := zero_lt_one.trans_le hf1
  have μ0 := hμ.le
  have hn : 0 ≤ (freq⁻¹)^N*freq := by positivity
  have paid (n : ℕ) (hle : n ≤ max j kE) : X^n*((freq⁻¹)^N*freq) ≤ μ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans hX) hle) hn).trans pay
  have ⟨state,hQ⟩ := curve hX ht (short.trans (min_le_left _ _)) hμ hu hfreq
    (paid j (le_max_left _ _)) data hb grades G sG agree
  have coeff := residual hX ht hμ hu hf1 data hb grades G sG agree
  have hj : (μ*X^kE)*((freq⁻¹)^N*freq) ≤ μ^2 := calc
    _ = μ*(X^kE*((freq⁻¹)^N*freq)) := by ring
    _ ≤ μ*μ := mul_le_mul_of_nonneg_left (paid kE (le_max_right _ _)) μ0
    _ = _ := by ring
  have hm : (μ*X^kE)*(freq⁻¹)^N ≤ M₀ :=
    (le_div_iff₀ fp).mpr (by simpa only [mul_assoc] using hj)
  have hClosed (t : I) (x : Space) := (coeff t x).2 (state t x).1 |>.trans hm
  have hT := (div_pos ht hμ).le
  have M0 : 0 ≤ M₀ := div_nonneg (sq_nonneg _) fp.le
  refine ⟨fun t x => ⟨(state t x).1,hClosed t x,(coeff t x).1.trans hj,(state t x).2.2⟩,
    mass_integral_le_of_closed_bound hT M0 c v (fun t ht x => hClosed ⟨t,ht⟩ x),?_,M0,?_,hQ⟩
  · calc
      _ ≤ (6/μ)*(μ^2/freq) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (short.trans (min_le_right _ _)) μ0) M0
      _ = 6*μ/freq := by field_simp [hμ.ne']
      _ ≤ 6/freq := div_le_div_of_nonneg_right (by linarith only [hu]) fp.le
      _ ≤ _ := (div_le_iff₀ fp).mpr (by linarith only [hf])
  · exact (div_le_one fp).mpr ((pow_le_one₀ μ0 hu).trans hf1)

end ChaplyginBlowup.Seed
