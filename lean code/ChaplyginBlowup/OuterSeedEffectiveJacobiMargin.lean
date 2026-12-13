import ChaplyginBlowup.OuterSeedEffectiveResidualAtFrequency
import ChaplyginBlowup.OuterSeedAbsoluteEnthalpyHessian
import ChaplyginBlowup.OuterSeedClosedApproximateRepresentatives

/-! The actual closed seed uses one velocity and sound speed in the
enthalpy, mass residual and differentiated momentum residual. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.effective_jacobi_margin
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 < C ∧ ∀ N q : ℕ, 2 ≤ N →
    ∃ k j : ℕ, ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
    X^k ≤ freq → X^j*((freq⁻¹)^N*freq) ≤ μ →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ {b : ℕ}, 1 ≤ b →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    ∀ G : SpaceTime → SoundState, ContDiff ℝ 2 G → EqOn G U S →
    let v (z : SpaceTime) := (G z).fst
    let c (z : SpaceTime) := (G z).snd
    let ρ (z : SpaceTime) := (c z)⁻¹
    (∀ (t : Icc (0:ℝ) T) x, 1/2 ≤ c (t,x) ∧
      ‖relativeMassResidual ρ v (t,x) • velocityJacobian v (t,x) -
        velocityJacobian (momentumResidual ρ v) (t,x)‖ ≤ 2*μ^2 ∧
      ∀ e : Space, ⟪effectiveJacobiCurvature ρ v (t,x) e,e⟫_ℝ ≤ (C*μ^2)*‖e‖^2) ∧
    (C*μ^2)*T^2/Real.pi^2 ≤ 1/8 := by
  obtain ⟨τ₁,C₀,t₁,c₀,hessian⟩ := PreparedFiniteSeedHistory.finite_enthalpy_hessian_seed_margin
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  let C := C₀+2
  have cpos : 0 < C := by dsimp only [C]; positivity
  let time := Real.sqrt (Real.pi^2/(8*C))
  have htpos : 0 < time := Real.sqrt_pos.2 (div_pos (sq_pos_of_pos Real.pi_pos) (by positivity))
  refine ⟨min τ₁ (min 1 time),C,lt_min t₁ (lt_min zero_lt_one htpos),cpos,?_⟩
  intro N q hN
  obtain ⟨kH,signal⟩ := hessian N q hN
  obtain ⟨kE,residual⟩ := PreparedFiniteSeedHistory.physical_residual_jacobian_at_frequency
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt N q
  obtain ⟨kV,velocity⟩ := PreparedFiniteSeedHistory.closed_velocity_jacobian_polynomial
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt N q
  obtain ⟨kM,mass⟩ := PreparedFiniteSeedHistory.mass_reserve_from_mixed_profiles
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (Rn := R) (P := P)
    hr hM hMt N 1 q hN le_rfl
  refine ⟨max kH kM,kE+kV,?_⟩
  intro X τ μ freq hx ht short hm hu hfreq pay w φ m a P₂ V K data b hb grades T S W U G sG agree v c ρ
  have x1 := one_le_two.trans hx
  have hf : 1 ≤ freq := (one_le_pow₀ x1).trans hfreq
  have hp := zero_lt_one.trans_le hf
  have μ₀ := hm.le
  have win₁ := short.trans (min_le_left _ _)
  have win₂ := short.trans (min_le_right _ _)
  have cover (u : ℕ) (h : u ≤ max kH kM) : X^u ≤ freq := (pow_le_pow_right₀ x1 h).trans hfreq
  have supported : ∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades T X μ 1 q (V j) := by
    intro j lo hi t i hiTime θ h
    exact grades j lo hi t i (hiTime.trans hb) θ h
  obtain ⟨_,state,_,_⟩ := mass hx ht ((win₂.trans (min_le_left _ _)).trans (by norm_num)) hm hu
    (cover kM (le_max_right _ _)) data supported
  have mom := residual hx ht hm hu hf data hb grades G sG agree
  have hv := velocity hx ht hm hu hf data hb grades G agree
  have hess := signal hx ht win₁ hm hu (cover kH (le_max_left _ _)) data grades
  have pow₀ : 0 ≤ (freq⁻¹)^N := pow_nonneg (inv_nonneg.mpr hp.le) _
  have paid : (μ*X^(kE+kV))*((freq⁻¹)^N*freq) ≤ μ^2 := by
    calc
      _ = μ*(X^(kE+kV)*((freq⁻¹)^N*freq)) := by ring
      _ ≤ μ*μ := mul_le_mul_of_nonneg_left pay μ₀
      _ = _ := by ring
  refine ⟨?_,?_⟩
  · intro t x
    have here : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have bot : (1:ℝ)/2 ≤ c (t,x) := by
      change (1:ℝ)/2 ≤ (G (t,x)).snd
      rw [agree here]
      exact (state _ here).2.1
    let E := relativeMassResidual ρ v (t,x) • velocityJacobian v (t,x) -
      velocityJacobian (momentumResidual ρ v) (t,x)
    have size : ‖E‖ ≤ 2*μ^2 := by
      have v0 := hv t x
      have dx := (mom t x).1
      have mg := (mom t x).2 bot
      have mDv : ‖relativeMassResidual ρ v (t,x) • velocityJacobian v (t,x)‖ ≤ μ^2 := by
        rw [norm_smul,Real.norm_eq_abs]
        calc
          _ ≤ ((μ*X^kE)*(freq⁻¹)^N)*X^kV :=
            mul_le_mul mg v0 (norm_nonneg _) (by positivity)
          _ = (μ*X^(kE+kV))*(freq⁻¹)^N := by rw [pow_add]; ring
          _ ≤ (μ*X^(kE+kV))*((freq⁻¹)^N*freq) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right pow₀ hf) (by positivity)
          _ ≤ _ := paid
      have deScale : μ*X^kE ≤ μ*X^(kE+kV) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (Nat.le_add_right _ _)) μ₀
      exact (norm_sub_le _ _).trans ((add_le_add mDv (dx.trans
        ((mul_le_mul_of_nonneg_right deScale (by positivity)).trans paid))).trans_eq (two_mul (μ^2)).symm)
    refine ⟨bot,size,?_⟩
    intro e
    have s : ContDiff ℝ 2 (chaplyginEnthalpy ρ) := by
      unfold chaplyginEnthalpy ρ
      simp only [inv_inv]
      exact (contDiff_const.sub (sG.snd.pow 2)).div_const _
    have hfun : (fun y => spatialGradient (chaplyginEnthalpy ρ) (t,y)) =
        gradient (fun y => (1-((U (t,y)).snd)^2)/2) := by
      have enthalpy : (fun u => chaplyginEnthalpy ρ (t,u)) =
          fun u => (1-((U (t,u)).snd)^2)/2 := by
        funext u
        simp only [chaplyginEnthalpy,ρ,c,inv_inv,agree (show ((t:ℝ),u) ∈ S from ⟨t.property,mem_univ _⟩)]
      funext y
      rw [spatialGradient_slice (s.differentiable (by norm_num) (t,y)),enthalpy]
    have hPart := (hess t x e).1
    have hH : ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (t,x) e,e⟫_ℝ ≤
        (C₀*μ^2)*‖e‖^2 := by
      unfold velocityJacobian
      rw [hfun]
      exact hPart
    have ePart : ⟪E e,e⟫_ℝ ≤ (2*μ^2)*‖e‖^2 := calc
      _ ≤ |⟪E e,e⟫_ℝ| := le_abs_self _
      _ ≤ ‖E e‖*‖e‖ := abs_real_inner_le_norm _ _
      _ ≤ (2*μ^2*‖e‖)*‖e‖ := mul_le_mul_of_nonneg_right (E.le_of_opNorm_le size _) (norm_nonneg _)
      _ = _ := by ring
    have hJ : jacobiCurvature ρ v (t,x) =
        velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (t,x)+E := by
      unfold jacobiCurvature E
      abel
    rw [← jacobiCurvature_quadratic_eq,hJ]
    rw [add_apply,inner_add_left]
    exact (add_le_add hH ePart).trans_eq (by dsimp only [C]; ring)
  · have hTime : τ^2 ≤ Real.pi^2/(8*C) := by
      calc
        _ ≤ time^2 := pow_le_pow_left₀ ht.le (win₂.trans (min_le_right _ _)) _
        _ = _ := Real.sq_sqrt (by positivity)
    rw [show (C*μ^2)*T^2 = C*τ^2 by dsimp only [T]; field_simp [hm.ne']]
    calc
      _ ≤ (C*(Real.pi^2/(8*C)))/Real.pi^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTime cpos.le) (sq_nonneg _)
      _ = _ := by field_simp [cpos.ne',Real.pi_ne_zero]

/-- The selected Mach relation pays the one frequency lost by the
spatial momentum-residual derivative. -/
theorem seed_residual_frequency_payment_at_mach {X freq μ L Rm : ℝ} {N k : ℕ}
    (hx : 1 ≤ X) (hf : 1 ≤ freq) (hfreq : freq = X^L) (hMach : μ = freq^(-Rm))
    (cost : (k:ℝ) ≤ ((N:ℝ)-1-Rm)*L) :
    X^k*((freq⁻¹)^N*freq) ≤ μ := by
  have hp := zero_lt_one.trans_le hf
  have same : X^(((N:ℝ)-1-Rm)*L) = freq^((N:ℝ)-1-Rm) := by
    rw [hfreq,← Real.rpow_mul (zero_le_one.trans hx),mul_comm L]
  have reciprocal : (freq⁻¹)^N = freq^(-(N:ℝ)) := by
    rw [Real.rpow_neg hp.le,Real.rpow_natCast,inv_pow]
  calc
    _ ≤ X^(((N:ℝ)-1-Rm)*L)*((freq⁻¹)^N*freq) := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx cost) (by positivity)
    _ = freq^((N:ℝ)-1-Rm)*(freq^(-(N:ℝ))*freq^(1:ℝ)) := by
      rw [same,reciprocal,Real.rpow_one]
    _ = μ := by
      rw [← Real.rpow_add hp,← Real.rpow_add hp,hMach]
      congr 1
      ring

end ChaplyginBlowup.Seed
