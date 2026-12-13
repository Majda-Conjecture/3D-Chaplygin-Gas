import Mathlib.Analysis.Real.Pi.Bounds

/-! The logarithmic physical budgets determine a Newton ball exponent
before the finite truncation or physical parameters are chosen. -/
noncomputable section
namespace ChaplyginBlowup.Seed

theorem exists_trial_ball_exponent_for_physical_cost {C B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {freq G γ cost : ℝ}, 1 ≤ freq → 1 ≤ G →
      Real.log freq ≤ G → γ₀ ≤ γ → 0 ≤ cost → cost ≤ Real.exp (B*G) →
      C*(freq^6*Real.exp (-γ*G))*cost ≤ ε := by
  let A := Real.log (max 1 (C/ε))
  have a0 : 0 ≤ A := Real.log_nonneg (le_max_left _ _)
  have a : C ≤ ε*Real.exp A := by
    rw [show Real.exp A = max 1 (C/ε) from Real.exp_log (zero_lt_one.trans_le (le_max_left _ _)),mul_comm ε]
    exact (div_le_iff₀ hε).mp (le_max_right _ _)
  refine ⟨A+6+B,by linarith only [a0,hB],?_⟩
  intro freq G γ cost freq1 g1 logFreq gate c0 paid
  have F : freq^6 ≤ Real.exp (6*G) := by
    rw [← Real.exp_log (zero_lt_one.trans_le freq1),← Real.exp_nat_mul]
    norm_cast
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left logFreq (by norm_num))
  have expBound : A+6*G+(-γ*G)+B*G ≤ 0 := by
    have one := le_mul_of_one_le_right a0 g1
    have total := mul_le_mul_of_nonneg_right gate (zero_le_one.trans g1)
    linarith only [one,total]
  calc
    _ ≤ (ε*Real.exp A)*(Real.exp (6*G)*Real.exp (-γ*G))*Real.exp (B*G) :=
      mul_le_mul (mul_le_mul a (mul_le_mul_of_nonneg_right F (Real.exp_nonneg _))
        (by positivity) (by positivity)) paid c0 (by positivity)
    _ = ε*Real.exp (A+6*G+(-γ*G)+B*G) := by rw [Real.exp_add,Real.exp_add,Real.exp_add]; ring
    _ ≤ ε*1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr expBound) hε.le
    _ = ε := mul_one _

theorem seed_base_norm_add_trial_radius_le {G γ size : ℝ}
    (hG : 1 ≤ G) (hγ : 0 ≤ γ) (hSize : size ≤ Real.exp (2*G)) :
    size+Real.exp (-γ*G) ≤ Real.exp (3*G) := by
  have small : Real.exp (-γ*G) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (zero_le_one.trans hG))
  have hOne : 1 ≤ Real.exp (2*G) := Real.one_le_exp (by positivity)
  have two : (2:ℝ) ≤ Real.exp G :=
    (by linarith only [hG] : (2:ℝ) ≤ G+1).trans (Real.add_one_le_exp G)
  calc
    _ ≤ Real.exp (2*G)+1 := add_le_add hSize small
    _ ≤ Real.exp (2*G)+Real.exp (2*G) := add_le_add le_rfl hOne
    _ = 2*Real.exp (2*G) := (two_mul _).symm
    _ ≤ Real.exp G*Real.exp (2*G) := mul_le_mul_of_nonneg_right two (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- With `d = 1/2`, `D = 2`, `κ = 1/2` and `m = 1/4`, one
exponent pays the losses from the enclosed mass, effective curvature,
radial reserve and actual flow. The exponent depends only on the common
logarithmic bound and the fixed margins. -/
theorem exists_seed_trial_exponent_retaining_margins {C B η : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ {freq G γ μ T K F Bflow R W M Q₀ : ℝ},
      1 ≤ freq → 1 ≤ G → Real.log freq ≤ G → γ₀ ≤ γ → 0 < μ →
      0 ≤ T → 0 ≤ K → 0 ≤ F → 0 ≤ Bflow → 0 ≤ R → 0 ≤ W →
      max μ⁻¹ (max T (max K (max F (max Bflow (max R W))))) ≤ Real.exp (B*G) →
      T*M ≤ 1/8 → Q₀*T^2/Real.pi^2 ≤ 1/8 →
      let δ := C*(freq^6*Real.exp (-γ*G))
      let H := 3+(1+2+K)/(1/2:ℝ)+K*(1+2)/(1/2:ℝ)^2
      let Δ := (H*(K+1)+4*K+2+2)*δ
      0 ≤ δ ∧ δ ≤ 1/16 ∧ δ ≤ μ ∧
      T*(M+H*δ) ≤ 1/4 ∧
      (Q₀+Δ)*T^2/Real.pi^2 ≤ (1-1/2)*(1-1/4) ∧
      ((2+H)*δ)*(R*W) ≤ η/2 ∧
      T*(F^2*(Bflow+1)*δ) ≤ 1 := by
  let ε := min (1/16:ℝ) (η/2)
  have hε : 0 < ε := lt_min (by norm_num) (half_pos hη)
  obtain ⟨γ₀,g0,pay⟩ :=
    exists_trial_ball_exponent_for_physical_cost (C := 100*C) (B := 4*B) (ε := ε)
      (by positivity) hε
  refine ⟨γ₀,g0,?_⟩
  intro freq G γ μ T K F Bflow R W M Q₀ f1 g1 lf gate μpos T0 K0 F0 BF0 R0 W0 bounds mass curvature δ H Δ
  let Y := Real.exp (B*G)
  have y1 : 1 ≤ Y := Real.one_le_exp (by positivity)
  have y0 : 0 ≤ Y := zero_le_one.trans y1
  rcases max_le_iff.mp bounds with ⟨hμ,bounds⟩
  rcases max_le_iff.mp bounds with ⟨hT,bounds⟩
  rcases max_le_iff.mp bounds with ⟨hK,bounds⟩
  rcases max_le_iff.mp bounds with ⟨hF,bounds⟩
  rcases max_le_iff.mp bounds with ⟨hBF,bounds⟩
  rcases max_le_iff.mp bounds with ⟨hR,hW⟩
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have y4 : Y^4 = Real.exp ((4*B)*G) := by
    dsimp only [Y]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have paid : δ*(100*Y^4) ≤ ε := by
    have step := pay f1 g1 lf gate (show 0 ≤ Y^4 from pow_nonneg y0 _) y4.le
    exact le_trans (le_of_eq (by dsimp only [δ]; ring)) step
  have cost1 : Y ≤ 100*Y^4 := calc
    _ ≤ Y*Y^3 := by
      exact le_mul_of_one_le_right y0 (one_le_pow₀ y1)
    _ = Y^4 := by ring
    _ ≤ _ := by nlinarith only [pow_nonneg y0 4]
  have deduce {cost : ℝ} (hc : cost ≤ 100*Y^4) : δ*cost ≤ ε :=
    (mul_le_mul_of_nonneg_left hc hδ).trans paid
  have δsmall : δ ≤ 1/16 := by simpa only [mul_one] using (deduce (y1.trans cost1)).trans (min_le_left _ _)
  have δμ : δ ≤ μ := by
    have small := (deduce (hμ.trans cost1)).trans
      ((min_le_left _ _).trans (by norm_num : (1:ℝ)/16 ≤ 1))
    rwa [← div_eq_mul_inv,div_le_iff₀ μpos,one_mul] at small
  have formH : H = 9+14*K := by dsimp only [H]; ring
  have hH₀ : 0 ≤ H := by rw [formH]; positivity
  have hH : H ≤ 23*Y := by rw [formH]; linarith only [y1,hK]
  have hT2 : T^2 ≤ Y^2 := pow_le_pow_left₀ T0 hT 2
  have y2 : Y^2 ≤ Y^4 := pow_le_pow_right₀ y1 (by norm_num)
  have y3 : Y^3 ≤ Y^4 := pow_le_pow_right₀ y1 (by norm_num)
  have massCost : T*H ≤ 100*Y^4 := calc
    _ ≤ Y*(23*Y) := mul_le_mul hT hH hH₀ y0
    _ = 23*Y^2 := by ring
    _ ≤ 23*Y^4 := mul_le_mul_of_nonneg_left y2 (by norm_num)
    _ ≤ _ := by nlinarith only [pow_nonneg y0 4]
  have hmass : T*(M+H*δ) ≤ 1/4 := calc
    _ = T*M+δ*(T*H) := by ring
    _ ≤ 1/8+ε := add_le_add mass (deduce massCost)
    _ ≤ _ := by linarith only [min_le_left (1/16:ℝ) (η/2)]
  have curvCoef : H*(K+1)+4*K+2+2 ≤ 54*Y^2 := calc
    _ ≤ (23*Y)*(2*Y)+4*Y+2+2 :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul hH (by linarith only [hK,y1]) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hK (by norm_num))) le_rfl) le_rfl
    _ ≤ _ := by nlinarith only [y1,sq_nonneg (Y-1),mul_nonneg y0 (sub_nonneg.mpr y1)]
  have pi2 : 1 ≤ Real.pi^2 := one_le_pow₀ (by linarith only [Real.pi_gt_three])
  have curvCost : (H*(K+1)+4*K+2+2)*T^2/Real.pi^2 ≤ 100*Y^4 := calc
    _ ≤ (H*(K+1)+4*K+2+2)*T^2 := div_le_self (by positivity) pi2
    _ ≤ (54*Y^2)*Y^2 := mul_le_mul curvCoef hT2 (sq_nonneg T) (by positivity)
    _ = 54*Y^4 := by ring
    _ ≤ _ := by nlinarith only [pow_nonneg y0 4]
  have hcurv : (Q₀+Δ)*T^2/Real.pi^2 ≤ (1-1/2)*(1-1/4) := calc
    _ = Q₀*T^2/Real.pi^2+δ*((H*(K+1)+4*K+2+2)*T^2/Real.pi^2) := by
      dsimp only [Δ]
      ring
    _ ≤ 1/8+ε := add_le_add curvature (deduce curvCost)
    _ ≤ _ := by linarith only [min_le_left (1/16:ℝ) (η/2)]
  have radCost : (2+H)*(R*W) ≤ 100*Y^4 := calc
    _ ≤ (25*Y)*(Y*Y) :=
      mul_le_mul (by linarith only [hH,y1]) (mul_le_mul hR hW W0 y0) (by positivity) (by positivity)
    _ = 25*Y^3 := by ring
    _ ≤ 25*Y^4 := mul_le_mul_of_nonneg_left y3 (by norm_num)
    _ ≤ _ := by nlinarith only [pow_nonneg y0 4]
  have flowCost : T*(F^2*(Bflow+1)) ≤ 100*Y^4 := calc
    _ ≤ Y*(Y^2*(2*Y)) := mul_le_mul hT
      (mul_le_mul (pow_le_pow_left₀ F0 hF 2) (by linarith only [hBF,y1])
        (by positivity) (sq_nonneg Y)) (by positivity) y0
    _ = 2*Y^4 := by ring
    _ ≤ _ := by nlinarith only [pow_nonneg y0 4]
  refine ⟨hδ,δsmall,δμ,hmass,hcurv,?_,?_⟩
  · calc
      _ = δ*((2+H)*(R*W)) := by ring
      _ ≤ ε := deduce radCost
      _ ≤ _ := min_le_right _ _
  · calc
      _ = δ*(T*(F^2*(Bflow+1))) := by ring
      _ ≤ ε := deduce flowCost
      _ ≤ _ := (min_le_left _ _).trans (by norm_num)

end ChaplyginBlowup.Seed
