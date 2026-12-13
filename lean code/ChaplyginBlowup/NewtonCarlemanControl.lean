import ChaplyginBlowup.NewtonFiniteOrderLoss
import Mathlib.Data.ENNReal.Inv

/-!
The manuscript takes the supremum of the scaled finite-order norms.
Taking this supremum after the derivative-loss estimate keeps one
high-order factor, as in the weighted majorant argument in OpenAI's
Euler/PDEMajorantLimit.lean at f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
-/

noncomputable section

open scoped ENNReal

namespace ChaplyginBlowup.Newton

open DerivativeWeight

def carlemanNorm (A R : ℝ) (S : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ m, S m / ENNReal.ofReal (weight m A R)

private theorem carlemanWeight_pos (m : ℕ) {A R : ℝ} (hR : 0 < R) :
    0 < weight m A R := by
  unfold weight
  exact mul_pos (mul_pos (pow_pos hR _) (pow_pos (by exact_mod_cast Nat.factorial_pos m) _))
    (Real.exp_pos _)

theorem carlemanNorm_le_iff {A R : ℝ} (hR : 0 < R) {S : ℕ → ℝ≥0∞} {B : ℝ≥0∞} :
    carlemanNorm A R S ≤ B ↔ ∀ m, S m ≤ B * ENNReal.ofReal (weight m A R) := by
  rw [carlemanNorm,iSup_le_iff]
  apply forall_congr'
  intro m
  exact ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr (carlemanWeight_pos m hR))
    ENNReal.ofReal_ne_top

theorem le_carlemanNorm_mul_weight {A R : ℝ} (hR : 0 < R) (S : ℕ → ℝ≥0∞) (m : ℕ) :
    S m ≤ carlemanNorm A R S * ENNReal.ofReal (weight m A R) :=
  (carlemanNorm_le_iff hR).mp le_rfl m

theorem le_carlemanNorm_order_zero (A R : ℝ) (S : ℕ → ℝ≥0∞) :
    S 0 ≤ carlemanNorm A R S := by
  have h : S 0 / ENNReal.ofReal (weight 0 A R) ≤ carlemanNorm A R S :=
    le_iSup (fun m => S m / ENNReal.ofReal (weight m A R)) 0
  have he : weight 0 A R = 1 := by norm_num [weight]
  simpa only [he,ENNReal.ofReal_one,div_one] using h

theorem carlemanNorm_antitone_radius {A A' R : ℝ} (hR : 0 ≤ R) (hAA' : A ≤ A')
    (S : ℕ → ℝ≥0∞) : carlemanNorm A' R S ≤ carlemanNorm A R S := by
  apply iSup_le
  intro m
  refine (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal ?_) _).trans
    (le_iSup (fun m => S m / ENNReal.ofReal (weight m A R)) m)
  unfold weight
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAA' (by positivity))) (by positivity)

theorem carlemanNorm_add_le {A R : ℝ} (S F Q : ℕ → ℝ≥0∞)
    (h : ∀ m, Q m ≤ S m+F m) :
    carlemanNorm A R Q ≤ carlemanNorm A R S+carlemanNorm A R F := by
  apply iSup_le
  intro m
  refine (ENNReal.div_le_div_right (h m) _).trans ?_
  rw [ENNReal.add_div]
  exact add_le_add (le_iSup (fun i => S i / ENNReal.ofReal (weight i A R)) m)
    (le_iSup (fun i => F i / ENNReal.ofReal (weight i A R)) m)

private theorem carleman_shifted_factor {A A' R K : ℝ} (hR : 0 < R)
    (F : ℕ → ℝ≥0∞) (m l : ℕ) {C : ℝ} (hK : 0 ≤ K)
    (h : C*weight (m+l) A R ≤ K*weight m A' R) :
    ENNReal.ofReal C * F (m+l) ≤
      (ENNReal.ofReal K * carlemanNorm A R F) * ENNReal.ofReal (weight m A' R) := by
  have hm := le_carlemanNorm_mul_weight (A := A) hR F (m+l)
  calc
    _ ≤ ENNReal.ofReal C * (carlemanNorm A R F * ENNReal.ofReal (weight (m+l) A R)) :=
      mul_le_mul' le_rfl hm
    _ = carlemanNorm A R F * ENNReal.ofReal (C*weight (m+l) A R) := by
      rw [ENNReal.ofReal_mul' (carlemanWeight_pos (m+l) hR).le]
      ac_rfl
    _ ≤ carlemanNorm A R F * ENNReal.ofReal (K*weight m A' R) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h)
    _ = _ := by
      rw [ENNReal.ofReal_mul hK]
      ac_rfl

set_option maxHeartbeats 9500000 in
theorem carlemanNorm_of_tame_inverse {A A' R K : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hK : 0 ≤ K) (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (Z F W : ℕ → ℝ≥0∞)
    (hShift : ∀ m l, l ≤ 2 → C m * weight (m+l) A R ≤ K * weight m A' R)
    (h : ∀ m, W m ≤ ENNReal.ofReal (C m) * (F m+(1+Z (m+2))*F 0)) :
    carlemanNorm A' R W ≤
      ENNReal.ofReal K * (2+carlemanNorm A R Z) * carlemanNorm A R F := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  apply (carlemanNorm_le_iff hRpos).mpr
  intro m
  let L := carlemanNorm A R F
  let M := carlemanNorm A R Z
  let k := ENNReal.ofReal K
  let w := ENNReal.ofReal (weight m A' R)
  let c := ENNReal.ofReal (C m)
  have hF : c*F m ≤ k*L*w := by
    simpa only [Nat.add_zero] using carleman_shifted_factor hRpos F m 0 hK (hShift m 0 (by decide))
  have hZ : c*Z (m+2) ≤ k*M*w :=
    carleman_shifted_factor hRpos Z m 2 hK (hShift m 2 le_rfl)
  have hConst : c ≤ k*w := by
    have hWeight : 1 ≤ weight m A R := by
      unfold weight
      have hFact : 1 ≤ (m.factorial : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos m))
      have hPower : 1 ≤ R^m := one_le_pow₀ hR
      have hSq : 1 ≤ (m.factorial : ℝ)^2 := one_le_pow₀ hFact
      have hExp : 1 ≤ Real.exp (A*(m:ℝ)^16) := Real.one_le_exp (by positivity)
      exact (hPower.trans (le_mul_of_one_le_right (by positivity) hSq)).trans
        (le_mul_of_one_le_right (by positivity) hExp)
    have hW : c * ENNReal.ofReal (weight m A R) ≤ k*w := by
      rw [← ENNReal.ofReal_mul (hC m),← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.add_zero] using hShift m 0 (by decide))
    calc
      c = c*ENNReal.ofReal 1 := by rw [ENNReal.ofReal_one,mul_one]
      _ ≤ _ := (mul_le_mul' (show c ≤ c from le_rfl) (ENNReal.ofReal_le_ofReal hWeight)).trans hW
  have hL := le_carlemanNorm_order_zero A R F
  calc
    _ ≤ c*(F m+(1+Z (m+2))*F 0) := h m
    _ = c*F m+c*F 0+(c*Z (m+2))*F 0 := by
      simp only [add_mul,mul_add,one_mul,mul_assoc,add_assoc]
    _ ≤ k*L*w+(k*w)*L+(k*M*w)*L := by
      exact add_le_add (add_le_add hF (mul_le_mul' hConst hL)) (mul_le_mul' hZ hL)
    _ = _ := by
      change k*L*w+(k*w)*L+(k*M*w)*L = k*(2+M)*L*w
      simp only [show (2:ℝ≥0∞) = 1+1 by norm_num,mul_add,add_mul,mul_one]
      ac_rfl

set_option maxHeartbeats 7800000 in
theorem exists_carlemanNorm_tame_radiusLoss {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ {G freq a δ : ℝ},
      1 ≤ G → 1 ≤ freq → Real.log freq ≤ G → 1 ≤ a → 0 < δ → a+δ ≤ 2 →
      ∀ (Z F W : ℕ → ℝ≥0∞),
        (∀ m, W m ≤ ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)) *
          (F m+(1+Z (m+2))*F 0)) →
        carlemanNorm ((a+δ)*G) freq W ≤ ENNReal.ofReal (Real.exp (L*G*(δ⁻¹)^15)) *
          (2+carlemanNorm (a*G) freq Z) * carlemanNorm (a*G) freq F := by
  obtain ⟨L,hL,hCost⟩ := exists_newton_finiteOrderLoss hC
  refine ⟨L,hL,?_⟩
  intro G freq a δ hG hFreq hLog ha hδ hA Z F W h
  exact carlemanNorm_of_tame_inverse hFreq
    (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hG)) (Real.exp_nonneg _)
    (fun m => Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)) (fun _ => Real.exp_nonneg _)
    Z F W (hCost hG hFreq hLog ha hδ hA) h

set_option maxHeartbeats 6800000 in
theorem carlemanNorm_of_tame_product {A A' R K : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (C : ℕ → ℝ)
    (U V W : ℕ → ℝ≥0∞)
    (hShift : ∀ m, C m * weight (m+1) A R ≤ K * weight m A' R)
    (h : ∀ m, W m ≤ ENNReal.ofReal (C m) * (U (m+1)*V 0+U 0*V (m+1))) :
    carlemanNorm A' R W ≤ 2*ENNReal.ofReal K*carlemanNorm A R U*carlemanNorm A R V := by
  apply (carlemanNorm_le_iff hR).mpr
  intro m
  let k := ENNReal.ofReal K
  let u := carlemanNorm A R U
  let v := carlemanNorm A R V
  let w := ENNReal.ofReal (weight m A' R)
  let c := ENNReal.ofReal (C m)
  have hU : c*U (m+1) ≤ k*u*w :=
    carleman_shifted_factor hR U m 1 hK (hShift m)
  have hV : c*V (m+1) ≤ k*v*w :=
    carleman_shifted_factor hR V m 1 hK (hShift m)
  calc
    _ ≤ c*(U (m+1)*V 0+U 0*V (m+1)) := h m
    _ = (c*U (m+1))*V 0 + U 0*(c*V (m+1)) := by rw [mul_add]; ac_rfl
    _ ≤ (k*u*w)*v + u*(k*v*w) := add_le_add
      (mul_le_mul' hU (le_carlemanNorm_order_zero A R V))
      (mul_le_mul' (le_carlemanNorm_order_zero A R U) hV)
    _ = _ := by
      change (k*u*w)*v+u*(k*v*w) = 2*k*u*v*w
      simp only [show (2:ℝ≥0∞) = 1+1 by norm_num,add_mul,one_mul]
      ac_rfl

end ChaplyginBlowup.Newton
