import ChaplyginBlowup.SecondPacketLabelCapGrowth
import ChaplyginBlowup.SecondPacketGeometryClock

/-! Pay the three errors in Lemma 6.1 at the actual second-layer
scales: the old center gradient rate, the first correction error
and the label variation on the manuscript cutoff ball. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem eventually_second_packet_label_exponent (D : ℝ) :
    ∀ᶠ z : ℝ in atTop, 36*D*z^(7/4:ℝ)+z/2 ≤ 4*z^2 := by
  have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul (36*D)
  have h₂ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1)).const_mul (1/2:ℝ)
  have h := h₁.add h₂
  rw [mul_zero,mul_zero,add_zero] at h
  filter_upwards [eventually_ge_atTop (1:ℝ),h.eventually_lt_const (by norm_num : (0:ℝ) < 4)]
    with z hz small
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have scaled := mul_le_mul_of_nonneg_right small.le (sq_nonneg z)
  change (36*D*z^(-(1/4):ℝ)+(1/2:ℝ)*z^(-(1:ℝ)))*z^2 ≤ 4*z^2 at scaled
  rw [add_mul,mul_assoc (36*D),mul_assoc (1/2:ℝ)] at scaled
  have first : z^(-(1/4):ℝ)*z^2 = z^(7/4:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hz₀]
    norm_num
  have second : z^(-(1:ℝ))*z^2 = z := by
    rw [← Real.rpow_natCast,← Real.rpow_add hz₀]
    norm_num
  rw [first,second] at scaled
  linarith only [scaled]

private theorem eventually_decay_budget (A : ℝ) (n : ℕ) {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ z : ℝ in atTop, A*(z^n*Real.exp (-c*z^r)) ≤ 1/3 := by
  have h := (stretched_exponential_dominates_power hr hc (n:ℝ)).const_mul A
  rw [mul_zero] at h
  exact (h.eventually_lt_const (by norm_num : (0:ℝ) < 1/3)).mono fun z hz => by
    simpa only [Real.rpow_natCast] using hz.le

set_option maxHeartbeats 16500000 in
theorem eventually_second_packet_geometry_error_smallness
    (A D Cgrad Cgeom : ℝ) (hg : 0 ≤ Cgeom) :
    ∀ᶠ z : ℝ in atTop, ∀ {ε E P : ℝ},
      Real.exp (-z/2)/2 ≤ ε → ε ≤ 2*Real.exp (-z/2) →
      E ≤ Real.exp (-(1/4:ℝ)*z^(3/2:ℝ)) →
      0 ≤ P → P ≤ A*Real.exp (D*z^(7/4:ℝ)) →
      let Θ := 4*z^12
      let G := Cgrad*z^4000
      let d := E+Real.exp (-8*z^2)*P^36/ε
      Cgeom*(ε*Θ*G^2+d)*Θ^60 ≤ (z^40)⁻¹ := by
  let K₁ := Cgeom*(2*4^61*Cgrad^2)
  let K₂ := Cgeom*4^60
  let K₃ := Cgeom*(2*4^60*A^36)
  have h₁ := eventually_decay_budget K₁ 8772 (r := 1) (c := 1/2) (by norm_num) (by norm_num)
  have h₂ := eventually_decay_budget K₂ 760 (r := 3/2) (c := 1/4) (by norm_num) (by norm_num)
  have h₃ := eventually_decay_budget K₃ 760 (r := 2) (c := 4) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_second_packet_label_exponent D,h₁,h₂,h₃]
    with z hz exponent first second third
  intro ε E P lower upper error hP bound Θ G d
  have zp : 0 < z := zero_lt_one.trans_le hz
  have epos : 0 < ε := (by positivity : 0 < Real.exp (-z/2)/2).trans_le lower
  have inverse : ε⁻¹ ≤ 2*Real.exp (z/2) := calc
    _ ≤ (Real.exp (-z/2)/2)⁻¹ :=
      (inv_le_inv₀ epos (by positivity)).mpr lower
    _ = _ := by rw [show -z/2 = -(z/2) by ring,Real.exp_neg,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_inv]
  have powered : P^36 ≤ A^36*Real.exp (36*D*z^(7/4:ℝ)) := calc
    _ ≤ (A*Real.exp (D*z^(7/4:ℝ)))^36 := pow_le_pow_left₀ hP bound 36
    _ = _ := by
      rw [mul_pow,← Real.exp_nat_mul]
      push_cast
      rw [mul_assoc]
  have hlabel : Real.exp (-8*z^2)*P^36/ε ≤ 2*A^36*Real.exp (-4*z^2) := calc
    _ ≤ Real.exp (-8*z^2)*(A^36*Real.exp (36*D*z^(7/4:ℝ)))*(2*Real.exp (z/2)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left powered (Real.exp_pos _).le) inverse (inv_nonneg.mpr epos.le)
        (by positivity)
    _ = 2*A^36*Real.exp (-8*z^2+(36*D*z^(7/4:ℝ)+z/2)) := by
      rw [Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [exponent])) (by positivity)
  rw [← one_div]
  apply (le_div_iff₀ (pow_pos zp 40)).mpr
  calc
    _ ≤ Cgeom*((2*Real.exp (-z/2))*Θ*G^2+Real.exp (-(1/4:ℝ)*z^(3/2:ℝ))+
        2*A^36*Real.exp (-4*z^2))*Θ^60*z^40 := by
      have hΘ : 0 ≤ Θ := by dsimp only [Θ]; positivity
      have hSum : ε*Θ*G^2+d ≤ (2*Real.exp (-z/2))*Θ*G^2+
          Real.exp (-(1/4:ℝ)*z^(3/2:ℝ))+2*A^36*Real.exp (-4*z^2) := by
        dsimp only [d]
        simpa only [add_assoc] using
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right upper hΘ) (sq_nonneg G))
            (add_le_add error hlabel)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSum hg) (pow_nonneg hΘ _)) (pow_nonneg zp.le _)
    _ = K₁*(z^8772*Real.exp (-z/2))+K₂*(z^760*Real.exp (-(1/4:ℝ)*z^(3/2:ℝ)))+
        K₃*(z^760*Real.exp (-4*z^2)) := by
      dsimp only [Θ,G,K₁,K₂,K₃]
      rw [mul_pow,← pow_mul,mul_pow,← pow_mul]
      ring
    _ ≤ 1/3+1/3+1/3 := add_le_add
      (add_le_add (by simpa only [Real.rpow_one,show -(1/2:ℝ)*z = -z/2 by ring] using first) second)
      (by simpa only [Real.rpow_ofNat] using third)
    _ = 1 := by norm_num

end ChaplyginBlowup.Seed
