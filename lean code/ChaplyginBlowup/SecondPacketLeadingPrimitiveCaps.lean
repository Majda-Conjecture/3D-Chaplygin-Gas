import ChaplyginBlowup.LeadingProfileFrameWordCost

/-! Bound the exact zero-grade leading-wave costs by one common
primitive cap. The Gevrey shift appears only in the generator and frame. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Ray DerivativeWeight

set_option maxHeartbeats 9000000 in
theorem second_packet_leading_primitive_caps
    {B E μ ℓ Ce aj rj Hj Lj frameNorm P Θ ε M Δ K R : ℝ}
    (hB : 2 ≤ B) (hE : 1 ≤ E) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hℓ : 0 < ℓ) (hℓB : ℓ⁻¹ ≤ B) (hCe : 0 ≤ Ce)
    (haj : 0 ≤ aj) (hExp : Real.exp aj ≤ B)
    (hShift : Real.exp (Ce*(1+aj)*(2:ℝ)^16) ≤ E)
    (hrj : rj ∈ Icc 0 B) (hHj : Hj ∈ Icc 0 B) (hF : frameNorm ∈ Icc 0 1)
    (hP : P ∈ Icc 0 B) (hΘ : Θ ∈ Icc 0 B) (hε : 0 < ε) (hεB : ε⁻¹ ≤ B)
    (hM : M ∈ Icc 0 B) (hΔ : Δ ∈ Icc 0 B) (hK : K ∈ Icc 0 B) (hR : 1 ≤ R) :
    let U := B^24*E
    let Kf := 1+Hj
    let Hq := frameNorm*Hj
    let rΓ := 2*max rj (2*rj*(1+3*Kf^2*Hq^2))
    let cost := closedProfileFrameWordCosts Ce aj rj Hj Lj 1 frameNorm 0
    let r := 2*max rΓ (M*ℓ⁻¹)
    Kf ∈ Ioc 0 U ∧ Hq ∈ Icc 0 U ∧ μ*P ∈ Icc 0 U ∧
      2*Kf*Hq*weight 1 aj rj ∈ Icc 0 U ∧
      P^2*(560*Θ^10/ε) ∈ Icc 0 U ∧
      rΓ ∈ Icc 0 U ∧ r ∈ Icc 0 U ∧ cost.frame ∈ Icc 0 U ∧ cost.generator ∈ Icc 0 U ∧
      (1+Δ/R)^(2*(5/4:ℝ))*(6*K^3) ∈ Icc 0 U := by
  intro U Kf Hq rΓ cost r
  have hB₁ : 1 ≤ B := one_le_two.trans hB
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have hE₀ := zero_le_one.trans hE
  have addUnit {x : ℝ} {n : ℕ} (hx : x ≤ B^n) : 1+x ≤ B^(n+1) := calc
    _ ≤ B^n+B^n := add_le_add (one_le_pow₀ hB₁) hx
    _ = 2*B^n := (two_mul _).symm
    _ ≤ B*B^n := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := (pow_succ' _ _).symm
  have small (n : ℕ) (hn : n ≤ 24) : B^n ≤ U :=
    (pow_le_pow_right₀ hB₁ hn).trans (le_mul_of_one_le_right (by positivity) hE)
  have low : B ≤ U := by simpa only [pow_one] using small 1 (by decide)
  have Kfpos : 0 < Kf := by unfold Kf; positivity [hHj.1]
  have KfB : Kf ≤ B^2 := by
    simpa only [Kf,pow_one,show (1:ℕ)+1=2 by decide] using addUnit (n := 1) (by simpa using hHj.2)
  have Qpos : 0 ≤ Hq := mul_nonneg hF.1 hHj.1
  have Qcap : Hq ≤ B :=
    (mul_le_of_le_one_left hHj.1 hF.2).trans hHj.2
  have hW : weight 1 aj rj ≤ B^2 := by
    rw [show weight 1 aj rj = rj*Real.exp aj by norm_num [weight],pow_two]
    exact mul_le_mul hrj.2 hExp (Real.exp_nonneg _) hB₀
  have capA : 2*Kf*Hq*weight 1 aj rj ≤ B^6 := calc
    _ ≤ B*B^2*B*B^2 := mul_le_mul
      (mul_le_mul (mul_le_mul hB KfB Kfpos.le hB₀) Qcap Qpos (by positivity)) hW
      (by unfold weight; positivity [hrj.1]) (by positivity)
    _ = _ := by ring
  have h560 : (560:ℝ) ≤ B^10 :=
    (by norm_num : (560:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ zero_le_two hB 10)
  have capJ : P^2*(560*Θ^10/ε) ≤ B^23 := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ B^2*(B^10*B^10*B) := mul_le_mul (pow_le_pow_left₀ hP.1 hP.2 2)
        (mul_le_mul (mul_le_mul h560 (pow_le_pow_left₀ hΘ.1 hΘ.2 10) (by positivity) (by positivity))
          hεB (inv_nonneg.mpr hε.le) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have Γ₀ : 0 ≤ rΓ := by unfold rΓ; exact mul_nonneg zero_le_two (hrj.1.trans (le_max_left _ _))
  have h3 : (3:ℝ) ≤ B^2 := (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hB 2)
  have inner : 3*Kf^2*Hq^2 ≤ B^8 := calc
    _ ≤ B^2*(B^2)^2*B^2 := mul_le_mul
      (mul_le_mul h3 (pow_le_pow_left₀ Kfpos.le KfB 2) (sq_nonneg _) (sq_nonneg _))
      (pow_le_pow_left₀ Qpos Qcap 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring
  have alt : 2*rj*(1+3*Kf^2*Hq^2) ≤ B^11 := calc
    _ ≤ B*B*B^9 := mul_le_mul (mul_le_mul hB hrj.2 hrj.1 hB₀)
      (addUnit (n := 8) inner) (by positivity) (by positivity)
    _ = _ := by ring
  have Γcap : rΓ ≤ B^12 := calc
    _ ≤ B*B^11 := mul_le_mul hB
      (max_le (hrj.2.trans (by simpa only [pow_one] using pow_le_pow_right₀ hB₁ (by decide : 1 ≤ 11))) alt)
      (hrj.1.trans (le_max_left _ _)) hB₀
    _ = _ := by ring
  have rcap : r ≤ B^13 := calc
    _ ≤ B*B^12 := mul_le_mul hB
      (max_le Γcap ((mul_le_mul hM.2 hℓB (inv_nonneg.mpr hℓ.le) hB₀).trans
        (by rw [← pow_two]; exact pow_le_pow_right₀ hB₁ (by decide)))) (Γ₀.trans (le_max_left _ _)) hB₀
    _ = _ := by ring
  obtain ⟨frameVal,genVal⟩ := closedProfileFrameWordCosts_zero Ce aj rj Hj Lj frameNorm
  have frameExp : Real.exp (Ce*(1+aj)) ≤ E := by
    apply (Real.exp_le_exp.mpr ?_).trans hShift
    exact le_mul_of_one_le_right (by positivity) (by norm_num)
  have frameCap : cost.frame ≤ U := by
    change cost.frame = Hq*Real.exp (Ce*(1+aj)) at frameVal
    rw [frameVal]
    exact mul_le_mul (Qcap.trans (by simpa only [pow_one] using pow_le_pow_right₀ hB₁ (by decide : 1 ≤ 24)))
      frameExp (Real.exp_nonneg _) (by positivity)
  have genCap : cost.generator ≤ U := by
    change cost.generator = (36*Kf^2*Hq^2)*rΓ*Real.exp (Ce*(1+aj)*(2:ℝ)^16) at genVal
    rw [genVal]
    have h36 : (36:ℝ) ≤ B^6 :=
      (by norm_num : (36:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ zero_le_two hB 6)
    have poly : (36*Kf^2*Hq^2)*rΓ ≤ B^24 := calc
      _ ≤ (B^6*(B^2)^2*B^2)*B^12 := mul_le_mul
        (mul_le_mul (mul_le_mul h36 (pow_le_pow_left₀ Kfpos.le KfB 2) (sq_nonneg _) (by positivity))
          (pow_le_pow_left₀ Qpos Qcap 2) (sq_nonneg _) (by positivity)) Γcap Γ₀ (by positivity)
      _ = _ := by ring
    exact mul_le_mul poly hShift (Real.exp_nonneg _) (by positivity)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have space : (1+Δ/R)^(2*(5/4:ℝ)) ≤ B^6 := calc
    _ ≤ (1+Δ)^(2*(5/4:ℝ)) := Real.rpow_le_rpow (by positivity [hΔ.1])
      (add_le_add_right (div_le_self hΔ.1 hR) 1) (by norm_num)
    _ ≤ (1+Δ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hΔ.1) (by norm_num)
    _ ≤ (B^2)^3 := by
      rw [Real.rpow_ofNat]
      apply pow_le_pow_left₀ (by positivity [hΔ.1]) _
      simpa only [pow_one,show (1:ℕ)+1=2 by decide] using addUnit (n := 1) (by simpa using hΔ.2)
    _ = _ := by ring
  have h6 : (6:ℝ) ≤ B^3 := (by norm_num : (6:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ zero_le_two hB 3)
  have dist : (1+Δ/R)^(2*(5/4:ℝ))*(6*K^3) ≤ B^12 := calc
    _ ≤ B^6*(B^3*B^3) := mul_le_mul space (mul_le_mul h6 (pow_le_pow_left₀ hK.1 hK.2 3)
      (by positivity [hK.1]) (by positivity)) (by positivity [hK.1]) (by positivity)
    _ = _ := by ring
  refine ⟨⟨Kfpos,KfB.trans (small 2 (by decide))⟩,⟨Qpos,Qcap.trans low⟩,
    ⟨mul_nonneg hμ hP.1,((mul_le_of_le_one_left hP.1 hμ₁).trans hP.2).trans low⟩,
    ⟨by unfold weight; positivity [hrj.1],capA.trans (small 6 (by decide))⟩,
    ⟨by positivity [hP.1,hΘ.1],capJ.trans (small 23 (by decide))⟩,
    ⟨Γ₀,Γcap.trans (small 12 (by decide))⟩,
    ⟨by unfold r; exact mul_nonneg zero_le_two (Γ₀.trans (le_max_left _ _)),rcap.trans (small 13 (by decide))⟩,
    ⟨?_,frameCap⟩,⟨?_,genCap⟩,⟨by positivity [hΔ.1,hK.1],dist.trans (small 12 (by decide))⟩⟩
  · rw [frameVal]
    positivity
  · rw [genVal]
    positivity

end ChaplyginBlowup.Seed
