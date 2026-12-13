import ChaplyginBlowup.SeedFrequencyParameters

/-! Pay the seed correction and the initial profile Fourier terms at the
seed frequency, with all order and profile costs preceding the Mach number. -/
noncomputable section
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The physical weight radius is paid from the same exponent as the
Newton correction in the seed estimate. -/
theorem outer_seed_weighted_correction_at_mach {μ freq R Cq G d Rwt : ℝ} {N : ℕ}
    (hf : 1 ≤ freq) (hμ : μ = freq^(-R)) (hCq : 0 ≤ Cq)
    (hG : G ≤ 2*(1+R)*Real.log freq) (hRad : Rwt ≤ freq^(d*(1+R)))
    (hN : (2*Cq+d+2)*(1+R)+2 < (N:ℝ)) :
    Rwt*Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) ≤ μ^2*freq⁻¹ := by
  have hp := zero_lt_one.trans_le hf
  have pay := mul_le_mul_of_nonneg_left hG hCq
  calc
    _ ≤ freq^(d*(1+R))*Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) :=
      mul_le_mul_of_nonneg_right hRad (Real.exp_nonneg _)
    _ = Real.exp (Real.log freq*(d*(1+R))+(-((N:ℝ)*Real.log freq)+Cq*G)) := by
      rw [Real.rpow_def_of_pos hp]
      exact (Real.exp_add _ _).symm
    _ ≤ Real.exp (Real.log freq*(-(N:ℝ)+(2*Cq+d)*(1+R))) := by
      apply Real.exp_le_exp.mpr
      linarith only [pay]
    _ = freq^(-(N:ℝ)+(2*Cq+d)*(1+R)) := (Real.rpow_def_of_pos hp _).symm
    _ ≤ μ^2*freq⁻¹ := by simpa only [hμ] using seed_correction_power_le hf hN

theorem outer_seed_correction_at_mach {μ freq R Cq G d : ℝ} {N : ℕ}
    (hf : 1 ≤ freq) (hμ : μ = freq^(-R)) (hR : 0 ≤ R) (hCq : 0 ≤ Cq) (hd : 0 ≤ d)
    (hG : G ≤ 2*(1+R)*Real.log freq) (hN : (2*Cq+d+2)*(1+R)+2 < (N:ℝ)) :
    Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) ≤ μ^2*freq⁻¹ := by
  have radius := Real.one_le_rpow hf (mul_nonneg hd (add_nonneg zero_le_one hR))
  simpa only [one_mul] using outer_seed_weighted_correction_at_mach hf hμ hCq hG radius hN

theorem outer_seed_initial_cost_le {s μ freq C₀ C K V D Av Ac err : ℝ}
    (hs : 0 ≤ s) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hf : 1 ≤ freq)
    (hc₀ : 0 ≤ C₀) (hc : 0 ≤ C) (hK : 0 ≤ K) (hV : 0 ≤ Av) (hA : 0 ≤ Ac)
    (hv : V ≤ Av*(freq*μ)) (hd : D ≤ Ac*(freq*μ^2)) (he : err ≤ μ^2*freq⁻¹) :
    3*(μ*C₀+C*V*freq^(s-1)+K*err)+C*D*freq^(s-2) ≤
      (3*(C₀+C*Av+K)+C*Ac)*(μ*freq^s+μ^2) := by
  let size := μ*freq^s+μ^2
  have hp := zero_lt_one.trans_le hf
  have hμsq : μ^2 ≤ μ := by
    simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hμ₁ hμ.le
  have hbase : μ ≤ size := (le_mul_of_one_le_right hμ.le (Real.one_le_rpow hf hs)).trans
    (le_add_of_nonneg_right (sq_nonneg μ))
  have hsq : μ^2 ≤ size := le_add_of_nonneg_left (mul_nonneg hμ.le (Real.rpow_nonneg hp.le _))
  have hTop : μ*freq^s ≤ size := le_add_of_nonneg_right (sq_nonneg μ)
  have hErr := he.trans ((mul_le_of_le_one_right (sq_nonneg μ) (inv_le_one_of_one_le₀ hf)).trans hsq)
  have vel : V*freq^(s-1) ≤ Av*size := calc
    _ ≤ (Av*(freq*μ))*freq^(s-1) := mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hp.le _)
    _ = Av*(μ*(freq^((1:ℝ))*freq^(s-1))) := by rw [Real.rpow_one]; ring
    _ = Av*(μ*freq^s) := by rw [← Real.rpow_add hp,show 1+(s-1) = s by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left hTop hV
  have sound : D*freq^(s-2) ≤ Ac*size := calc
    _ ≤ (Ac*(freq*μ^2))*freq^(s-2) := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hp.le _)
    _ = Ac*(μ^2*(freq^((1:ℝ))*freq^(s-2))) := by rw [Real.rpow_one]; ring
    _ = Ac*(μ^2*freq^(s-1)) := by rw [← Real.rpow_add hp,show 1+(s-2) = s-1 by ring]
    _ ≤ Ac*(μ*freq^s) := mul_le_mul_of_nonneg_left (mul_le_mul hμsq
      (Real.rpow_le_rpow_of_exponent_le hf (by linarith only)) (Real.rpow_nonneg hp.le _) hμ.le) hA
    _ ≤ _ := mul_le_mul_of_nonneg_left hTop hA
  have hv' := mul_le_mul_of_nonneg_left vel hc
  have hd' := mul_le_mul_of_nonneg_left sound hc
  have he' := mul_le_mul_of_nonneg_left hErr hK
  have hb' := mul_le_mul_of_nonneg_right hbase hc₀
  change _ ≤ (3*(C₀+C*Av+K)+C*Ac)*size
  linarith only [hv',hd',he',hb']

end ChaplyginBlowup.Seed
