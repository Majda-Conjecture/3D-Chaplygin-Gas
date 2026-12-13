import ChaplyginBlowup.OuterSeedFrequencyCost

/-! At the prescribed initial frequency, the finite profile Fourier bounds
and the smallness required to take the reciprocal hold for the same Mach
number. The two multiplicities count the velocity and scalar packets. -/
noncomputable section
namespace ChaplyginBlowup.Seed
open Acoustic

theorem finite_initial_fourier_mach_budget {s η R μ freq Z C₀ C nv nc : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (hR : 0 < R) (ratio : s/R ≤ η/(1+η))
    (hμ : 0 < μ) (unit : μ ≤ 1) (hf : 1 ≤ freq) (rel : freq=μ^(-1/R))
    (pay : Z ≤ freq) (hc₀ : 0 ≤ C₀) (hc : 0 ≤ C)
    (hv : 0 ≤ nv) (hn : 0 ≤ nc) (small : (nc+1)*μ ≤ 1/2) :
    nc*(μ^2*Z)*(freq⁻¹)^2 ≤ 1/2 ∧
    3*(μ*C₀+C*nv*(μ*Z)*freq^(s-1))+C*nc*(μ^2*Z)*freq^(s-2) ≤
      (2*(3*(C₀+C*nv)+C*nc))*μ^(1/(1+η)) := by
  have fp := zero_lt_one.trans_le hf
  have sq : μ^2 ≤ μ := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left unit hμ.le
  have vc : nv*(μ*Z) ≤ nv*(freq*μ) := by
    rw [mul_comm freq μ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay hμ.le) hv
  have sc : nc*(μ^2*Z) ≤ nc*(freq*μ^2) := by
    rw [mul_comm freq (μ^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay (sq_nonneg μ)) hn
  constructor
  · calc
      _ ≤ (nc*(freq*μ^2))*(freq⁻¹)^2 := mul_le_mul_of_nonneg_right sc (sq_nonneg _)
      _ = nc*μ^2*freq⁻¹ := by field_simp [fp.ne']
      _ ≤ nc*μ^2 := mul_le_of_le_one_right (mul_nonneg hn (sq_nonneg μ)) (inv_le_one_of_one_le₀ hf)
      _ ≤ (nc+1)*μ := mul_le_mul (le_add_of_nonneg_right zero_le_one) sq (sq_nonneg _) (add_nonneg hn zero_le_one)
      _ ≤ _ := small
  · have orig := outer_seed_initial_cost_le hs hμ unit hf hc₀ hc (le_rfl : (0:ℝ) ≤ 0) hv hn vc sc
      (mul_nonneg (sq_nonneg μ) (inv_nonneg.mpr fp.le))
    have coarse : 3*(μ*C₀+C*nv*(μ*Z)*freq^(s-1))+C*nc*(μ^2*Z)*freq^(s-2) ≤
        (3*(C₀+C*nv)+C*nc)*(μ*freq^s+μ^2) := by
      simpa only [zero_mul,add_zero,mul_assoc] using orig
    have tiny : μ*freq^s+μ^2 ≤ 2*μ^(1/(1+η)) := by
      rw [rel]
      exact seed_frequency_smallness hμ unit hη hR ratio
    calc
      _ ≤ _ := coarse
      _ ≤ (3*(C₀+C*nv)+C*nc)*(2*μ^(1/(1+η))) :=
        mul_le_mul_of_nonneg_left tiny (by positivity)
      _ = _ := by ring
end ChaplyginBlowup.Seed
