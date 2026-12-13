import ChaplyginBlowup.OuterScaleWidths
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Tail budgets and the small power of μ in the fixed-μ layer construction. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup.Acoustic

theorem outer_exponential_tail {z b : ℝ} (hz : 2 ≤ z) (hb : 0 < b) (j : ℕ) :
    let q := Real.exp (-b*outerFastScale z j)
    Summable (fun n : ℕ => Real.exp (-b*outerFastScale z (j+n))) ∧
      (∑' n : ℕ, Real.exp (-b*outerFastScale z (j+n))) ≤ q/(1-q) := by
  intro q
  have hPos (n : ℕ) : 2 ≤ outerFastScale z n := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [outerFastScale]
      nlinarith only [ih,sq_nonneg (outerFastScale z n-2)]
  have hLower (n : ℕ) : ((n:ℝ)+1)*outerFastScale z j ≤ outerFastScale z (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,Nat.add_succ,outerFastScale]
      let x := outerFastScale z (j+n)
      let y := outerFastScale z j
      have hx : 2*x ≤ x^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ x-2 from sub_nonneg.mpr (hPos (j+n)))
          (zero_le_two.trans (hPos (j+n)))]
      have hy : y ≤ x := by
        apply le_trans _ ih
        exact le_mul_of_one_le_left (zero_le_two.trans (hPos j))
          (le_add_of_nonneg_left (Nat.cast_nonneg n))
      change ((n:ℝ)+1+1)*y ≤ x^2
      linarith only [ih,hy,hx]
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by
    have hp := mul_pos hb (zero_lt_two.trans_le (hPos j))
    linarith only [hp])
  have hGeo : Summable (fun n : ℕ => q^(n+1)) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hq₀ hq₁).mul_left q
  have hLe (n : ℕ) : Real.exp (-b*outerFastScale z (j+n)) ≤ q^(n+1) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hi := mul_le_mul_of_nonneg_left (hLower n) hb.le
    nlinarith only [hi]
  have hNonneg (n : ℕ) : 0 ≤ Real.exp (-b*outerFastScale z (j+n)) := Real.exp_nonneg _
  have hs := Summable.of_nonneg_of_le hNonneg hLe hGeo
  refine ⟨hs,(hs.tsum_le_tsum hLe hGeo).trans_eq ?_⟩
  rw [div_eq_mul_inv]
  simp only [pow_succ',tsum_mul_left,tsum_geometric_of_lt_one hq₀ hq₁]

theorem stretched_exponential_dominates_power {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (d : ℝ) :
    Tendsto (fun x : ℝ => x^d*Real.exp (-c*x^r)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d/r) c hc).comp
    (tendsto_rpow_atTop hr)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  change (x^r)^(d/r)*Real.exp (-c*x^r) = x^d*Real.exp (-c*x^r)
  rw [← Real.rpow_mul hx,show r*(d/r)=d by field_simp [hr.ne']]

theorem seed_frequency_smallness {μ η R s : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hη : 0 < η) (hR : 0 < R) (hs : s/R ≤ η/(1+η)) :
    μ*(μ^(-1/R))^s+μ^2 ≤ 2*μ^(1/(1+η)) := by
  have h₀ : 0 < 1+η := by positivity
  have hPower : 1/(1+η) ≤ 1-s/R := by
    have hE : η/(1+η)+1/(1+η) = 1 := by field_simp [h₀.ne']; ring
    linarith only [hs,hE]
  have h₂ : 1/(1+η) ≤ (2:ℝ) := (div_le_iff₀ h₀).2 (by linarith)
  have hEq : μ*(μ^(-1/R))^s = μ^(1-s/R) := calc
    _ = μ^(1:ℝ)*μ^((-1/R)*s) := by rw [Real.rpow_one,Real.rpow_mul hμ.le]
    _ = _ := by
      rw [← Real.rpow_add hμ]
      congr 1
      ring
  rw [hEq,two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hμ hμ₁ hPower) (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hμ hμ₁ (by exact_mod_cast h₂))

end ChaplyginBlowup.Acoustic
