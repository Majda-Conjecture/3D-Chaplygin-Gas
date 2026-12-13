import ChaplyginBlowup.AngleBump
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Periodize the narrow cutoff to obtain the 2π-periodic function η_ν. The sum over translates can be differentiated across the endpoints of a period. -/
noncomputable section

open Set Filter
open scoped Topology ContDiff
open ChaplyginBlowup.GevreyCutoff

namespace ChaplyginBlowup.Angle

def period : ℝ := 2 * Real.pi
theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos

def bump (ν t : ℝ) : ℝ := ∑' k : ℤ, eta ((t + (k:ℝ)*period) / ν)

theorem bump_periodic (ν : ℝ) : Function.Periodic (bump ν) period := by
  intro t
  unfold bump
  conv_rhs => rw [← (Equiv.addRight (1:ℤ)).tsum_eq]
  apply tsum_congr
  intro k
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  congr 2
  ring

theorem bump_even (ν t : ℝ) : bump ν (-t) = bump ν t := by
  unfold bump
  conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [← eta_even ((t + -(k:ℝ) * period)/ν)]
  congr 1
  ring

theorem bump_centered {ν t : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) (ht : |t| < Real.pi + 1) :
    bump ν t = eta (t/ν) := by
  unfold bump
  rw [tsum_eq_single (0:ℤ)]
  · simp
  intro k hk
  by_contra h
  obtain ⟨hl, hr⟩ := eta_support (subset_tsupport _ h)
  have hsmall : |(t + (k:ℝ)*period)/ν| ≤ 1/2 := abs_le.mpr ⟨by linarith, hr⟩
  rw [abs_div, abs_of_pos hν, div_le_iff₀ hν] at hsmall
  have ha : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hlarge := le_mul_of_one_le_left period_pos.le ha
  have htri : |(k:ℝ)*period| ≤ |t + (k:ℝ)*period| + |t| := by
    simpa only [add_sub_cancel_left] using abs_sub (t + (k:ℝ)*period) t
  rw [abs_mul, abs_of_pos period_pos] at htri
  unfold period at hlarge htri hsmall
  linarith [Real.pi_gt_three]

theorem bump_local {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) (t : ℝ) :
    ∃ a : ℝ, bump ν =ᶠ[𝓝 t] fun y => eta ((y-a)/ν) := by
  let k := toIcoDiv period_pos (-Real.pi) t
  let a := k • period
  have hrepr : t - a = toIcoMod period_pos (-Real.pi) t := rfl
  obtain ⟨hlo, hhi⟩ := toIcoMod_mem_Ico period_pos (-Real.pi) t
  have ht : |t-a| < Real.pi+1 := by
    rw [hrepr, abs_lt]
    have hhi' : toIcoMod period_pos (-Real.pi) t < Real.pi :=
      hhi.trans_eq (by unfold period; ring)
    constructor <;> linarith only [hlo, hhi']
  have hnear : ∀ᶠ y in 𝓝 t, |y-a| < Real.pi+1 :=
    (continuousAt_id.sub continuousAt_const).abs.eventually_lt continuousAt_const ht
  refine ⟨a, ?_⟩
  filter_upwards [hnear] with y hy
  have hshift := (bump_periodic ν).zsmul k (y-a)
  calc
    bump ν y = bump ν (y-a) := by simpa only [← show k • period = a from rfl, sub_add_cancel] using hshift
    _ = _ := bump_centered hν hν₁ hy

theorem bump_smooth {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) : ContDiff ℝ ∞ (bump ν) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  obtain ⟨a, ha⟩ := bump_local hν hν₁ t
  have hs : ContDiff ℝ ∞ (fun y : ℝ => eta ((y-a)/ν)) :=
    eta_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact hs.contDiffAt.congr_of_eventuallyEq ha

theorem bump_range {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) (t : ℝ) :
    0 ≤ bump ν t ∧ bump ν t ≤ 1 := by
  obtain ⟨a, ha⟩ := bump_local hν hν₁ t
  rw [ha.eq_of_nhds]
  exact eta_range _

theorem bump_gevrey {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (bump ν) t| ≤ Real.exp 1 * 130^n * (n.factorial : ℝ)^2 * (ν⁻¹)^n := by
  obtain ⟨a, ha⟩ := bump_local hν hν₁ t
  have he : (fun y : ℝ => eta ((y-a)/ν)) =
      fun y => (fun z => eta (ν⁻¹*z)) (y-a) := by funext y; rw [div_eq_inv_mul]
  have hη : ContDiff ℝ n eta := eta_smooth.of_le (mod_cast le_top)
  rw [ha.iteratedDeriv_eq, he, iteratedDeriv_comp_sub_const (f := fun z : ℝ => eta (ν⁻¹*z)) (s := a) (n := n),
    iteratedDeriv_comp_const_mul hη ν⁻¹]
  simp only [abs_mul, abs_pow, abs_inv, abs_of_pos hν]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (eta_gevrey n _) (by positivity)

end ChaplyginBlowup.Angle
