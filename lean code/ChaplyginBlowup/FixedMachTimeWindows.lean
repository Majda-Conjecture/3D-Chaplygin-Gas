import ChaplyginBlowup.OuterSummationBounds

/-! Use the manuscript's actual frame parameters in the time-window
argument. Both the times of the peaks and the windows of existence are
in physical time. The n-th increment reaches the (n+1)-st peak. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9000000 in
theorem exists_fixedMach_timeWindow_threshold_with_bounds :
    ∃ Z : ℝ, 2 ≤ Z ∧ ∀ z ≥ Z, ∀ {μ : ℝ}, 0 < μ →
      ∀ a β : ℕ → ℝ,
      (∀ n, a n ∈ Icc (1/2:ℝ) 2) →
      (∀ n, β n*(outerFrameScale z n)^2 ∈ Icc (1/2:ℝ) 2) →
      let d (n : ℕ) := μ⁻¹*outerSlowWidth z n
      let Δ (n : ℕ) := μ⁻¹*(outerFrameScale z (n+1)/
        Real.sqrt (β n*a n*outerShearSize z n))
      let t (n : ℕ) := ∑ i ∈ Finset.range n, Δ i
      let S (n : ℕ) := t n+6*d n
      let T := ∑' n, Δ n
      t 0 = 0 ∧ 0 < T ∧ T ≤ μ⁻¹ ∧ StrictMono t ∧ Tendsto t atTop (𝓝 T) ∧
        (∀ n, t n ∈ Ico 0 T ∧ t (n+1) ∈ Ioo 0 T ∧ T < S n) ∧
        (∀ n, S (n+1) < S n) ∧ d 0/2 ≤ T ∧ T < 6*d 0 ∧ ∀ n, T-t n ≤ 4*d n := by
  obtain ⟨Z,hZ,hRat⟩ := exists_outerSlowWidth_dyadic_threshold
  refine ⟨Z,hZ,?_⟩
  intro z hz μ hμ a β ha hβ d Δ t S T
  have hz₂ : 2 ≤ z := hZ.trans hz
  have hz₁ : 1 ≤ z := one_le_two.trans hz₂
  have hz₀ : 0 < z := zero_lt_one.trans_le hz₁
  have hInv : 0 < μ⁻¹ := inv_pos.mpr hμ
  have hf (n : ℕ) : 0 < outerFastScale z n := by
    induction n with
    | zero => exact hz₀
    | succ n hn => exact pow_pos hn 2
  have hX (n : ℕ) : 0 < outerFrameScale z n := by
    cases n with
    | zero => exact pow_pos hz₀ 4
    | succ n => exact pow_pos (hf n) 4
  have hA (n : ℕ) : 0 < outerShearSize z n := by
    cases n with
    | zero => exact pow_pos (pow_pos hz₀ 4) 1000
    | succ n => exact Real.exp_pos _
  have hd (n : ℕ) : 0 < d n := mul_pos hInv (outerSlowWidth_pos hz₁ n)
  have hHalf (n : ℕ) : d (n+1) ≤ d n/2 := by
    calc
      _ ≤ μ⁻¹*(outerSlowWidth z n/2) := mul_le_mul_of_nonneg_left (hRat z hz n) hInv.le
      _ = _ := by dsimp only [d]; ring
  have hDelay (n : ℕ) : d n/2 ≤ Δ n ∧ Δ n ≤ 2*d n := by
    have h := outer_target_delay_bounds (hX n) (hX (n+1)) (hA n) (ha n) (hβ n)
    dsimp only at h
    rw [← outerSlowWidth_eq hz₁ n] at h
    have h₁ := mul_le_mul_of_nonneg_left h.1 hInv.le
    have h₂ := mul_le_mul_of_nonneg_left h.2 hInv.le
    have hEq : d n/2 = μ⁻¹*(outerSlowWidth z n/2) := by dsimp only [d]; ring
    exact ⟨hEq.le.trans h₁,h₂.trans_eq (by dsimp only [d]; ring)⟩
  have h := outer_times_of_dyadic_widths d Δ hd hHalf hDelay
  rcases h with ⟨_,hMono,hLim,hLow,hHigh,hCover,hOrder⟩
  have ht₀ : t 0 = 0 := by simp [t]
  have hz4 : (2:ℝ)^4 ≤ z^4 := pow_le_pow_left₀ (by norm_num) hz₂ 4
  have hzPow : 6 ≤ (z^4)^498 := calc
    _ ≤ (2:ℝ)^4 := by norm_num
    _ ≤ z^4 := hz4
    _ = (z^4)^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2^4).trans hz4) (by decide)
  have hPay : 6*outerSlowWidth z 0 ≤ 1 := by
    change 6*((z^4)^498)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos (pow_pos hz₀ _) _)).2 hzPow
  have hLife : 6*d 0 ≤ μ⁻¹ := calc
    _ = μ⁻¹*(6*outerSlowWidth z 0) := by dsimp only [d]; ring
    _ ≤ _ := mul_le_of_le_one_right hInv.le hPay
  refine ⟨ht₀,(half_pos (hd 0)).trans_le hLow,hHigh.le.trans hLife,hMono,hLim,?_,hOrder,hLow,hHigh,fun n => (hCover n).2.1⟩
  intro n
  have ht (m : ℕ) : 0 ≤ t m := by rw [← ht₀]; exact hMono.monotone (Nat.zero_le m)
  have htn : 0 < t (n+1) := by rw [← ht₀]; exact hMono (Nat.succ_pos n)
  exact ⟨⟨ht n,(hCover n).1⟩,⟨htn,(hCover (n+1)).1⟩,(hCover n).2.2⟩

set_option maxHeartbeats 9000000 in
theorem exists_fixedMach_timeWindow_threshold :
    ∃ Z : ℝ, 2 ≤ Z ∧ ∀ z ≥ Z, ∀ {μ : ℝ}, 0 < μ →
      ∀ a β : ℕ → ℝ,
      (∀ n, a n ∈ Icc (1/2:ℝ) 2) →
      (∀ n, β n*(outerFrameScale z n)^2 ∈ Icc (1/2:ℝ) 2) →
      let d (n : ℕ) := μ⁻¹*outerSlowWidth z n
      let Δ (n : ℕ) := μ⁻¹*(outerFrameScale z (n+1)/
        Real.sqrt (β n*a n*outerShearSize z n))
      let t (n : ℕ) := ∑ i ∈ Finset.range n, Δ i
      let S (n : ℕ) := t n+6*d n
      let T := ∑' n, Δ n
      t 0 = 0 ∧ 0 < T ∧ T ≤ μ⁻¹ ∧ StrictMono t ∧ Tendsto t atTop (𝓝 T) ∧
        (∀ n, t n ∈ Ico 0 T ∧ t (n+1) ∈ Ioo 0 T ∧ T < S n) ∧
        ∀ n, S (n+1) < S n := by
  obtain ⟨Z,hZ,clock⟩ := exists_fixedMach_timeWindow_threshold_with_bounds
  refine ⟨Z,hZ,?_⟩
  intro z hz μ hμ a β ha hβ
  obtain ⟨hInit,hT,hLife,hMono,hTend,hWindow,hNest,_⟩ := clock z hz hμ a β ha hβ
  exact ⟨hInit,hT,hLife,hMono,hTend,hWindow,hNest⟩

/-- The frame tilt fixes the comparison horizon with a uniform
polynomial cost. This is the choice Θ = 4(1 + X Y). -/
theorem outerFrameTheta_bounds {X Y β : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hβ : β*X^2 ∈ Icc (1/2:ℝ) 2) :
    0 < β ∧ β ≤ 2/X^2 ∧ 2+(Real.sqrt β)⁻¹+Y/Real.sqrt β ≤ 4*(1+X*Y) := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hβ₀ : 0 < β := pos_of_mul_pos_left ((half_pos one_pos).trans_le hβ.1) (sq_nonneg X)
  have hβ₁ : β ≤ 2/X^2 := (le_div_iff₀ (sq_pos_of_pos hx)).2 hβ.2
  have hS : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ₀
  have hQ : (Real.sqrt β)⁻¹ ≤ 2*X := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hS).2
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hβ₀.le]
    nlinarith only [hβ.1]
  have hYQ : Y/Real.sqrt β ≤ Y*(2*X) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hQ (zero_le_one.trans hY)
  have hXY : X ≤ X*Y := le_mul_of_one_le_right hx.le hY
  exact ⟨hβ₀,hβ₁,by nlinarith only [hQ,hYQ,hXY]⟩

private theorem sqrt_ray_scale {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    Real.sqrt (a*A) = a/Real.sqrt (a/A) := by
  have hQ : 0 < Real.sqrt (a/A) := Real.sqrt_pos.2 (div_pos ha hA)
  apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg ha.le hA.le) (div_nonneg ha.le hQ.le)).2
  rw [div_pow,Real.sq_sqrt (div_nonneg ha.le hA.le)]
  field_simp [ha.ne',hA.ne']

/-- The time in the frame recursion is the target time in the ray
coordinates for the same coefficient and the same parent shear. -/
theorem outer_ray_target_delay_eq {a A β : ℝ} (ha : 0 < a) (hA : 0 < A) (hβ : 0 < β)
    (X : ℝ) :
    X/Real.sqrt (β*a*A) = (Real.sqrt (a/A)/a)*(X/Real.sqrt β) := by
  have hQ : 0 < Real.sqrt (a/A) := Real.sqrt_pos.2 (div_pos ha hA)
  rw [mul_assoc,Real.sqrt_mul hβ.le,sqrt_ray_scale ha hA]
  field_simp [ha.ne',hQ.ne',(Real.sqrt_pos.2 hβ).ne']

/-- Convert the paid width into the upper bound used by the ray
comparison, with the unscaled slow time in this identity. -/
theorem outer_ray_extra_time_le {a A d Θ : ℝ} (ha : 0 < a) (hA : 0 < A) (hΘ : 0 < Θ)
    (h : 6*d*Real.sqrt (a*A)*Θ^60 ≤ 1) :
    6*d ≤ (Real.sqrt (a/A)/a)*Θ⁻¹^60 := by
  have hQ : 0 < Real.sqrt (a/A) := Real.sqrt_pos.2 (div_pos ha hA)
  have hS : 0 < Real.sqrt (a*A) := Real.sqrt_pos.2 (mul_pos ha hA)
  calc
    _ ≤ 1/(Real.sqrt (a*A)*Θ^60) := (le_div_iff₀ (mul_pos hS (pow_pos hΘ _))).2
      (by simpa only [mul_assoc] using h)
    _ = _ := by
      rw [sqrt_ray_scale ha hA,div_eq_mul_inv,one_mul,mul_inv_rev,inv_div,inv_pow]
      ring

set_option maxHeartbeats 14600000 in
/-- The extra time after the new target fits in the short interval
required by the ray comparison. The first transition uses the seed's
polynomial shear, and the later ones use successive exponential shears. -/
theorem eventually_fixedMach_rayWindow_short {C : ℝ} (hC : 0 < C) :
    ∀ᶠ z : ℝ in atTop, 4 ≤ z ∧ ∀ (n : ℕ) {a Θ : ℝ}, a ∈ Icc (1/2:ℝ) 2 →
      0 ≤ Θ → Θ ≤ C*(1+outerFrameScale z n*outerFrameScale z (n+1)) →
      6*outerSlowWidth z (n+1)*Real.sqrt (a*outerShearSize z n)*Θ^60 ≤ 1 := by
  let K := 12*(2*C)^60
  let g (z : ℝ) := K*(z^2492*Real.exp (-(1/4:ℝ)*z))
  have hDecay : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((2492:ℕ):ℝ) (1/4) (by norm_num : (0:ℝ) < 1/4)).const_mul K
    simpa only [g,Real.rpow_natCast,mul_zero] using h
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 (hDecay.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop Z] with z hz hzZ
  have hFast (n : ℕ) : z ≤ outerFastScale z n := by
    induction n with
    | zero => rfl
    | succ n hn =>
      have h : 1 ≤ outerFastScale z n := ((by norm_num : (1:ℝ) ≤ 4).trans hz).trans hn
      rw [outerFastScale,pow_two]
      exact hn.trans (le_mul_of_one_le_right (zero_le_one.trans h) h)
  have hGrow (n : ℕ) : outerFastScale z n ≤ outerFastScale z (n+1) := by
    have h : 1 ≤ outerFastScale z n := ((by norm_num : (1:ℝ) ≤ 4).trans hz).trans (hFast n)
    rw [outerFastScale,pow_two]
    exact le_mul_of_one_le_right (zero_le_one.trans h) h
  refine ⟨hz,?_⟩
  intro n a Θ ha hΘ hΘb
  let y := outerFastScale z n
  have hy : 4 ≤ y := hz.trans (hFast n)
  have hy₁ : 1 ≤ y := (by norm_num : (1:ℝ) ≤ 4).trans hy
  have hy₀ : 0 ≤ y := zero_le_one.trans hy₁
  have hPrev : outerFrameScale z n ≤ y^4 := by
    cases n with
    | zero => exact le_rfl
    | succ j =>
      change (outerFastScale z j)^4 ≤ (outerFastScale z (j+1))^4
      exact pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 4).trans (hz.trans (hFast j))) (hGrow j) 4
  have hXY : outerFrameScale z n*outerFrameScale z (n+1) ≤ y^8 := by
    change outerFrameScale z n*y^4 ≤ y^8
    exact (mul_le_mul_of_nonneg_right hPrev (pow_nonneg hy₀ _)).trans_eq
      (by rw [← pow_add])
  have hΘ' : Θ ≤ (2*C)*y^8 := by
    calc
      _ ≤ C*(1+y^8) := hΘb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hXY) hC.le)
      _ ≤ C*(y^8+y^8) := mul_le_mul_of_nonneg_left
        (add_le_add (one_le_pow₀ hy₁ (n := 8)) le_rfl) hC.le
      _ = _ := by ring
  have hΘpow : Θ^60 ≤ (2*C)^60*y^480 := by
    calc
      _ ≤ ((2*C)*y^8)^60 := pow_le_pow_left₀ hΘ hΘ' 60
      _ = _ := by rw [mul_pow,← pow_mul]
  have hOld : Real.sqrt (outerShearSize z n) ≤ y^2000*Real.exp (y/4) := by
    have hExp : 1 ≤ Real.exp (y/4) := Real.one_le_exp_iff.mpr (div_nonneg hy₀ (by norm_num))
    cases n with
    | zero =>
      change Real.sqrt ((z^4)^1000) ≤ z^2000*Real.exp (z/4)
      rw [show (z^4)^1000 = ((z^4)^500)^2 from pow_mul (z^4) 500 2,
        Real.sqrt_sq (by positivity),← pow_mul]
      exact le_mul_of_one_le_right (by positivity) hExp
    | succ j =>
      let x := outerFastScale z j
      have hx : 2 ≤ x := (by norm_num : (2:ℝ) ≤ 4).trans (hz.trans (hFast j))
      have hxy : x/2 ≤ y/4 := by
        change x/2 ≤ (x^2)/4
        nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (zero_le_two.trans hx)]
      have he : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
        apply (Real.sqrt_eq_iff_eq_sq (Real.exp_pos x).le (Real.exp_pos _).le).2
        rw [pow_two,← Real.exp_add,add_halves]
      change Real.sqrt (Real.exp x) ≤ _
      rw [he]
      exact (Real.exp_le_exp.mpr hxy).trans
        (le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ hy₁))
  have ha₀ : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 1/2).trans ha.1
  have haSqrt : Real.sqrt a ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num,ha.2.trans (by norm_num)⟩
  have hShear : Real.sqrt (a*outerShearSize z n) ≤ 2*(y^2000*Real.exp (y/4)) := by
    rw [Real.sqrt_mul ha₀]
    exact mul_le_mul haSqrt hOld (Real.sqrt_nonneg _) (by norm_num)
  have hWidth : outerSlowWidth z (n+1) = y^12*Real.exp (-y/2) := rfl
  calc
    _ ≤ (6*outerSlowWidth z (n+1))*(2*(y^2000*Real.exp (y/4)))*((2*C)^60*y^480) := by
      rw [hWidth]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hShear (by positivity)) hΘpow
        (pow_nonneg hΘ _) (by positivity)
    _ = g y := by
      rw [hWidth]
      calc
        _ = K*((y^12*y^2000*y^480)*(Real.exp (-y/2)*Real.exp (y/4))) := by
          dsimp only [K]; ring
        _ = _ := by
          dsimp only [g]
          rw [← pow_add,← pow_add,← Real.exp_add,show -y/2+y/4 = -(1/4:ℝ)*y by ring]
    _ ≤ 1 := (hZ y (hzZ.trans (hFast n))).le

end ChaplyginBlowup.Acoustic
