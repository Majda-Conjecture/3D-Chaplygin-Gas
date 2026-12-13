import ChaplyginBlowup.OuterPhysicalCurlTail

/-! Uniform retention of the first packet and every later packet, using
one Mach threshold and the original polynomial seed amplitude. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Acoustic

private theorem eventually_outer_peak_ratios (K : ℝ) :
    ∀ᶠ z : ℝ in atTop, 2 ≤ z ∧ ∀ n, 20 ≤ outerShearSize z (n+1) ∧
      8*K*outerShearSize z n ≤ outerShearSize z (n+1) := by
  have hSeed := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4000).const_mul (8*K)
  have hLarge := Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (max 20 (8*K)))
  filter_upwards [eventually_ge_atTop (2:ℝ),hLarge,
    hSeed.eventually (Iio_mem_nhds (show (8*K)*0 < 1 by simp))] with z hz hExp hSeed
  have hScale (n : ℕ) : z ≤ outerFastScale z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hs := (one_le_two.trans hz).trans ih
      exact ih.trans (by change outerFastScale z n ≤ (outerFastScale z n)^2
                         nlinarith only [mul_le_mul_of_nonneg_right hs (zero_le_one.trans hs)])
  refine ⟨hz,fun n => ⟨((le_max_left _ _).trans hExp).trans (Real.exp_le_exp.mpr (hScale n)),?_⟩⟩
  cases n with
  | zero =>
    change 8*K*(z^4)^1000 ≤ Real.exp z
    rw [← pow_mul]
    have h : (8*K*z^4000)/Real.exp z < 1 := by
      simpa only [Real.exp_neg,div_eq_mul_inv,mul_assoc] using hSeed
    exact (div_lt_one (Real.exp_pos _)).mp h |>.le
  | succ n =>
    let s := outerFastScale z n
    have hs : 2 ≤ s := hz.trans (hScale n)
    have hK : 8*K ≤ Real.exp s := ((le_max_right _ _).trans hExp).trans (Real.exp_le_exp.mpr (hScale n))
    calc
      8*K*Real.exp s ≤ Real.exp s*Real.exp s := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
      _ ≤ Real.exp (s^2) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (zero_le_two.trans hs)]

/-- The same limit retains all old-window curls up to a total change of
at most μ², including at time zero. At each physical target the actual
central gradient decomposition yields the lower bound μ A_j / 4. -/
theorem eventually_outerHistory_retains_every_peak {D : ℝ} (hD : 0 < D) (K : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {T : ℝ} (L : ∀ n, ExactOuterLayer μ z n) (q : ℕ → ℕ) (cost : ℕ → ℝ),
      Monotone q → Tendsto q atTop atTop → 3 ≤ q 0 →
      (∀ n, ExactOuterLayerUpdate (q n) K (cost n) (L n) (L (n+1))) →
      (∀ n, T < (L n).target+6*outerSlowWidth z n/μ) →
      Monotone (fun n => (L n).target) → (∀ n, (L n).target ∈ Ico 0 T) →
      Tendsto (fun n => (L n).target) atTop (𝓝 T) →
      ∀ w : Flow, (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (L n).flow.v t x) atTop (𝓝 (w.v t x))) →
      (∀ n t, t ∈ Icc 0 (L n).target → ∀ x,
        ‖curl (w.v t) x-curl ((L n).flow.v t) x‖ ≤ μ^2) ∧
      ∀ n, μ*outerShearSize z (n+1)/4 ≤ ‖curl (w.v (L (n+1)).target) 0‖ := by
  obtain ⟨C,hC,tail⟩ := exists_outerHistory_curl_tail_constant
  have hX := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have hZ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hX
  have hSmall : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Filter.mem_of_superset (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)) Set.Iio_subset_Iic_self)
  filter_upwards [hX.eventually (eventually_outerLayerFrequency_initial_budget D (inv_pos.mpr hC)),
    hZ.eventually (eventually_outer_peak_ratios K),self_mem_nhdsWithin,hSmall] with μ hSum hScale hμ hμ₁
  intro z T L q cost hq hTop hThree step hS hMono hWindow hT w hW
  have hμ₀ : 0 < μ := hμ
  have hp : (μ^(-1/D))^(-D) = μ := by
    rw [← Real.rpow_mul hμ₀.le,show -1/D*(-D) = 1 by field_simp [hD.ne'],Real.rpow_one]
  rw [hp] at hSum
  have hOld (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (L n).target) (x : Space) :
      ‖curl (w.v t) x-curl ((L n).flow.v t) x‖ ≤ μ^2 := by
    have hTerm := hSum.1.le_tsum n (fun _ _ => inv_nonneg.mpr (Real.exp_pos _).le)
    have hBudget : C*(outerLayerFrequency z n)⁻¹ < μ^2 := by
      have h := mul_lt_mul_of_pos_left (hTerm.trans_lt hSum.2) hC
      simpa only [← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] using h
    exact (tail hScale.1 L q cost hq hTop hThree step hS hMono hWindow hT w hW n t ht x).trans hBudget.le
  refine ⟨hOld,?_⟩
  intro n
  let L' := L (n+1)
  obtain ⟨E,hB,hE,hShear⟩ := (step n).peak
  have hF : 1 ≤ outerLayerFrequency z n := by
    have hs : 0 ≤ outerFastScale z n := by cases n with
      | zero => exact zero_le_two.trans hScale.1
      | succ n => exact sq_nonneg _
    exact Real.one_le_exp_iff.mpr (Real.rpow_nonneg hs _)
  have hErr := hE.trans (Real.rpow_le_one_of_one_le_of_nonpos hF (by norm_num))
  change ‖L'.parentGradient‖ ≤ K*outerShearSize z n at hB
  have hLarge : 20 ≤ outerShearSize z (n+1) ∧ 8*K*outerShearSize z n ≤ outerShearSize z (n+1) := hScale.2 n
  have hAbs : outerShearSize z (n+1)/4+μ ≤ outerShearSize z (n+1)-4*‖L'.parentGradient‖-4*‖E‖ := by
    linarith only [hB,hErr,hLarge.1,hLarge.2,hμ₁]
  have hStage := outer_curl_lowerBound_of_rankOne hμ₀.le (le_trans (by norm_num : (0:ℝ) ≤ 20) hLarge.1)
    L'.normal L'.amplitudeDirection L'.normalUnit L'.amplitudeUnit L'.perpendicular L'.parentGradient E hShear
  have hLoss := hOld (n+1) L'.target ⟨(hWindow _).1,le_rfl⟩ 0
  have hReverse := norm_sub_norm_le (curl (L'.flow.v L'.target) 0) (curl (w.v L'.target) 0)
  rw [norm_sub_rev] at hReverse
  change μ*(outerShearSize z (n+1)-4*‖L'.parentGradient‖-4*‖E‖) ≤ ‖curl (L'.flow.v L'.target) 0‖ at hStage
  change ‖curl (w.v L'.target) 0-curl (L'.flow.v L'.target) 0‖ ≤ μ^2 at hLoss
  change μ*outerShearSize z (n+1)/4 ≤ ‖curl (w.v L'.target) 0‖
  linarith only [mul_le_mul_of_nonneg_left hAbs hμ₀.le,hStage,hLoss,hReverse]

end ChaplyginBlowup.Acoustic
