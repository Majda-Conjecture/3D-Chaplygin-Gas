import ChaplyginBlowup.OuterHistoryBounds
import ChaplyginBlowup.OuterPacketQuarterFrequencyBudget
import ChaplyginBlowup.OuterMachDerivativeSchedule

/-! The finite-stage cost and increasing derivative schedule use the same
actual layer frequency. The manuscript scale is y = u^2. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ChaplyginBlowup.Acoustic

/-- One threshold pays the manuscript's `y^(5/8)` finite-stage cost at
every actual outer frequency, where `u = sqrt y`. -/
theorem exists_outer_stage_quarter_frequency_budget (C η : ℝ) (hη : 0 < η) :
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ z ≥ z₀, ∀ n : ℕ,
      let u := outerFastScale z n
      let freq := outerLayerFrequency z n
      let Y := Real.exp (u^(3/2:ℝ)/4)
      1 ≤ u ∧ 1 ≤ Y ∧ Y^4 = freq ∧
        C*u^(5/4:ℝ) ≤ Real.log freq/4 ∧ Real.exp (C*u^(5/4:ℝ)) ≤ Y ∧
        12/freq ≤ η ∧ 8/Y ≤ η := by
  obtain ⟨y₀,hY₀⟩ := eventually_atTop.1
    ((eventually_outerHistory_exponents (d := 1) zero_lt_one C).mono fun _ h => h.1)
  obtain ⟨z₁,hz₁,budget⟩ := Seed.exists_outer_packet_quarter_frequency_budget 0 η hη
  refine ⟨max z₁ y₀,hz₁.trans (le_max_left _ _),?_⟩
  intro z hz n u freq Y
  have hzOne : 1 ≤ z := one_le_two.trans (hz₁.trans ((le_max_left _ _).trans hz))
  have hScale (j : ℕ) : z ≤ outerFastScale z j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      exact ih.trans (by
        change outerFastScale z j ≤ (outerFastScale z j)^2
        simpa only [pow_one] using pow_le_pow_right₀ (hzOne.trans ih) (by decide : 1 ≤ 2))
  have hu : 1 ≤ u := hzOne.trans (hScale n)
  have hSquare : u ≤ u^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1 ≤ 2)
  have hRaw := hY₀ (u^2) (((le_max_right _ _).trans hz).trans ((hScale n).trans hSquare))
  have powers (r : ℝ) : (u^2)^r = u^(2*r) := by
    rw [← Real.rpow_natCast u 2,← Real.rpow_mul (zero_le_one.trans hu)]
    norm_num
  norm_num only [powers] at hRaw
  have easy := budget z ((le_max_left _ _).trans hz) n
  exact ⟨hu,easy.1,easy.2.1,
    by simpa only [freq,outerLayerFrequency,Real.log_exp] using hRaw,
    Real.exp_le_exp.mpr hRaw,easy.2.2.2.1,easy.2.2.2.2⟩

/-- The literal maximal-order schedule is unbounded and its admitted
profile cost fits at the same frequency at every layer. -/
theorem exists_outer_scheduled_profile_frequency_budget
    (C η : ℝ) (hη : 0 < η) (q₀ : ℕ)
    (L : ℕ → ℝ) (hL : ∀ q : ℕ, (q:ℝ) ≤ L q) :
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ z ≥ z₀,
      let q := outerManuscriptDerivativeOrder z q₀ L
      Monotone q ∧ Tendsto q atTop atTop ∧ ∀ n,
        let u := outerFastScale z n
        let freq := outerLayerFrequency z n
        let Y := Real.exp (u^(3/2:ℝ)/4)
        (q₀ ≤ q n ∧ L (q n) ≤ Real.sqrt (Real.sqrt u) ∧
          ∀ r, q₀ ≤ r → L r ≤ Real.sqrt (Real.sqrt u) → r ≤ q n) ∧
        1 ≤ Y ∧ Y^4 = freq ∧ 12/freq ≤ η ∧ 8/Y ≤ η ∧
        ∀ {Ξ : ℝ}, 0 ≤ Ξ → Ξ ≤ C*u →
          L (q n)*Ξ ≤ Real.log freq/4 ∧ Real.exp (L (q n)*Ξ) ≤ Y := by
  obtain ⟨z₁,hz₁,budget⟩ := exists_outer_stage_quarter_frequency_budget C η hη
  obtain ⟨z₂,hz₂⟩ := eventually_atTop.1
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).eventually (eventually_ge_atTop (L q₀)))
  refine ⟨max z₁ z₂,hz₁.trans (le_max_left _ _),?_⟩
  intro z hz q
  have orders := outerManuscriptDerivativeOrder_spec
    (hz₁.trans ((le_max_left _ _).trans hz)) q₀ L hL (hz₂ z ((le_max_right _ _).trans hz))
  refine ⟨orders.1,orders.2.1,?_⟩
  intro n u freq Y
  obtain ⟨hu,hY,scale,pay,expPay,massGate,remainderGate⟩ := budget z ((le_max_left _ _).trans hz) n
  refine ⟨orders.2.2 n,hY,scale,massGate,remainderGate,?_⟩
  intro Ξ hΞ hΞU
  have root : Real.sqrt (Real.sqrt u) = u^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (zero_le_one.trans hu)]
    norm_num [u]
  have paid : L (q n)*Ξ ≤ C*u^(5/4:ℝ) := calc
    _ ≤ Real.sqrt (Real.sqrt u)*(C*u) :=
      mul_le_mul (orders.2.2 n).2.1 hΞU hΞ (Real.sqrt_nonneg _)
    _ = C*(u^(1/4:ℝ)*u) := by rw [root]; ring
    _ = C*u^(5/4:ℝ) := by
      rw [← Real.rpow_add_one (show u ≠ 0 from (zero_lt_one.trans_le hu).ne')]
      norm_num
  exact ⟨paid.trans pay,(Real.exp_le_exp.mpr paid).trans expPay⟩

end ChaplyginBlowup.Acoustic
