import ChaplyginBlowup.OuterAdjacentOrderForFiniteConstruction

/-! One choice of the manuscript cost and Mach threshold pays the first
comparison and preserves the admissibility of every adjacent positive pair. -/

noncomputable section

open Filter Set
open scoped Topology

namespace ChaplyginBlowup.Seed

/-- Use the fixed Mach exponent of the seed. The first packet is read at the
actual first order of the same schedule used for all positive packets. Its
fixed-order thresholds may depend on the order. -/
theorem exists_common_order_schedule_for_first_and_positive_packets
    {D initial : ℝ} (hD : 0 < D) (q₀ : ℕ)
    (Cq originalCost Lform : ℕ → ℝ) (r N : ℕ → ℕ) (Cprofile : ℕ → ℝ)
    (stage : ℕ → ℕ → ℝ → ℝ) (hCq : ∀ q, 0 ≤ Cq q) (hForm : ∀ q, 0 ≤ Lform q)
    {First : ℕ → ℝ → Prop} {Next : ℕ → ℕ → ℝ → Prop}
    (first : ∀ p, q₀ ≤ p → ∀ᶠ μ : ℝ in 𝓝[>] 0, First p μ)
    (next : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ v : ℝ in atTop, Next p q v) :
    ∃ Lpkt : ℕ → ℝ, (∀ q, max 1 (originalCost q) ≤ Lpkt q) ∧
      let L := outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r
      (∀ q : ℕ, (q:ℝ) ≤ L q) ∧
      (∀ q, q₀ ≤ q → stage q (N q) (Cprofile q) ≤ L q) ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let z := (μ^(-1/D))^(1/4:ℝ)
        let q := outerManuscriptDerivativeOrder z q₀ L
        initial ≤ z ∧ 2 ≤ z ∧ L q₀ ≤ Real.sqrt (Real.sqrt z) ∧
          q₀ ≤ q 0 ∧ stage (q 0) (N (q 0)) (Cprofile (q 0)) ≤ L (q 0) ∧
          L (q 0) ≤ Real.sqrt (Real.sqrt z) ∧ First (q 0) μ ∧
          ∀ j, Next (q j) (q (j+1)) (outerFastScale z j) := by
  let packetCost (p : ℕ) := max (originalCost p) (stage p (N p) (Cprofile p))
  let mach (v : ℝ) := v^(-(4*D))
  have machLimit : Tendsto mach atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_rpow_neg_atTop (mul_pos (by norm_num : (0:ℝ) < 4) hD),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    exact Real.rpow_pos_of_pos hv _
  obtain ⟨Lpkt,cover,orders,admitted⟩ :=
    exists_outer_admissibility_including_initial_order (initial := initial) hD q₀
      Cq packetCost Lform r hCq hForm (Base := fun p v => First p (mach v))
      (fun p hp => machLimit.eventually (first p hp)) next
  let L := outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r
  have paid (q : ℕ) (hq : q₀ ≤ q) : stage q (N q) (Cprofile q) ≤ L q := by
    have packet := (le_max_right (originalCost q) (stage q (N q) (Cprofile q))).trans
      ((le_max_right 1 (packetCost q)).trans (cover q))
    have term := le_outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r hq (le_max_right q₀ q)
    have newton := mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (add_nonneg zero_le_one (hCq q))
    have shifted := mul_nonneg (add_nonneg zero_le_one (hForm q))
      (pow_nonneg (add_nonneg (Nat.cast_nonneg (r q)) zero_le_one) 16)
    dsimp only [L]
    linarith only [term,packet,newton,shifted,Nat.cast_nonneg (α := ℝ) q,Nat.cast_nonneg (α := ℝ) (r q)]
  refine ⟨Lpkt,fun q => (max_le_max_left 1 (le_max_left _ _)).trans (cover q),orders,paid,?_⟩
  filter_upwards [admitted,self_mem_nhdsWithin] with μ atMach pos
  intro z q
  have hμ : 0 < μ := pos
  obtain ⟨hi,hz,start,chosen,later⟩ := atMach
  have firstOrder := (outerManuscriptDerivativeOrder_spec hz q₀ L orders start).2.2 0
  have canonicalMach : mach z = μ := calc
    _ = (μ^(-1/D))^((1/4:ℝ)*(-(4*D))) :=
      (Real.rpow_mul (Real.rpow_nonneg hμ.le (-1/D)) (1/4:ℝ) (-(4*D))).symm
    _ = μ^((-1/D)*((1/4:ℝ)*(-(4*D)))) :=
      (Real.rpow_mul hμ.le (-1/D) ((1/4:ℝ)*(-(4*D)))).symm
    _ = μ := by rw [show (-1/D)*((1/4:ℝ)*(-(4*D))) = 1 by field_simp [hD.ne'] <;> ring,Real.rpow_one]
  change First (q 0) (mach z) at chosen
  rw [canonicalMach] at chosen
  exact ⟨hi,hz,start,firstOrder.1,paid _ firstOrder.1,firstOrder.2.1,chosen,later⟩

end ChaplyginBlowup.Seed
