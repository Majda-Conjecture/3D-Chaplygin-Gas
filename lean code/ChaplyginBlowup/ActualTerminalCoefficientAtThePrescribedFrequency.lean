import ChaplyginBlowup.OuterActualTerminalProfileCost
import ChaplyginBlowup.OuterStageBudgetFromFrozenScales

/-! The finite state's and normalized residual's terminal coefficient is paid
at the actual frequency on the selected history. The same Mach cutoff works
at every layer and for all derivative orders up to its physical readout. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The closed phase-graph derivative exponent uses the same terminal coefficient
as the finite state once the fixed graph multiplier dominates its numerical shift. -/
theorem graph_derivative_cost_le_terminal {shift Cmajor : ℝ}
    (hShift : (2 : ℝ)^30*67 ≤ shift) (hMajor : 1 ≤ Cmajor) (N degree k : ℕ) :
    (2 : ℝ)^30*67*finiteSoundProfileLevelMajorant Cmajor N degree (N-2) ≤
      finiteProfileTerminalCoefficient shift Cmajor N degree k := by
  let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
  have Mpos : 0 ≤ M := zero_le_one.trans (one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2))
  have shiftPos : 0 ≤ shift := (show (0 : ℝ) ≤ 2^30*67 by norm_num).trans hShift
  have factors : 1 ≤ 1020+3*((N : ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have order : 1 ≤ 1+(k : ℝ)+(k : ℝ)^16 :=
    (le_add_of_nonneg_right (Nat.cast_nonneg k)).trans (le_add_of_nonneg_right (pow_nonneg (Nat.cast_nonneg k) 16))
  have fact : 0 ≤ 2*Real.log (k.factorial : ℝ) := mul_nonneg zero_le_two
    (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)))
  let A := shift*(1020+3*((N : ℝ)+1))
  have scale : shift ≤ A := le_mul_of_one_le_right shiftPos factors
  exact ((mul_le_mul_of_nonneg_right (hShift.trans scale) Mpos).trans
    (le_mul_of_one_le_right (mul_nonneg (shiftPos.trans scale) Mpos) order)).trans
    (le_add_of_nonneg_right fact)

/-- Given the seed and positive admissibility theorems, select the original
order function once. At every selected layer the fixed-order terminal exponent,
multiplied by its measured geometry, is at most δ times the logarithm of the
prescribed frequency. The relaxed-array bound is the one in Section 6.5. -/
theorem exists_common_schedule_paying_actual_terminal_at_frequency
    {D initial spatialShift Cshift Cmajor Cseed Cgeom δ : ℝ}
    (hD : 0 < D) (hShift : 0 ≤ spatialShift) (hTerminal : 1 ≤ Cshift) (hMajor : 1 ≤ Cmajor)
    (hSeed : 0 ≤ Cseed) (hGeom : 0 ≤ Cgeom) (hδ : 0 < δ) (degree q₀ : ℕ)
    (base N : ℕ → ℕ) (C : ℕ → ℝ) (packet stage : ℕ → ℕ → ℝ) (hC : ∀ p, 0 ≤ C p)
    {First : ℕ → ℝ → Prop} {Next : ℕ → ℕ → ℝ → Prop}
    (first : ∀ p, q₀ ≤ p → ∀ᶠ μ : ℝ in 𝓝[>] 0, First p μ)
    (next : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ v : ℝ in atTop, Next p q v) :
    let r := fun p => outerPacketProfileReadoutOrder (base p) p (N p) spatialShift
    let form := fun p => outerProfileFormExponent (r p) (N p) spatialShift
      (finiteProfileTerminalLevel Cshift Cmajor (N p) degree) 1
    ∃ Lpkt : ℕ → ℝ, (∀ p, max 1 (packet (N p) p) ≤ Lpkt p) ∧
      let L := outerManuscriptFiniteOrderCost q₀ C Lpkt form r
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let z := (μ^(-1/D))^(1/4 : ℝ)
        let q := outerManuscriptDerivativeOrder z q₀ L
        2 ≤ z ∧ initial ≤ z ∧ Monotone q ∧ Tendsto q atTop atTop ∧ First (q 0) μ ∧
        ∀ j, let p := q j
          let y := (outerFastScale z j)^2
          let freq := outerLayerFrequency z j
          Next p (q (j+1)) (outerFastScale z j) ∧ base p ≤ r p ∧
          (p : ℝ)+spatialShift*((N p : ℝ)+1) ≤ (r p : ℝ) ∧
          stage p (N p) ≤ L p ∧ L p ≤ Real.sqrt (Real.sqrt (outerFastScale z j)) ∧
          ∀ k ≤ r p, let terminal := finiteProfileTerminalCoefficient Cshift Cmajor (N p) degree k
            terminal ≤ L p ∧ ∀ Ξ : ℝ, 0 ≤ Ξ →
              Ξ ≤ Cgeom*(1+2*y^(7/16 : ℝ)+Cseed*Real.log (z^4)+16*y^(1/2 : ℝ)) →
              terminal*Ξ ≤ δ*Real.log freq ∧ Real.exp (terminal*Ξ) ≤ freq^δ := by
  intro r form
  obtain ⟨Lpkt, covers, schedule⟩ := exists_common_schedule_with_actual_terminal_profile_cost
    (initial := initial) hD hShift hTerminal hMajor degree q₀ base N C packet stage hC first next
  refine ⟨Lpkt, covers, ?_⟩
  intro L
  let geometry := Cgeom*(19+4*Cseed)
  have geomNonneg : 0 ≤ geometry := mul_nonneg hGeom (by linarith only [hSeed])
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD))
  have threshold := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp grows)).eventually
    (eventually_ge_atTop (((0:ℝ)+1)*geometry/δ))
  filter_upwards [schedule,grows.eventually (eventually_ge_atTop 2),threshold] with μ chosen large start
  intro z q
  obtain ⟨initialBound, mono, unbounded, seed, steps⟩ := chosen
  refine ⟨large, initialBound, mono, unbounded, seed, ?_⟩
  intro j p y freq
  obtain ⟨admissible, baseOrder, shiftOrder, stageBound, cap, terminals⟩ := steps j
  refine ⟨admissible, baseOrder, shiftOrder, stageBound, cap, ?_⟩
  intro k hk terminal
  have selected : terminal ≤ L p := terminals k hk
  refine ⟨selected, ?_⟩
  intro Ξ hΞ actual
  have relaxed : Ξ ≤ geometry*y^(1/2 : ℝ) := actual.trans
    ((mul_le_mul_of_nonneg_left (outer_seed_and_parent_array_cost (one_le_two.trans large) hSeed j) hGeom).trans_eq
      (mul_assoc _ _ _).symm)
  have Mpos := zero_le_one.trans (one_le_finiteSoundProfileLevelMajorant hMajor (N p) degree (N p-2))
  have hLog : 0 ≤ Real.log (k.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k))
  have pos : 0 ≤ terminal := by
    dsimp only [terminal, finiteProfileTerminalCoefficient]
    positivity [zero_le_one.trans hTerminal, Mpos, hLog]
  have payment := outer_actual_frequency_pays_finite_costs (n := j) (Cj := 1) (D := 0)
    (one_le_two.trans large) (pos.trans selected) hΞ le_rfl le_rfl geomNonneg hδ start cap
    (by simp only [Real.log_one,zero_mul,le_refl]) relaxed
  have low := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right selected hΞ)).trans payment.2
  have freqPos : 0 < freq := Real.exp_pos _
  have rhs : freq^δ = Real.exp (δ*Real.log freq) := by
    rw [Real.rpow_def_of_pos freqPos,mul_comm]
  exact ⟨Real.exp_le_exp.mp (low.trans_eq rhs),low⟩

end ChaplyginBlowup.Seed
