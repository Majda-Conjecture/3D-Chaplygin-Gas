import ChaplyginBlowup.OuterScheduleWithFixedProfileReadout
import ChaplyginBlowup.SoundProfileFixedOrderTerminalBudget

/-! Identify the scheduling exponent with the proved coefficient of
the actual finite state and its normalized residual. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

/-- The multiplier of the background logarithmic size in the actual
state and residual estimate. The finite profile sums are already
included in the terminal loss. -/
def finiteProfileTerminalLevel (Cshift Cmajor : ℝ) (N degree : ℕ) : ℝ :=
  Cshift*(1020+3*((N:ℝ)+1))*finiteSoundProfileLevelMajorant Cmajor N degree (N-2)

theorem finiteProfileTerminalCoefficient_eq_fixedProfileReadoutExponent
    (Cshift Cmajor : ℝ) (N degree k : ℕ) :
    finiteProfileTerminalCoefficient Cshift Cmajor N degree k =
      fixedProfileReadoutExponent k (finiteProfileTerminalLevel Cshift Cmajor N degree) 1 := by
  simp only [finiteProfileTerminalCoefficient, fixedProfileReadoutExponent, finiteProfileTerminalLevel,
    max_self, Real.log_one, add_zero]

/-- Enlarging the primitive majorant to cover both the seed packet and
the positive packets preserves the proven terminal coefficient bound. -/
theorem finiteProfileTerminalCoefficient_mono_majorant
    {Cshift Cmajor Cmajor' : ℝ} (hShift : 0 ≤ Cshift) (hMajor : 1 ≤ Cmajor)
    (h : Cmajor ≤ Cmajor') (N degree k : ℕ) :
    finiteProfileTerminalCoefficient Cshift Cmajor N degree k ≤
      finiteProfileTerminalCoefficient Cshift Cmajor' N degree k := by
  have hMajor' : 1 ≤ Cmajor' := hMajor.trans h
  have hInduction (j : ℕ) : finiteSoundProfileLevelMajorant Cmajor N degree j ≤
      finiteSoundProfileLevelMajorant Cmajor' N degree j := by
    induction j with
    | zero =>
        exact mul_le_mul_of_nonneg_right h (by positivity)
    | succ j ih =>
        have hOld := one_le_finiteSoundProfileLevelMajorant hMajor N degree j
        have hNew := one_le_finiteSoundProfileLevelMajorant hMajor' N degree j
        change Cmajor*((N:ℝ)+(j:ℝ)+3)^degree*(1+finiteSoundProfileLevelMajorant Cmajor N degree j)^degree ≤
          Cmajor'*((N:ℝ)+(j:ℝ)+3)^degree*(1+finiteSoundProfileLevelMajorant Cmajor' N degree j)^degree
        exact mul_le_mul (mul_le_mul_of_nonneg_right h (by positivity))
          (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ih) _)
          (by positivity) (by positivity)
  unfold finiteProfileTerminalCoefficient
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hInduction (N-2))
    (by positivity)) (by positivity)) le_rfl

/-- The scheduled formation term pays the fixed readout of the actual
finite state and residual up to the shifted order, and also pays the
all-order exponent of the same completed finite induction. -/
theorem outerProfileFormExponent_pays_finiteProfileTerminalCoefficient
    {Cshift Cmajor shift : ℝ} (hShift : 1 ≤ Cshift) (hMajor : 1 ≤ Cmajor)
    (hDerivative : 0 ≤ shift) (N degree r : ℕ) {k : ℕ} (hk : k ≤ r) :
    let level := finiteProfileTerminalLevel Cshift Cmajor N degree
    let formation := outerProfileFormExponent r N shift level 1
    finiteSoundProfileLevelMajorant Cmajor N degree (N-2) ≤ formation ∧
      finiteProfileTerminalCoefficient Cshift Cmajor N degree k ≤ formation := by
  intro level formation
  let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
  have hM : 1 ≤ M := one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2)
  have hCoefficient : 1 ≤ Cshift*(1020+3*((N:ℝ)+1)) := by
    have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
    exact one_le_mul_of_one_le_of_one_le hShift (by linarith only [hN])
  have hLevel : M ≤ level := le_mul_of_one_le_left (zero_le_one.trans hM) hCoefficient
  have hNonneg : 0 ≤ level := (zero_le_one.trans hM).trans hLevel
  let k' := outerPacketProfileReadoutOrder 0 r N shift
  have order : k ≤ k' := hk.trans (outerPacketProfileReadoutOrder_spec 0 r N hDerivative).2.1
  have orderReal : (k:ℝ) ≤ k' := Nat.cast_le.mpr order
  have hLengths : 1+(k:ℝ)+(k:ℝ)^16 ≤ 1+(k':ℝ)+(k':ℝ)^16 :=
    add_le_add (add_le_add le_rfl orderReal) (pow_le_pow_left₀ (Nat.cast_nonneg k) orderReal _)
  have hFactorials : Real.log (k.factorial:ℝ) ≤ Real.log (k'.factorial:ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.factorial_pos k) (Nat.cast_le.mpr (Nat.factorial_le order))
  have hReadout : fixedProfileReadoutExponent k level 1 ≤ fixedProfileReadoutExponent k' level 1 :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hLengths hNonneg)
      (mul_le_mul_of_nonneg_left hFactorials zero_le_two)) le_rfl
  refine ⟨hLevel.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  rw [finiteProfileTerminalCoefficient_eq_fixedProfileReadoutExponent]
  exact hReadout.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Use the exact terminal coefficient in the common Mach schedule.
The actual first and adjacent successor estimates enter through their
eventual prerequisites at the selected truncations. -/
theorem exists_common_schedule_with_actual_terminal_profile_cost
    {D initial shift Cshift Cmajor : ℝ} (hD : 0 < D) (hShift : 0 ≤ shift)
    (hTerminalShift : 1 ≤ Cshift) (hMajor : 1 ≤ Cmajor) (degree q₀ : ℕ)
    (base N : ℕ → ℕ) (C : ℕ → ℝ) (packet stage : ℕ → ℕ → ℝ) (hC : ∀ p, 0 ≤ C p)
    {First : ℕ → ℝ → Prop} {Next : ℕ → ℕ → ℝ → Prop}
    (first : ∀ p, q₀ ≤ p → ∀ᶠ μ : ℝ in 𝓝[>] 0, First p μ)
    (next : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ v : ℝ in atTop, Next p q v) :
    let r := fun p => outerPacketProfileReadoutOrder (base p) p (N p) shift
    let form := fun p => outerProfileFormExponent (r p) (N p) shift
      (finiteProfileTerminalLevel Cshift Cmajor (N p) degree) 1
    ∃ Lpkt : ℕ → ℝ, (∀ p, max 1 (packet (N p) p) ≤ Lpkt p) ∧
      let L := outerManuscriptFiniteOrderCost q₀ C Lpkt form r
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let z := (μ^(-1/D))^(1/4:ℝ)
        let q := outerManuscriptDerivativeOrder z q₀ L
        initial ≤ z ∧ Monotone q ∧ Tendsto q atTop atTop ∧ First (q 0) μ ∧
          ∀ j, let p := q j
            Next p (q (j+1)) (outerFastScale z j) ∧
            base p ≤ r p ∧ (p:ℝ)+shift*((N p:ℝ)+1) ≤ (r p:ℝ) ∧
            stage p (N p) ≤ L p ∧ L p ≤ Real.sqrt (Real.sqrt (outerFastScale z j)) ∧
            ∀ k ≤ r p, finiteProfileTerminalCoefficient Cshift Cmajor (N p) degree k ≤ L p := by
  intro r form
  let level (n : ℕ) := finiteProfileTerminalLevel Cshift Cmajor n degree
  have nonnegative (n : ℕ) : 0 ≤ level n := by
    dsimp only [level, finiteProfileTerminalLevel]
    positivity [zero_le_one.trans hTerminalShift,
      zero_le_one.trans (one_le_finiteSoundProfileLevelMajorant hMajor n degree (n-2))]
  obtain ⟨Lpkt,cover,scheduled⟩ := exists_common_schedule_with_fixed_profile_readout
    (initial := initial) hD hShift q₀ base N C level packet stage (fun _ _ => 1) hC nonnegative first next
  refine ⟨Lpkt,cover,?_⟩
  intro L
  filter_upwards [scheduled] with μ hScheduled
  intro z q
  obtain ⟨hInitial,hMono,hTendsto,hFirst,hNext⟩ := hScheduled
  refine ⟨hInitial,hMono,hTendsto,hFirst,?_⟩
  intro j p
  obtain ⟨hStep,hBase,hOrder,hStage,hCharge,hCap,_⟩ := hNext j
  refine ⟨hStep,hBase,hOrder,hStage,hCap,?_⟩
  intro k hk
  have hForm : 0 ≤ form p := zero_le_one.trans (le_max_left _ _)
  have hCost : form p ≤ (1+form p)*((r p:ℝ)+1)^16 :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (add_nonneg zero_le_one hForm)
        (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg (r p)))))
  exact (outerProfileFormExponent_pays_finiteProfileTerminalCoefficient hTerminalShift hMajor hShift
    (N p) degree (r p) hk).2.trans (hCost.trans hCharge)

end ChaplyginBlowup.Seed
