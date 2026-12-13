import ChaplyginBlowup.ActualTerminalCoefficientAtThePrescribedFrequency
import ChaplyginBlowup.FormationWordsAtSharedTerminalCoefficient

/-! The actual first packet selects its primitive cost at the prescribed order
and its geometric coefficient at the finite cutoff before choosing Mach.
We include their product in the finite stage cost. The suffix estimates use
the same prescription, frequency and completed prefix at each layer. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem exists_common_schedule_for_measured_finite_profile_words
    {D initial spatialShift Cshift δ : ℝ} (hD : 0 < D) (hShift : 0 ≤ spatialShift)
    (hTerminal : 1 ≤ Cshift) (hδ : 0 < δ) (degree q₀ : ℕ)
    (base N : ℕ → ℕ) (C Cmajor : ℕ → ℝ) (Cprofile packet stage : ℕ → ℕ → ℝ)
    (hC : ∀ p, 0 ≤ C p) (hMajor : ∀ p, 1 ≤ Cmajor p)
    {First : ℕ → ℝ → Prop} {Next : ℕ → ℕ → ℝ → Prop}
    (first : ∀ p, q₀ ≤ p → ∀ᶠ μ : ℝ in 𝓝[>] 0, First p μ)
    (next : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ v : ℝ in atTop, Next p q v) :
    let r := fun p => outerPacketProfileReadoutOrder (base p) p (N p) spatialShift
    let form := fun p => outerProfileFormExponent (r p) (N p) spatialShift
      (finiteProfileTerminalLevel Cshift (Cmajor p) (N p) degree) 1
    ∃ Lpkt : ℕ → ℝ, (∀ p, max 1 (packet (N p) p) ≤ Lpkt p) ∧
      let L := outerManuscriptFiniteOrderCost q₀ C Lpkt form r
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let z := (μ^(-1/D))^(1/4:ℝ)
        let q := outerManuscriptDerivativeOrder z q₀ L
        2 ≤ z ∧ initial ≤ z ∧ Monotone q ∧ Tendsto q atTop atTop ∧ First (q 0) μ ∧
        ∀ j, let p := q j
          let u := outerFastScale z j
          let freq := outerLayerFrequency z j
          Next p (q (j+1)) u ∧ base p ≤ r p ∧
          (p:ℝ)+spatialShift*((N p:ℝ)+1) ≤ (r p:ℝ) ∧
          stage p (N p) ≤ L p ∧ L p ≤ Real.sqrt (Real.sqrt u) ∧
          ∀ k ≤ r p, let terminal := finiteProfileTerminalCoefficient Cshift (Cmajor p) (N p) degree k
            terminal * max 1 (Cprofile p (N p)) ≤ L p ∧
            ∀ Ξ : ℝ, 0 ≤ Ξ → Ξ ≤ Cprofile p (N p)*u →
              terminal*Ξ ≤ δ*Real.log freq ∧ Real.exp (terminal*Ξ) ≤ freq^δ ∧
              ∀ {T a R Cminor ΞA : ℝ} {X normal : SpaceTime → Space} {K : Set Space}
                {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
                {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
                (P : ClosedSoundProfilePrefix T a R (N p) (N p) X normal K old φ amp lead),
                2 ≤ N p → 1 ≤ Cminor → Cminor ≤ Cmajor p → 1 ≤ Ξ → ΞA ≤ Ξ →
                let M := finiteSoundProfileLevelMajorant Cminor (N p) degree (N p-2)
                P.CommonCostBound (M*Ξ) (M*ΞA) →
                ∀ (t : Icc (0:ℝ) T) {i m : ℕ}, i ≤ 3 → m+i ≤ k →
                  P.retainedWordNormSum t i m ≤ freq^δ := by
  intro r form
  let scale (p n : ℕ) := max 1 (Cprofile p n)
  let fullStage (p n : ℕ) := max (stage p n) (form p*scale p n)
  have formOne (p : ℕ) : 1 ≤ form p := le_max_left _ _
  obtain ⟨Lpkt,originalPacket,above,stagePaid,scheduled⟩ :=
    exists_common_order_schedule_for_first_and_positive_packets (initial := initial)
      hD q₀ C (fun p => packet (N p) p) form r N
      (fun p => finiteProfileTerminalLevel Cshift (Cmajor p) (N p) degree)
      (fun p n _ => fullStage p n) hC (fun p => zero_le_one.trans (formOne p)) first next
  refine ⟨Lpkt,originalPacket,?_⟩
  intro L
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD))
  have enough := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp grow)).eventually
    (eventually_ge_atTop (((0:ℝ)+1)*1/δ))
  filter_upwards [scheduled,enough] with μ chosen initialCap
  intro z q
  obtain ⟨start,large,firstCap,_,_,_,seed,nextSteps⟩ := chosen
  obtain ⟨mono,unbounded,orderSpec⟩ := outerManuscriptDerivativeOrder_spec large q₀ L above firstCap
  refine ⟨large,start,mono,unbounded,seed,?_⟩
  intro j p u freq
  obtain ⟨eligible,cap,_⟩ := orderSpec j
  have readout := outerPacketProfileReadoutOrder_spec (base p) p (N p) hShift
  have stageBound : fullStage p (N p) ≤ L p := stagePaid p eligible
  have oldStage : stage p (N p) ≤ L p := (le_max_left _ _).trans stageBound
  have formed : form p*scale p (N p) ≤ L p := (le_max_right _ _).trans stageBound
  refine ⟨nextSteps j,readout.1,readout.2.2,oldStage,cap,?_⟩
  intro k hk terminal
  have coefficient : terminal ≤ form p :=
    (outerProfileFormExponent_pays_finiteProfileTerminalCoefficient hTerminal (hMajor p) hShift
      (N p) degree (r p) hk).2
  have scaleNonneg : 0 ≤ scale p (N p) := zero_le_one.trans (le_max_left _ _)
  have paid : terminal*scale p (N p) ≤ L p :=
    (mul_le_mul_of_nonneg_right coefficient scaleNonneg).trans formed
  refine ⟨paid,?_⟩
  intro Ξ hΞ measured
  have hu : 0 ≤ u := by
    change 0 ≤ outerFastScale z j
    cases j with
    | zero => exact zero_le_two.trans large
    | succ i => exact sq_nonneg _
  have Mpos := zero_le_one.trans (one_le_finiteSoundProfileLevelMajorant (hMajor p) (N p) degree (N p-2))
  have hLog : 0 ≤ Real.log (k.factorial:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k))
  have hterm : 0 ≤ terminal := by
    dsimp only [terminal,finiteProfileTerminalCoefficient]
    positivity [zero_le_one.trans hTerminal,Mpos,hLog]
  have geometric : u ≤ (1:ℝ)*(u^2)^(1/2:ℝ) := by
    rw [one_mul,← Real.sqrt_eq_rpow,Real.sqrt_sq hu]
  have payment := outer_actual_frequency_pays_finite_costs (n := j) (Cj := 1) (D := 0)
    (one_le_two.trans large) ((mul_nonneg hterm scaleNonneg).trans paid) hu le_rfl le_rfl zero_le_one hδ
    initialCap cap (by simp only [Real.log_one,zero_mul,le_refl]) geometric
  have combined : terminal*Ξ ≤ L p*u := calc
    _ ≤ terminal*(scale p (N p)*u) := mul_le_mul_of_nonneg_left
      (measured.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hu)) hterm
    _ = (terminal*scale p (N p))*u := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right paid hu
  have exponential : Real.exp (terminal*Ξ) ≤ freq^δ := (Real.exp_le_exp.mpr combined).trans payment.2
  have expForm : freq^δ = Real.exp (δ*Real.log freq) := by
    rw [Real.rpow_def_of_pos (show 0 < freq from Real.exp_pos _),mul_comm]
  refine ⟨Real.exp_le_exp.mp (exponential.trans_eq expForm),exponential,?_⟩
  intro T a R Cminor ΞA X normal K old φ amp lead P truncated minor common normalized smaller M cost t i m grade width
  exact (P.retained_word_sum_at_shared_terminal_coefficient (degree := degree) (k := k)
    truncated hTerminal minor common normalized smaller cost t grade width).trans exponential

end ChaplyginBlowup.Seed
