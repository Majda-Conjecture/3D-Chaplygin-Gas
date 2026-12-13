import ChaplyginBlowup.SeedPhysicalStepMixedGrades
import ChaplyginBlowup.SeedIncomingOnPhysicalMeanStep
import ChaplyginBlowup.SeedCompletedVelocityOnMeanStep
import ChaplyginBlowup.SeedSuccessorCompletedSound

/-! Advance the physical mixed bounds by one interior step of the finite
family. Its mean, transverse correction and next incoming primitive are
the ones selected by the original finite construction. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.advance_physical_step (b n q : ℕ) (hn : 2 ≤ n)
    {τ₀ speed A Q At Qt B R P r M Mt : ℝ}
    (ht : 0 < τ₀) (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ}, n+1 < N → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    PhysicalSeedStepBounds T X μ (b+1) q n W m V → PhysicalSeedStepBounds T X μ b p (n+1) W m V := by
  obtain ⟨cs,sound⟩ := successor_completed_sound b n q hn (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) (P := P) ht hB hR hr hM hMt
  obtain ⟨C,d,hC,mean⟩ := successor_mean_with_prefix b n q hn (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) (P := P) ht hB hR hr hM hMt
  obtain ⟨qκ,v,vel⟩ := completed_velocity_on_mean_step b (n+1) q d (by omega)
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) ht hC.le hB hR hP hr hM hMt
  obtain ⟨a,prim⟩ := incoming_on_physical_mean_step b (n+1) q qκ d (by omega)
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hC.le hB hR hP hr hM hMt
  let p := max q (max a (max v cs))
  have qle : q ≤ p := le_max_left _ _
  have ale : a ≤ p := (le_max_left _ _).trans (le_max_right q _)
  have vle : v ≤ p := ((le_max_left v cs).trans (le_max_right a _)).trans (le_max_right q _)
  have cle : cs ≤ p := ((le_max_right v cs).trans (le_max_right a _)).trans (le_max_right q _)
  refine ⟨p,?_⟩
  intro X hX τ μ hτ leτ hμ hu N hN w φ m a₀ P₂ V K hist T W start
  obtain ⟨old,L₀,κ₀,U₀,J₀,J₁,step,zero,prior,shape,grades,incoming⟩ := start
  let I := Icc (0:ℝ) T
  let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  have x₁ := one_le_two.trans hX
  have nextSound := sound X hX hτ leτ hμ hu hN.le hist old L₀ κ₀ U₀ step zero prior shape grades incoming
  have adv := mean X hX hτ leτ hμ hu hN hist old L₀ κ₀ U₀ step zero prior shape
    (fun k lo hi t i bi j l => (grades k lo hi t i bi j l).1)
    (fun t i hi j l => (incoming t i hi j l).1)
    (fun k lo hi t i bi l => (grades k lo hi t i bi 0 l).2.1)
    (fun k lo hi t i bi j l pos => by
      simpa only [if_neg (show i+j+l.length ≠ 0 by omega)] using (grades k lo hi t i bi j l).2.2)
  obtain ⟨before,F,L,κ,U,J,J',historyData,earlier,same,form,_,cJ,cJ',actual,sF,sL,src,_,kzero,eq,est⟩ := adv
  obtain ⟨ini,_,ini2,_,chain,early,smooth,off⟩ := historyData
  have g : IncomingProfileMixedGrades T X μ (b+1) q (before (n+1)) := by
    have vEq : EqOn (fun e => (U₀ e).fst) (fun e => (before (n+1) e).fst) Ω :=
      fun _ he => congrArg Prod.fst (same he)
    have cEq : EqOn (fun e => (U₀ e).snd) (fun e => (before (n+1) e).snd) Ω :=
      fun _ he => congrArg Prod.snd (same he)
    intro t i hi j l size
    rw [← profileMixedJet_congr_on_slab vEq t i j l,← profileMixedJet_congr_on_slab cEq t i j l]
    exact incoming t i hi j l
  have lower (k : ℕ) (hk : k ∈ Finset.Icc 1 (n+1-1)) : CompletedProfileMixedGrades T X μ b q (before k) := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    have upper : k ≤ n := by omega
    rw [earlier k lo upper]
    exact (grades k lo upper).mono x₁ hμ.le (Nat.le_succ b) le_rfl
  have velocity := vel X hX hτ leτ hμ hu hN.le hist ini2 chain early form cJ cJ' actual kzero
    (fun t ht x hx => (off t ht x hx).2) sF sL smooth eq src lower (g.mono x₁ hμ.le (Nat.le_succ b) le_rfl)
    (fun t => ⟨(est t).1,(est t).2.2.2.1,
      fun i hi hb => (est t).2.2.2.2.2.1 i hi (hb.trans (Nat.le_succ b)),
      fun i hi hb => (est t).2.2.2.2.2.2 i hi (hb.trans (Nat.le_succ b))⟩)
  have next := prim X hX hτ hμ hu hist before F L κ U actual cJ' sF sL smooth eq lower g
    (fun t i hi j l => (velocity t i hi j l).1)
    (fun t => ⟨(est t).1,(est t).2.2.2.1,(est t).2.2.2.2.1,
      fun i hi hb => (est t).2.2.2.2.2.1 i hi (hb.trans (Nat.le_succ b)),
      fun i hi hb => (est t).2.2.2.2.2.2 i hi (hb.trans (Nat.le_succ b))⟩)
  refine ⟨before,L,κ,U,J,J',actual,kzero,fun k lo hi => earlier k lo (by omega),form,?_,
    next.mono x₁ hμ.le le_rfl ale⟩
  intro k lo upper
  by_cases prev : k ≤ n
  · exact (grades k lo prev).mono x₁ hμ.le (Nat.le_succ b) qle
  obtain rfl : k=n+1 := by omega
  intro t i hi j l size field
  obtain ⟨pt,sc⟩ := nextSound t i (hi.trans (Nat.le_succ b)) j l
  exact ⟨(velocity t i hi j l).2.mono (mixed_rate_enlarge_exponent x₁ (pow_nonneg hμ.le _) vle l.length j),
    fun y => (pt y).trans (mixed_rate_enlarge_exponent x₁ (sq_nonneg μ) cle l.length j),
    sc.mono (mixed_rate_enlarge_exponent x₁ (pow_nonneg hμ.le _) cle l.length j)⟩

end ChaplyginBlowup.Seed
