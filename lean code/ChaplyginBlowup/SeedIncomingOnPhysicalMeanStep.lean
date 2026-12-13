import ChaplyginBlowup.SeedPhysicalLongitudinalSoundWithSources
import ChaplyginBlowup.SeedPhysicalLongitudinalVelocityFromRaw
import ChaplyginBlowup.SeedPhysicalRawVelocityFromForce
import ChaplyginBlowup.SeedPhysicalIncomingFromRemainder
import ChaplyginBlowup.SeedCancelledForceFromProfiles
import ChaplyginBlowup.SeedLongitudinalRemainderComponents

/-! The very transverse solution and mean of the physical step determine
one periodic longitudinal remainder. Use both of its components to bound
the incoming field of the following step. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.incoming_on_physical_mean_step (b n q qκ d : ℕ) (hn : 2 ≤ n)
    {C speed A Q At Qt B R P r M Mt : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R)
    (hP : 1 ≤ P) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ s : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let H := C*X^d
    ∀ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState)
      (κ : SpaceTime × ℝ → Space) (U : SoundProfile) {J J' : Set Space},
    ClosedProfileStepEquations T period n W L m before κ U J J' → IsCompact J' →
    ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ L S →
    (∀ k ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (before k) Ω) →
    EqOn (soundJetLinearizationWithin S W L) F S →
    (∀ k ∈ Finset.Icc 1 (n-1), CompletedProfileMixedGrades T X μ b q (before k)) →
    IncomingProfileMixedGrades T X μ (b+1) q (before n) →
    (∀ (t : I) i, i ≤ b → ∀ j (l : List (Fin 3)), ProfileMixedBounds (profileMixedJet T κ t i j l)
      (μ^(if i=0 then 1 else 2 : ℕ)*(X^(qκ*(l.length+j+1))*((l.length+j).factorial:ℝ)^2))) →
    (∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (H*μ) H ∧
      SpatialGevreyL2 (fun x => (F (t,x)).fst) (H*μ^2) H ∧
      SpatialGevreyL2 (fun x => (F (t,x)).snd) (H*μ^3) H ∧
      (∀ i, 0 < i → i ≤ b → SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) i (t,x))
        (H*μ^3) H) ∧
      ∀ i, 0 < i → i ≤ b → SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x))
        (H*μ^2) H) →
    IncomingProfileMixedGrades T X μ b s U := by
  obtain ⟨f,force⟩ := cancelled_force_from_profiles b n q d hn (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) (P := P) hC hB hR hr hM hMt
  obtain ⟨rt,raw⟩ := raw_velocity_on_physical_scale b q f (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨pv,vector⟩ := longitudinal_velocity_on_physical_scale b qκ rt (speed := speed) (A := A)
    (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  obtain ⟨pc,scalar⟩ := longitudinal_sound_from_physical_step b n q qκ d hn (speed := speed)
    (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hC hB hR hr hM hMt
  obtain ⟨s,primitive⟩ := incoming_from_physical_remainder b pv pc (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) hB hR hP hr hM hMt
  refine ⟨s,?_⟩
  intro X hX τ μ hτ hμ hu N w φ m a P₂ V K hist T I S Ω W H before F L κ U J J' step cJ
    sf sl reg mean lower incoming trans data
  have t₀ := div_pos hτ hμ
  have sw : ContDiffOn ℝ ∞ W S := hist.2.2.2.2.2.2.1
  have sm : ContDiffOn ℝ ∞ m S := hist.2.2.2.2.2.2.2.2.1
  have su := reg n (Finset.mem_Icc.mpr ⟨one_le_two.trans hn,le_rfl⟩)
  obtain ⟨Rt,Rl,st,sr,rawForm,form,per,off,laws⟩ :=
    ClosedProfileStepEquations.longitudinal_remainder_components step t₀ sw sl su
  have vform := raw_velocity_from_cancelled_input t₀ (one_le_two.trans hn) sw sl sf sm reg st mean rawForm
  have fbound := force X hX hτ hμ hu hist before F L sf sl reg lower
    (fun t i hi => incoming t i (hi.trans (Nat.le_succ b)))
    (fun t => ⟨(data t).1,(data t).2.1,(data t).2.2.2⟩)
  have rbound := raw X hX hτ hμ hu hist (before n) Rt (cancelledTransverseInput S n W F L m before)
    su st vform incoming fbound
  have vb := vector X hX hτ hμ hu hist κ Rt Rl step.1 st (fun y hy => (laws y hy).1) trans rbound
  have cb := scalar X hX hτ hμ hu hist before F L κ Rt Rl sf sl step.1 st sr reg mean rawForm
    (fun y hy => (laws y hy).2) lower incoming trans (fun t => ⟨(data t).2.2.1,(data t).2.2.2.1⟩)
  exact primitive X hX hτ hμ hu hist Rl U cJ sr
    (fun z hz hx θ => off z.1 hz.1 z.2 hx θ) per form vb cb

end ChaplyginBlowup.Seed
