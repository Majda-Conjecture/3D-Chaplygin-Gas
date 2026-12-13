import ChaplyginBlowup.SeedIncomingFromCompletedProfiles
import ChaplyginBlowup.SeedFiniteHistoryStep
import ChaplyginBlowup.SeedSeparatedProfileMixedNorms

/-! A later construction step reads the incoming profile of the same
finite history at every time of the closed slab. Its completed profiles
through the preceding index determine this incoming profile uniquely. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

private theorem FiniteProfileConstruction.last_incoming_step
    {T p : ℝ} {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {ini V : ℕ → SoundProfile} {N : ℕ} (h : FiniteProfileConstruction T p Z m ini N V) :
    ∀ n : ℕ, 2 ≤ n → N = n+1 →
      ∃ (before : ℕ → SoundProfile) (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
        (U : SoundProfile) (J J' : Set Space),
        ClosedProfileStepEquations T p n Z L m before κ U J J' ∧
        (∀ x θ, κ ((0,x),θ) = 0) ∧ (∀ j, 1 ≤ j → j < n → before j = V j) ∧
        V n = (fun e => before n e+L e.1+(κ e,0)) ∧ V (n+1) = U := by
  cases h with
  | initialPair => intro n hn hN; omega
  | @next k old prev F L κ U J J' hJ hJ' sf sl lzero src mean off kzero step =>
    intro n hn hN
    have kn : k = n := Nat.succ.inj hN
    subst k
    refine ⟨old,L,κ,U,J,J',step,kzero,?_,?_,Function.update_self ..⟩
    · intro j _ hj
      rw [Function.update_of_ne (show j ≠ n+1 by omega),Function.update_of_ne hj.ne]
    · rw [Function.update_of_ne (show n ≠ n+1 by omega),Function.update_self]

/-- Apply to the prefix selected by the subsequent mean equation. The
identity includes both temporal faces and the full angular period. -/
theorem PreparedFiniteSeedHistory.next_incoming_on_its_prefix
    {X τ μ speed A Q At Qt B R P r H Ht : ℝ} {N n : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (hist : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (hx : 2 ≤ X) (hτ : 0 < τ) (hμ : 0 < μ) (hn : 2 ≤ n)
    (before : ℕ → SoundProfile) (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
    (U : SoundProfile) {J J' : Set Space} (ini next : ℕ → SoundProfile) :
    let T := τ/μ
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ClosedProfileStepEquations T period n Z L m before κ U J J' →
    (∀ x θ, κ ((0,x),θ) = 0) → (∀ j, 1 ≤ j → j < n → before j = V j) →
    V n = (fun e => before n e+L e.1+(κ e,0)) →
    FiniteProfileConstruction T period Z m ini (n+1) next →
    (∀ j, 1 ≤ j → j ≤ n → next j = V j) → EqOn U (next (n+1)) Ω := by
  intro T Ω Z step zero prev shape chain agrees
  have perp := hist.transverse_normal_zero hx hτ hμ L before κ U step zero
  obtain ⟨F,sF,finterior,fprimitive⟩ := closed_step_remainder_from_completed hn step perp prev shape
  obtain ⟨old,A₀,κ',U',J₀,J₁,step',zero',prev',shape',lastEq⟩ := chain.last_incoming_step n hn rfl
  have perp' := hist.transverse_normal_zero hx hτ hμ A₀ old κ' U' step' zero'
  have early (j : ℕ) (lo : 1 ≤ j) (hi : j < n) : old j = V j :=
    (prev' j lo hi).trans (agrees j lo hi.le)
  obtain ⟨G,sG,ginterior,gprimitive⟩ := closed_step_remainder_from_completed hn step' perp' early
    ((agrees n (by omega) le_rfl).symm.trans shape')
  rw [lastEq]
  exact (incoming_eq_of_completed_remainder (div_pos hτ hμ) sF.continuousOn sG.continuousOn
    finterior ginterior (fun _ _ => rfl) fprimitive gprimitive).2

/-- Mixed physical jets of profiles that agree on the whole closed slab. -/
theorem profileMixedJet_congr_on_slab {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {U V : SpaceTime × ℝ → E}
    (eq : EqOn U V ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)))
    (t : Icc (0:ℝ) T) (i j : ℕ) (l : List (Fin 3)) :
    profileMixedJet T U t i j l = profileMixedJet T V t i j l := by
  let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  let d := List.replicate i (((1,0):SpaceTime),(0:ℝ))
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  have time : EqOn (orderedDerivativeWithin Ω d U) (orderedDerivativeWithin Ω d V) Ω :=
    fun _ hy => orderedDerivativeWithin_congr_eqOn eq d hy
  funext y
  apply congrArg (fun f : Space → E => orderedDerivative (l.map axis) f y.1)
  funext x
  exact orderedDerivativeWithin_congr_eqOn time α
    (show ((t.val,x),y.2) ∈ Ω from ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩)

end ChaplyginBlowup.Seed
