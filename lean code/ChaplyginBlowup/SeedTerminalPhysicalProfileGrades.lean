import ChaplyginBlowup.SeedPhysicalProfileGrades
import ChaplyginBlowup.SeedConsecutiveIncomingOnSameHistory

/-! At the truncation index there is no subsequent mean or transverse
correction. The last incoming field therefore gives the physical jets
of the last profile on the whole closed slab. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.terminal_profile_mixed_grades
    {X τ μ speed A Q At Qt B R P r H Ht : ℝ} {n b q : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (hist : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r H Ht (n+1) w φ m a P₂ V K)
    (hx : 2 ≤ X) (hτ : 0 < τ) (hμ : 0 < μ) (hn : 2 ≤ n)
    (before : ℕ → SoundProfile) (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
    (U : SoundProfile) {J J' : Set Space} :
    let T := τ/μ
    let Z (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ClosedProfileStepEquations T period n Z L m before κ U J J' →
    (∀ x θ, κ ((0,x),θ) = 0) → (∀ j, 1 ≤ j → j < n → before j = V j) →
    V n = (fun e => before n e+L e.1+(κ e,0)) →
    IncomingProfileMixedGrades T X μ b q U → IncomingProfileMixedGrades T X μ b q (V (n+1)) := by
  intro T Z step zero old shape g
  have data := hist
  obtain ⟨⟨ini,_,_,chain⟩,_⟩ := data
  have same := hist.next_incoming_on_its_prefix hx hτ hμ hn before L κ U ini V step zero old shape
    chain (fun _ _ _ => rfl)
  intro t i hi j l size
  have v := profileMixedJet_congr_on_slab
    (show EqOn (fun e => (U e).fst) (fun e => (V (n+1) e).fst) _ from fun _ he => congrArg Prod.fst (same he))
    t i j l
  have s := profileMixedJet_congr_on_slab
    (show EqOn (fun e => (U e).snd) (fun e => (V (n+1) e).snd) _ from fun _ he => congrArg Prod.snd (same he))
    t i j l
  rw [← v,← s]
  exact g t i hi j l

end ChaplyginBlowup.Seed
