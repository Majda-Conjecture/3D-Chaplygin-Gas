import ChaplyginBlowup.OuterSeedMassReserveFromMixedGrades
import ChaplyginBlowup.OuterSelectedSeedBaseState

/-! Strict state reserves on the closed cylinder of the actual finite seed. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.small_closed_newton_state
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ N b q : ℕ, 2 ≤ N → 1 ≤ b →
    ∃ k : ℕ, ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ 6 → 0 < μ →
    μ ≤ min 1 μ₀ → X^k ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let I := Icc (0:ℝ) (τ/μ)
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    ∀ z ∈ S, (U z).snd ∈ Icc (3/4:ℝ) (5/4) ∧ ‖(U z).fst‖ ≤ 1/4 := by
  obtain ⟨C,C0,base⟩ := PreparedFiniteSeedHistory.closed_base_state
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let μ₀ := 1/(4*(C+1))
  have μpos : 0 < μ₀ := by dsimp only [μ₀]; positivity
  refine ⟨μ₀,μpos,?_⟩
  intro N b q hN hb
  obtain ⟨k,hMass⟩ := PreparedFiniteSeedHistory.mass_reserve_from_mixed_profiles
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (Rn := R) (P := P)
    hr hM hMt N b q hN hb
  refine ⟨k,?_⟩
  intro X τ μ freq hx ht ts hμ hs hf w φ m a P₂ V K data grades I S W U z hz
  have unit := hs.trans (min_le_left _ _)
  have ⟨_,initial,_,_⟩ := hMass hx ht ts hμ unit hf data grades
  have ⟨velocity,sound⟩ := base ht hμ unit data ⟨z.1,hz.1⟩ z.2
  have μbound : (C+1)*μ ≤ 1/4 := by
    have hcap := (le_div_iff₀ (show 0 < 4*(C+1) by positivity)).mp (hs.trans (min_le_right _ _))
    linarith only [hcap]
  have near := (initial z hz).1
  have vnear : ‖(U z).fst-(W z).fst‖ ≤ μ/6 := (le_max_left _ _).trans near
  have cnear : ‖(U z).snd-(W z).snd‖ ≤ μ/6 := (le_max_right _ _).trans near
  have parentSound : |(W z).snd-1| ≤ C*μ := by
    have pow : μ^2 ≤ μ := by simpa only [sq] using mul_le_of_le_one_right hμ.le unit
    have weaker := sound.trans (mul_le_mul_of_nonneg_left pow C0.le)
    simpa only [Real.norm_eq_abs] using weaker
  have hV : ‖(U z).fst‖ ≤ 1/4 := calc
    _ ≤ ‖(U z).fst-(W z).fst‖+‖(W z).fst‖ := norm_le_norm_sub_add ..
    _ ≤ μ/6+C*μ := add_le_add vnear velocity
    _ ≤ _ := by linarith only [μbound,hμ.le]
  have hC : |(U z).snd-1| ≤ 1/4 := calc
    _ = |((U z).snd-(W z).snd)+((W z).snd-1)| := by congr 1; ring
    _ ≤ |(U z).snd-(W z).snd|+|(W z).snd-1| := abs_add_le ..
    _ ≤ μ/6+C*μ := add_le_add (by simpa only [Real.norm_eq_abs] using cnear) parentSound
    _ ≤ _ := by linarith only [μbound,hμ.le]
  obtain ⟨lo,hi⟩ := abs_le.mp hC
  exact ⟨⟨by linarith only [lo],by linarith only [hi]⟩,hV⟩

end ChaplyginBlowup.Seed
