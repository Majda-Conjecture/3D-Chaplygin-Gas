import ChaplyginBlowup.SeedSuccessorMeanWithPrefix
import ChaplyginBlowup.SeedTerminalPhysicalProfileGrades
import ChaplyginBlowup.SeedCompletedSoundMixedNorms
import ChaplyginBlowup.SeedCompatibleFixedAngleMixedRates

/-! The scalar of a completed profile equals its incoming scalar plus
the scalar of its own zero-data mean. At the truncation index it equals
the incoming scalar alone. Both cases use the original finite history. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.successor_completed_sound (b n q : ℕ) (hn : 2 ≤ n)
    {τ₀ speed A Q At Qt B R P r M Mt : ℝ}
    (ht : 0 < τ₀) (hB : 0 ≤ B) (hR : 0 < R) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ aₛ : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ}, n+1 ≤ N → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let Z (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ∀ (old : ℕ → SoundProfile) (L₀ : SpaceTime → SoundState) (κ₀ : SpaceTime × ℝ → Space)
      (U₀ : SoundProfile) {J₀ J₁ : Set Space},
    ClosedProfileStepEquations T period n Z L₀ m old κ₀ U₀ J₀ J₁ →
    (∀ x θ, κ₀ ((0,x),θ) = 0) → (∀ j, 1 ≤ j → j < n → old j = V j) →
    V n = (fun e => old n e+L₀ e.1+(κ₀ e,0)) →
    (∀ j, 1 ≤ j → j ≤ n → CompletedProfileMixedGrades T X μ (b+1) q (V j)) →
    IncomingProfileMixedGrades T X μ (b+1) q U₀ →
    ∀ (t : I) i, i ≤ b+1 → ∀ j (l : List (Fin 3)),
      let size := X^(aₛ*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      let f := profileMixedJet T (fun e => (V (n+1) e).snd) t i j l
      (∀ y, ‖f y‖ ≤ μ^2*size) ∧ ProfileMixedBounds f (μ^(if i+j+l.length=0 then 1 else 2 : ℕ)*size) := by
  obtain ⟨C,d,hC,mean⟩ := successor_mean_with_prefix b n q hn (speed := speed) (A := A)
    (Q := Q) (At := At) (Qt := Qt) (P := P) ht hB hR hr hM hMt
  obtain ⟨p,scalar⟩ := completed_sound_mixed_norms hC.le d q
  refine ⟨max q p,?_⟩
  intro X hX τ μ hτ leτ hμ hu N hN w φ m a P₂ V K hist T I Z old L₀ κ₀ U₀ J₀ J₁
    step zero prior shape grades incoming
  let size (k j : ℕ) (l : List (Fin 3)) := X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
  have big {k : ℕ} (hk : k ≤ max q p) {ε : ℝ} (he : 0 ≤ ε) (j : ℕ) (l : List (Fin 3)) :
      ε*size k j l ≤ ε*size (max q p) j l :=
    mixed_rate_enlarge_exponent (one_le_two.trans hX) he hk l.length j
  by_cases terminal : N = n+1
  · subst N
    have actual := hist.terminal_profile_mixed_grades hX hτ hμ hn old L₀ κ₀ U₀ step zero prior shape incoming
    intro t i hi j l price f
    have sharp := ((actual t i hi j l).2).mono (big (le_max_left _ _) (sq_nonneg μ) j l)
    have nonneg : 0 ≤ price := mul_nonneg (pow_nonneg (zero_le_two.trans hX) _) (sq_nonneg _)
    refine ⟨sharp.1,sharp.mono (mul_le_mul_of_nonneg_right ?_ nonneg)⟩
    split
    · simpa only [sq,pow_one,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
    · exact le_rfl
  have nextMean := mean X hX hτ leτ hμ hu (lt_of_le_of_ne hN (Ne.symm terminal)) hist
    old L₀ κ₀ U₀ step zero prior shape
    (fun k lo hi t i bi j l => (grades k lo hi t i bi j l).1)
    (fun t i hi j l => (incoming t i hi j l).1)
    (fun k lo hi t i bi l => (grades k lo hi t i bi 0 l).2.1)
    (fun k lo hi t i bi j l pos => by
      simpa only [if_neg (show i+j+l.length ≠ 0 by omega)] using (grades k lo hi t i bi j l).2.2)
  obtain ⟨before,F,L,κ,U,J,J',historyData,_,same,form,_,_,_,_,_,sL,_,_,_,_,bounds⟩ := nextMean
  obtain ⟨ini,_,_,_,_,_,reg,_⟩ := historyData
  let S := I ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  have smooth := reg (n+1) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,profiles,_⟩ := hist
  have smoothV := (profiles (n+1) (Finset.mem_Icc.mpr ⟨by omega,hN⟩)).1
  have csame : EqOn (fun e => (U₀ e).snd) (fun e => (before (n+1) e).snd) Ω :=
    fun e he => congrArg Prod.snd (same he)
  have cform (z : SpaceTime) (_ : z ∈ S) (θ : ℝ) :
      (V (n+1) (z,θ)).snd = (L z).snd+(before (n+1) (z,θ)).snd := by
    rw [form]
    change (before (n+1) (z,θ)).snd+(L z).snd+0 = _
    rw [add_zero,add_comm]
  have joined := scalar X hX (div_pos hτ hμ) hμ.le hu (b+1) L (fun e => (V (n+1) e).snd)
    (fun e => (before (n+1) e).snd) sL smoothV.snd smooth.snd cform (by
      intro t i bi
      by_cases hi : i=0
      · subst i
        simpa only [soundSlabTimeJet_zero,Function.comp_apply,if_pos rfl,ite_true,pow_one] using (bounds t).1
      · rw [if_neg hi]
        exact (bounds t).2.2.2.2.2.2 i (Nat.pos_of_ne_zero hi) bi)
    (fun t => ⟨(bounds t).2.2.1,(bounds t).2.1⟩)
    (fun t i bi j l => by
      rw [← profileMixedJet_congr_on_slab csame t i j l]
      exact (incoming t i bi j l).2)
  intro t i bi j l price f
  obtain ⟨point,l2⟩ := joined t i bi j l
  exact ⟨fun y => (point y).trans (big (le_max_right _ _) (sq_nonneg μ) j l),
    l2.mono (big (le_max_right _ _) (pow_nonneg hμ.le _) j l)⟩

end ChaplyginBlowup.Seed
