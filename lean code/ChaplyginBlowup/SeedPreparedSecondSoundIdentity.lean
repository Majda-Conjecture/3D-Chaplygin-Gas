import ChaplyginBlowup.SeedSecondRawSoundOnSlab
import ChaplyginBlowup.SeedActualFiniteProfileCone

/-! A prepared history supplies the actual silent leading mode as well
as the regularity of the second incoming profile. The mean equation then
identifies the scalar remainder on the same closed time interval. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.second_raw_sound_of_its_step
    {X τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (hist : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (hτ : 0 < τ) (hμ : 0 < μ) (hN : 2 ≤ N)
    (before : ℕ → SoundProfile) (L F : SpaceTime → SoundState) (Rt : SoundProfile) :
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    before 1 = V 1 → before 2 = P₂ → ContDiffOn ℝ ∞ L S → ContinuousOn F S → ContinuousOn Rt Ω →
    EqOn (soundJetLinearizationWithin S W L) F S →
    EqOn F (fun z => -averageOf period (fun θ => profileKnownForce 2 (m z) before (z,θ)+
      (⟪m z,(before 2 (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O →
    EqOn Rt (fun e => let U (y : SpaceTime × ℝ) := L y.1+before 2 y
      profileLinearized W U e+profileKnownForce 2 (m e.1) before e+
        (⟪m e.1,(U e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0)) (O ×ˢ (univ : Set ℝ)) →
    ∀ θ, EqOn (fun z => (Rt (z,θ)).snd) (fun z => (soundJetLinearizationWithin S W (fun y => P₂ (y,θ)) z).snd) S := by
  intro T S O Ω W one two sL cF cRt mean src raw θ
  obtain ⟨_,_,_,_,_,_,sw,_,sm,_,_,_,_,_,_,sp,_,_,first,_,_,_,_,_,_,_,reg,_⟩ := hist
  have silent (e) (_ : e ∈ Ω) : (before 1 e).snd = 0 := by rw [one,first]
  have fields (j : ℕ) (hj : j ∈ Finset.Icc 1 2) : ContDiffOn ℝ ∞ (before j) Ω := by
    rcases Finset.mem_Icc.mp hj with ⟨lo,hi⟩
    rcases (show j=1 ∨ j=2 by omega) with rfl | rfl
    · exact one ▸ (reg 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
    · exact two ▸ sp
  have eq := second_raw_sound_on_closed_slab (div_pos hτ hμ) period_pos sw sL cF sm fields silent cRt mean src raw θ
  simpa only [two] using eq

end ChaplyginBlowup.Seed
