import ChaplyginBlowup.OuterSeedFiniteCoefficientBound
import ChaplyginBlowup.OuterSeedApproximateMassPayment

/-! On any actually selected finite seed, the low mass budget in the
weight-radius argument reduces to physical first derivatives of its smooth
profiles. The finite polynomial is paid by the original frequency cutoff. -/
noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 4800000 in
theorem approximate_mass_payment_from_physical_profile_jets :
    ∀ {X τ μ speed A Q At Qt B R P r M Mt : ℝ} {N : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {support : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support →
    ∀ {freq d H : ℝ}, 0 < d → 0 < μ → μ ≤ 1 → τ ≤ 6 → 2 ≤ N → 1 ≤ H → max 2 (12/d) ≤ freq →
    let n := ((Finset.Icc 1 N).card:ℝ)
    24*(n+n^2)*H^3 ≤ freq →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let v (z : SpaceTime) := (U z).fst
    let c (z : SpaceTime) := (U z).snd
    (∀ z ∈ O, d ≤ c z) →
    (∀ z ∈ O, ‖W z‖ ≤ H ∧ ‖fderivWithin ℝ W S z‖ ≤ H ∧ ‖fderivWithin ℝ φ S z‖ ≤ H) →
    (∀ j ∈ Finset.Icc 1 N, ∀ z ∈ O, ∀ θ : ℝ, ‖V j (z,θ)‖ ≤ μ*H ∧
      ‖fderivWithin ℝ (V j) (S ×ˢ (univ : Set ℝ)) (z,θ)‖ ≤ μ*H) →
    T*lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤ 1 ∧
      Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ Real.exp 1 := by
  intro X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support data freq d H hd hm hu ht hN hH gate
    n large T S O W U v c lower parents profiles
  apply data.approximate_mass_paid_at_frequency hd hm ht gate hN lower
  intro k _ z hz θ
  obtain ⟨state,rate,phase⟩ := parents z hz
  let E := soundProfileCoefficientWithin S N k W φ V (z,θ)
  have snd : |E.snd| ≤ ‖E‖ := le_max_right _ _
  have jet := finite_seed_residual_coefficient_bound S N k W φ V (z,θ) hm.le hu hH state rate phase (fun j hj => profiles j hj z hz θ)
  exact snd.trans (jet.trans (mul_le_mul_of_nonneg_left large hm.le))

end ChaplyginBlowup.Seed
