import ChaplyginBlowup.OuterSeedParentPhaseFirstJets
import ChaplyginBlowup.OuterSeedPositiveFromProfileJets
import ChaplyginBlowup.SeedPolynomialScaleArithmetic

/-! For each finite cutoff the frequency is chosen before the Mach number.
The only quantitative input to the relative mass cost is the first physical
jet of the finite profiles on the selected seed. -/
noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.mass_at_physical_profile_frequency
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt)
    (N k : ℕ) (hN : 2 ≤ N) :
    ∃ q : ℕ, ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ 6 → 0 < μ → μ ≤ 1 → X^q ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let v (z : SpaceTime) := (U z).fst
    let c (z : SpaceTime) := (U z).snd
    (∀ j ∈ Finset.Icc 1 N, ∀ z ∈ O, ∀ θ : ℝ, ‖V j (z,θ)‖ ≤ μ*X^k ∧
      ‖fderivWithin ℝ (V j) (S ×ˢ (univ : Set ℝ)) (z,θ)‖ ≤ μ*X^k) →
    (∀ z ∈ O, ‖U z-W z‖ ≤ μ/6 ∧ c z ∈ Icc (1/2:ℝ) (13/6)) ∧
    T*lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤ 1 ∧
      Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ Real.exp 1 := by
  obtain ⟨A₀,one,parent⟩ := PreparedFiniteSeedHistory.parent_phase_first_derivatives
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let n := ((Finset.Icc 1 N).card:ℝ)
  let H (x : ℝ) := max A₀ (x^k)
  have budget : HasSeedScalePowerBound H :=
    (HasSeedScalePowerBound.const A₀).max (HasSeedScalePowerBound.coordinate.pow k)
  have power := (HasSeedScalePowerBound.const 24).max
    ((HasSeedScalePowerBound.const (24*(n+n^2))).mul (budget.pow 3))
  obtain ⟨q,cost⟩ := power
  refine ⟨q,?_⟩
  intro X τ μ freq hx ht t6 hm hu hf w φ m a P₂ V K data T S O W U v c profiles
  have paid : max 24 (24*(n+n^2)*(H X)^3) ≤ freq :=
    (le_abs_self _).trans ((cost X hx).trans hf)
  have estimates := parent ht hm hu data
  apply data.positive_sound_and_mass_from_profile_jets hm hu t6 hN (one.trans (le_max_left A₀ (X^k)))
    ((le_max_left _ _).trans paid) ((le_max_right _ _).trans paid)
  · intro z hz
    obtain ⟨w,d,phase⟩ := estimates z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
    exact ⟨w.trans (le_max_left _ _),d.trans (le_max_left _ _),phase.trans (le_max_left _ _)⟩
  · intro j hj z hz θ
    have h := profiles j hj z hz θ
    have extend := mul_le_mul_of_nonneg_left (le_max_right A₀ (X^k)) hm.le
    exact ⟨h.1.trans extend,h.2.trans extend⟩

end ChaplyginBlowup.Seed
