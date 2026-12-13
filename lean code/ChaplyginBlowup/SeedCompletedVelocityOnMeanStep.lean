import ChaplyginBlowup.SeedCancelledForceFromProfiles
import ChaplyginBlowup.SeedTransversePhysicalGradesFromForce
import ChaplyginBlowup.SeedCompletedVelocityFromPolynomialProfiles

/-! Complete the physical velocity on the very prefix that supplied its
zero-data mean. The transverse mixed bounds for the same field are kept
for the next longitudinal residual. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

set_option maxHeartbeats 2500000 in
theorem PreparedFiniteSeedHistory.completed_velocity_on_mean_step (b n q d : ℕ) (hn : 2 ≤ n)
    {τ₀ C speed A Q At Qt B R P r M Mt : ℝ} (ht : 0 < τ₀) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hR : 0 < R) (hP : 1 ≤ P) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ aκ av : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ}, n ≤ N → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := w.v z.1 z.2
    let W (z : SpaceTime) : SoundState := (v z,(w.ρ z.1 z.2)⁻¹)
    ∀ {ini before : ℕ → SoundProfile} {F L : SpaceTime → SoundState} {κ : SpaceTime × ℝ → Space}
      {U : SoundProfile} {J J' : Set Space},
    ini 2 = P₂ → FiniteProfileConstruction T period W m ini n before →
    (∀ i < n, V i = before i) → V n = (fun e => before n e+L e.1+(κ e,0)) →
    IsCompact J → IsCompact J' → ClosedProfileStepEquations T period n W L m before κ U J J' →
    (∀ y θ, κ ((0,y),θ) = 0) → (∀ s ∈ I, ∀ x ∉ J, L (s,x) = 0) →
    ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ L S →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (before i) Ω) →
    EqOn (soundJetLinearizationWithin S W L) F S →
    EqOn F (fun z => -averageOf period (fun θ => profileKnownForce n (m z) before (z,θ)+
      (inner ℝ (m z) (before n (z,θ)).fst • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O →
    let H := C*X^d
    (∀ k ∈ Finset.Icc 1 (n-1), CompletedProfileMixedGrades T X μ b q (before k)) →
    IncomingProfileMixedGrades T X μ b q (before n) →
    (∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (H*μ) H ∧
      SpatialGevreyL2 (fun x => (F (t,x)).fst) (H*μ^2) H ∧
      (∀ i, 0 < i → i ≤ b → SpatialGevreyL2
        (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) i (t,x)) (H*μ^3) H) ∧
      ∀ i, 0 < i → i ≤ b → SpatialGevreyL2
        (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (H*μ^2) H) →
    ∀ (t : I) i, i ≤ b → ∀ j (l : List (Fin 3)),
      let size (u : ℕ) := X^(u*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
      let gain := μ^(if i=0 then 1 else 2 : ℕ)
      ProfileMixedBounds (profileMixedJet T κ t i j l) (gain*size aκ) ∧
      ProfileMixedBounds (profileMixedJet T (fun e => (V n e).fst) t i j l) (gain*size av) := by
  obtain ⟨qf,force⟩ := cancelled_force_from_profiles b n q d hn (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) (P := P) hC hB hR hr hM hMt
  obtain ⟨aκ,tr⟩ := transverse_physical_grades_from_force b qf (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) ht hB hR hP hr hM hMt
  have poly : HasSeedScalePowerBound (fun X : ℝ => C*X^d) :=
    (HasSeedScalePowerBound.const C).mul (HasSeedScalePowerBound.coordinate.pow d)
  obtain ⟨aL,pay⟩ := poly
  obtain ⟨av,combine⟩ := completed_velocity_from_polynomial_profiles q aκ aL
  refine ⟨aκ,av,?_⟩
  intro X hX τ μ hτ leτ hμ hu N hnN w φ m a P₂ V K hist T I S O Ω v W
    ini before F L κ U J J' ini2 prev early shape cJ cJ' step zero off sf sl reg eq src H lower incoming mean
  have fg := force X hX hτ hμ hu hist before F L sf sl reg lower incoming mean
  have tg := tr X hX hτ leτ hμ hu hn hnN hist ini2 prev early shape cJ cJ' step zero off sf sl reg eq src fg
  have hH : 0 ≤ H := mul_nonneg hC (pow_nonneg (zero_le_one.trans (one_le_two.trans hX)) _)
  have hpay : H ≤ X^aL := (le_abs_self _).trans (pay X hX)
  have smooth := reg n (Finset.mem_Icc.mpr ⟨one_le_two.trans hn,le_rfl⟩)
  have form : (fun e => (V n e).fst) = (fun e => (before n e).fst+(L e.1).fst+κ e) := by
    funext e
    simpa only [Prod.fst_add] using congrArg Prod.fst (congrFun shape e)
  intro t i hi j l size gain
  have g₀ : 0 ≤ gain := pow_nonneg hμ.le _
  have lm : SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (H*gain) H := by
    by_cases iz : i=0
    · subst i
      simpa only [gain,soundSlabTimeJet_zero,Function.comp_apply,if_pos rfl,ite_true,pow_one] using (mean t).1
    · change SpatialGevreyL2 _ (H*μ^(if i=0 then 1 else 2 : ℕ)) H
      rw [if_neg iz]
      exact (mean t).2.2.2 i (Nat.pos_of_ne_zero iz) hi
  have big := spatialGevreyL2_mono (mul_nonneg hH g₀) hH
    (mul_le_mul_of_nonneg_right hpay g₀) hpay lm
  refine ⟨tg t i hi j l,?_⟩
  rw [form]
  exact combine X hX (div_pos hτ hμ) g₀ t i j (before n) L κ smooth sl step.1
    (fun l => (incoming t i hi j l).1) big (tg t i hi j) l

end ChaplyginBlowup.Seed
