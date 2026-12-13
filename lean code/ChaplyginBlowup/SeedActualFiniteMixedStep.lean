import ChaplyginBlowup.SeedAdvancePhysicalStep
import ChaplyginBlowup.SeedActualThirdStepInputs

/-! Iterate the mixed estimates along the actual finite history. At each
interior step the previous estimates are used at one extra time order.
All exponents and admissible constants are selected before the Mach number. -/
noncomputable section
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem exists_actualSeed_finite_mixed_step (k b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt : ℝ, ∃ q : ℕ,
      0 < τ₀ ∧ 0 < μ₀ ∧ μ₀ ≤ 1 ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧
      0 ≤ B ∧ 0 < R ∧ 1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧
    ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, k+2 < N →
    ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
      (V : ℕ → SoundProfile) (K : Set Space),
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
    PhysicalSeedStepBounds (τ/μ) X μ b q (k+2)
      (fun z : SpaceTime => (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)) m V := by
  induction k generalizing b with
  | zero =>
    simpa only [Nat.zero_add,PhysicalSeedStepBounds] using exists_actualSeed_third_step_inputs b
  | succ k ih =>
    obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,q,ht,hm,cap,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,choose⟩ :=
      ih (b+1)
    obtain ⟨p,advance⟩ := PreparedFiniteSeedHistory.advance_physical_step b (k+2) q (by omega)
      (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) ht hB hR hP hr hM hMt
    refine ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,p,ht,hm,cap,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,?_⟩
    intro X hX τ μ hτ leτ hμ leμ N hN
    obtain ⟨w,φ,m,a,P₂,V,K,hist,previous⟩ := choose X hX hτ leτ hμ leμ N (by omega)
    refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
    exact advance X hX hτ leτ hμ (leμ.trans cap) hN hist previous

end ChaplyginBlowup.Seed
