import ChaplyginBlowup.SeedActualFiniteMixedStep
import ChaplyginBlowup.SeedTerminalPhysicalProfileGrades
import ChaplyginBlowup.SeedActualFirstInputsMixedNorms
import ChaplyginBlowup.SeedFiniteProfileInitialTrace

/-! The fixed truncation of the seed family, including its terminal
incoming profile, satisfies the mixed physical norms on the full closed
slab. The spatial and angular Gevrey exponent is independent of Mach. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic Angle

private theorem incoming_completed {T X μ : ℝ} {b q : ℕ} {U : SoundProfile}
    (hx : 0 ≤ X) (hm : 0 ≤ μ) (hu : μ ≤ 1) (h : IncomingProfileMixedGrades T X μ b q U) :
    CompletedProfileMixedGrades T X μ b q U := by
  intro t i hi j l size field
  obtain ⟨v,s⟩ := h t i hi j l
  refine ⟨v,s.1,s.mono (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hx _) (sq_nonneg _)))⟩
  split
  · simpa only [sq,pow_one,mul_one] using mul_le_mul_of_nonneg_left hu hm
  · exact le_rfl

private theorem family_at_two {T p : ℝ} {n : ℕ} {W : SpaceTime → SoundState} {m : SpaceTime → Space}
    {ini V : ℕ → SoundProfile} (h : FiniteProfileConstruction T p W m ini n V) (two : n=2) : V=ini := by
  cases h with
  | initialPair => rfl
  | @next n' V' prev F L κ U K K' hK hK' sf sl initial src eq off zero step =>
    have hn := prev.initial_pair_trace.1
    omega

theorem exists_actualSeed_finite_profile_mach_grades (N b : ℕ) (hN : 2 ≤ N) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt : ℝ, ∃ q : ℕ,
      0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧
      0 ≤ B ∧ 0 < R ∧ 1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧
    ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ →
    ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
      (V : ℕ → SoundProfile) (K : Set Space),
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
    ∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j) := by
  by_cases two : N=2
  · subst N
    obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,q,ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,choose⟩ :=
      exists_actualSeed_first_two_inputs_mixed_norms b
    refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,q,ht,lt_min hm zero_lt_one,hs,hA,hQ,hAt,hQt,
      hB,hR,hP,hr,hM,hMt,?_⟩
    intro X hX τ μ hτ leτ hμ leμ
    have hx := zero_le_two.trans hX
    have hu := leμ.trans (min_le_right _ _)
    obtain ⟨w,φ,m,a,P₂,V,K,hist,zero,input⟩ := choose X hX hτ leτ hμ (leμ.trans (min_le_left _ _)) 2 le_rfl
    obtain ⟨ini,_,ini2,family⟩ := hist.1
    have eq : V 2=P₂ := (congrFun (family_at_two family rfl) 2).trans ini2
    refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
    intro j lo hi
    apply incoming_completed hx hμ.le hu
    rcases (show j=1 ∨ j=2 by omega) with rfl | rfl
    · intro t i hi j l size
      exact ⟨(input t i hi j l).1,physical_scalar_zero_of_profile zero _ _ i j l
        (mul_nonneg (sq_nonneg μ) (mul_nonneg (pow_nonneg hx _) (sq_nonneg _)))⟩
    · rw [eq]
      exact fun t i hi j l => (input t i hi j l).2
  let k := N-3
  have last : k+2+1=N := by dsimp only [k]; omega
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,q,ht,hm,cap,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,choose⟩ :=
    exists_actualSeed_finite_mixed_step k b
  refine ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,q,ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,?_⟩
  intro X hX τ μ hτ leτ hμ leμ
  obtain ⟨w,φ,m,a,P₂,V,K,hist,step⟩ := choose X hX hτ leτ hμ leμ N (by omega)
  obtain ⟨old,L,κ,U,J,J',eq,kzero,prior,shape,grades,incoming⟩ := step
  have h := hist
  rw [← last] at h
  have terminal := h.terminal_profile_mixed_grades hX hτ hμ (by omega) old L κ U eq kzero prior shape incoming
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro j lo hi
  by_cases previous : j ≤ k+2
  · exact grades j lo previous
  have atEnd : j=k+2+1 := by omega
  rw [atEnd]
  exact incoming_completed (zero_le_two.trans hX) hμ.le (leμ.trans cap) terminal

end ChaplyginBlowup.Seed
