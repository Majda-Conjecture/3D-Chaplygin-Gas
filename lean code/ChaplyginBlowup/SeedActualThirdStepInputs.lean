import ChaplyginBlowup.SeedActualThirdIncomingMixed
import ChaplyginBlowup.SeedPhysicalProfileGrades

/-! Keep the original second step, the physical grades of its completed
prefix and the grade of the very next incoming field at one scale. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem exists_actualSeed_third_step_inputs (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt : ℝ, ∃ q : ℕ,
      0 < τ₀ ∧ 0 < μ₀ ∧ μ₀ ≤ 1 ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧
      0 ≤ B ∧ 0 < R ∧ 1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧
    ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, 2 < N →
    ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
      (V : ℕ → SoundProfile) (K : Set Space),
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
    let T := τ/μ
    let Z (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ∃ (old : ℕ → SoundProfile) (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
      (U : SoundProfile) (J J' : Set Space),
    ClosedProfileStepEquations T period 2 Z L m old κ U J J' ∧
    (∀ x θ, κ ((0,x),θ) = 0) ∧ (∀ j, 1 ≤ j → j < 2 → old j = V j) ∧
    V 2 = (fun e => old 2 e+L e.1+(κ e,0)) ∧
    (∀ j, 1 ≤ j → j ≤ 2 → CompletedProfileMixedGrades T X μ b q (V j)) ∧
    IncomingProfileMixedGrades T X μ b q U := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,k,u,ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,choose⟩ :=
    exists_actualSeed_third_incoming_mixed b
  let q := max k u
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,q,ht,lt_min hm zero_lt_one,min_le_right _ _,hs,hA,hQ,hAt,hQt,
    hB,hR,hP,hr,hM,hMt,?_⟩
  intro X hX τ μ hτ leτ hμ leμ N hN
  obtain ⟨w,φ,m,a,P₂,V,K,hist,old,L,κ,U,F,J,J',one,two,shape,_,step,zero,_,lower,both,_⟩ :=
    choose X hX hτ leτ hμ (leμ.trans (min_le_left _ _)) N hN
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro T Z
  have x₁ := one_le_two.trans hX
  have x₀ := zero_le_one.trans x₁
  have data := hist
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,_⟩ := data
  have silent (e : SpaceTime × ℝ) : (V 1 e).snd = 0 := by rw [first]
  have grades (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 2) : CompletedProfileMixedGrades T X μ b q (V j) := by
    intro t i bi h l size scalar
    have raw := lower t i (by omega) h l
    have pos : 0 ≤ size := mul_nonneg (pow_nonneg x₀ _) (sq_nonneg _)
    have pv := mixed_rate_enlarge_exponent x₁ (pow_nonneg hμ.le (if i=0 then 1 else 2 : ℕ))
      (le_max_right k u) l.length h
    rcases (show j=1 ∨ j=2 by omega) with rfl | rfl
    · exact ⟨raw.1.mono pv,(physical_scalar_zero_of_profile silent T t i h l
        (mul_nonneg (sq_nonneg μ) pos)).1,
        physical_scalar_zero_of_profile silent T t i h l (mul_nonneg (pow_nonneg hμ.le _) pos)⟩
    · exact ⟨raw.2.1.mono pv,fun y => (raw.2.2.1 y).trans
        (mixed_rate_enlarge_exponent x₁ (sq_nonneg μ) (le_max_right k u) l.length h),
        raw.2.2.2.mono (mixed_rate_enlarge_exponent x₁ (pow_nonneg hμ.le _) (le_max_right k u) l.length h)⟩
  have inc : IncomingProfileMixedGrades T X μ b q U := by
    intro t i hi j l size
    obtain ⟨_,_,v,c⟩ := both t i hi j l
    exact ⟨v.mono (mixed_rate_enlarge_exponent x₁ (pow_nonneg hμ.le _) (le_max_left k u) l.length j),
      c.mono (mixed_rate_enlarge_exponent x₁ (sq_nonneg μ) (le_max_left k u) l.length j)⟩
  refine ⟨old,L,κ,U,J,J',step,zero,?_,(by simpa only [two] using shape),grades,inc⟩
  intro j lo hi
  obtain rfl : j=1 := by omega
  exact one

end ChaplyginBlowup.Seed
