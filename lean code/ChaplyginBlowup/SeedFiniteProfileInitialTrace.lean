import ChaplyginBlowup.SeedFiniteProfileFamilyOnPreparedSlab

/-! The finite recursion at the initial time in the seed Sobolev estimate.
At the old index the newly inserted mean and transverse solutions have zero
data. Every later longitudinal coefficient is therefore exactly the primitive
computed when that index first appeared. -/
noncomputable section
open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

private theorem initialTrace_update_at_old_index (V : ℕ → SoundProfile) (n j : ℕ)
    (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space) (P : SoundProfile)
    (hL : ∀ x, L (0,x) = 0) (hκ : ∀ x θ, κ ((0,x),θ) = 0) (hj : j ≤ n) (x : Space) (θ : ℝ) :
    Function.update (Function.update V n (fun w => V n w+L w.1+(κ w,0))) (n+1) P j ((0,x),θ)
      = V j ((0,x),θ) := by
  rw [Function.update_of_ne (show j ≠ n+1 by omega)]
  by_cases he : j = n
  · subst j
    simp [hL,hκ]
  · rw [Function.update_of_ne he]

variable {T p : ℝ} {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {initial V : ℕ → SoundProfile} {N : ℕ}

theorem FiniteProfileConstruction.initial_pair_trace (h : FiniteProfileConstruction T p Z m initial N V) :
    2 ≤ N ∧ ∀ j ≤ 2, ∀ x θ, V j ((0,x),θ) = initial j ((0,x),θ) := by
  induction h with
  | initialPair => exact ⟨le_rfl,fun _ _ _ _ => rfl⟩
  | @next n V prev F L κ P K K' hK hK' hF hL hData hSource hMean hOff hZero hEq ih =>
    refine ⟨ih.1.trans (Nat.le_succ n),fun j hj x θ => ?_⟩
    exact (initialTrace_update_at_old_index V n j L κ P hData hZero (hj.trans ih.1) x θ).trans
      (ih.2 j hj x θ)

theorem FiniteProfileConstruction.initial_longitudinal_step (h : FiniteProfileConstruction T p Z m initial N V) :
    ∀ k, 2 ≤ k → k < N →
      ∃ (before : ℕ → SoundProfile) (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
        (P : SoundProfile) (K K' : Set Space),
        FiniteProfileConstruction T p Z m initial k before ∧
        IsCompact K ∧ IsCompact K' ∧ ClosedProfileStepEquations T p k Z L m before κ P K K' ∧
        ∀ x θ, V (k+1) ((0,x),θ) = P ((0,x),θ) := by
  induction h with
  | initialPair => intro k hk hk'; omega
  | @next n V prev F L κ P K K' hK hK' hF hL hData hSource hMean hOff hZero hEq ih =>
    intro k hk hk'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hkn | rfl
    · obtain ⟨old,B,a,Q,J,J',hist,hJ,hJ',hQ,hTrace⟩ := ih k hk hkn
      exact ⟨old,B,a,Q,J,J',hist,hJ,hJ',hQ,fun x θ =>
        (initialTrace_update_at_old_index V n _ L κ P hData hZero hkn x θ).trans (hTrace x θ)⟩
    · exact ⟨V,L,κ,P,K,K',prev,hK,hK',hEq,fun x θ => by simp⟩

/-- The two Mach grades are interchanged by the actual inverse at every
later initial order: the scalar remainder feeds velocity and vice versa. -/
theorem FiniteProfileConstruction.initial_longitudinal_primitive (h : FiniteProfileConstruction T p Z m initial N V)
    (hT : 0 ≤ T) {k : ℕ} (hk : 2 ≤ k) (hkN : k < N) :
    ∃ (before : ℕ → SoundProfile) (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
      (R : SoundProfile) (support : Set Space),
      FiniteProfileConstruction T p Z m initial k before ∧
      IsCompact support ∧ (∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ support, ∀ θ, R ((t,x),θ) = 0) ∧
      ContDiffOn ℝ ∞ R ((Icc 0 T ×ˢ univ) ×ˢ univ) ∧
      (∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) ∧
      EqOn R (fun e =>
        let U (w : SpaceTime × ℝ) := before k w+L w.1+(κ w,0)
        let W := L e.1+before k e
        profileLinearized Z U e+profileKnownForce k (m e.1) before e+
          (⟪m e.1,W.fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0))
        ((Ioo 0 T ×ˢ univ) ×ˢ univ) ∧
      ∀ x θ, V (k+1) ((0,x),θ) = -phaseAcousticInverse (Z (0,x)).snd (m (0,x))
        (normalizedPrimitive p (fun s => R ((0,x),s)) θ) := by
  obtain ⟨old,L,κ,P,K,K',hist,_,hK',step,hTrace⟩ := h.initial_longitudinal_step k hk hkN
  obtain ⟨_,_,Rt,R,_,hR,_,hEq,_,hMean,_,hOff,_,hP⟩ := step
  exact ⟨old,L,κ,R,K',hist,hK',hOff,hR,hMean,hEq,fun x θ =>
    (hTrace x θ).trans (hP ((0,x),θ) ⟨⟨⟨le_rfl,hT⟩,mem_univ x⟩,mem_univ θ⟩)⟩

end ChaplyginBlowup.Seed
