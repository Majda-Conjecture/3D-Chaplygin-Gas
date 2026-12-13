import ChaplyginBlowup.SeedFiniteProfileFamilyOnPreparedSlab

/-! Recover the actual mean, mean source, and transverse correction at each
completed index. The compact set for the mean also contains the source,
by the closed-slab physical equation. -/
noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

variable {T p : ℝ} {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {initial V : ℕ → SoundProfile} {N : ℕ}

private theorem meanSource_off_compact {K : Set Space} {L F : SpaceTime → SoundState} (hK : IsCompact K) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    EqOn (soundJetLinearizationWithin S Z L) F S →
    (∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ K, L (t,x) = 0) →
    ∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ K, F (t,x) = 0 := by
  intro S hEq hOff t ht x hx
  have hz : (t,x) ∈ S := ⟨ht,mem_univ x⟩
  have hNx : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hx
  have hNear : ∀ᶠ y : SpaceTime in 𝓝[S] (t,x), y.2 ∉ K :=
    mem_nhdsWithin_of_mem_nhds ((continuous_snd.continuousAt (x := (t,x))).preimage_mem_nhds hNx)
  have he : L =ᶠ[𝓝[S] (t,x)] fun _ => (0:SoundState) := by
    filter_upwards [self_mem_nhdsWithin,hNear] with y hy hyo
    exact hOff y.1 hy.1 y.2 hyo
  rw [← hEq hz]
  simp only [soundJetLinearizationWithin,soundJetResidual,he.fderivWithin_eq_of_mem hz,
    fderivWithin_const_apply,hOff t ht x hx,zero_apply,map_zero,LinearMap.zero_apply,add_zero]

theorem FiniteProfileConstruction.completed_step_with_prefix
    (h : FiniteProfileConstruction T p Z m initial N V) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ∀ k : ℕ, 2 ≤ k → k < N →
      ∃ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState)
        (κ : SpaceTime × ℝ → Space) (P : SoundProfile) (K K' : Set Space),
        FiniteProfileConstruction T p Z m initial k before ∧
        V k = (fun e => before k e+L e.1+(κ e,0)) ∧
        ContDiffOn ℝ ∞ L S ∧ (∀ x, L (0,x) = 0) ∧ (∀ x θ, κ ((0,x),θ) = 0) ∧
        EqOn (soundJetLinearizationWithin S Z L) F S ∧
        EqOn F (fun z => -averageOf p (fun θ => profileKnownForce k (m z) before (z,θ)+
          (⟪m z,(before k (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O ∧
        IsCompact K ∧ IsCompact K' ∧ ContDiffOn ℝ ∞ F S ∧
        (∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ K, F (t,x) = 0) ∧
        (∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ K, L (t,x) = 0) ∧
        ClosedProfileStepEquations T p k Z L m before κ P K K' ∧
        (∀ j < k, V j = before j) ∧ ∀ x θ, V (k+1) ((0,x),θ) = P ((0,x),θ) := by
  intro S O
  induction h with
  | initialPair => intro k hk hkN; omega
  | @next n W prev F L κ P K K' hK hK' hF hL hData hSource hMean hOff hZero hEq ih =>
    intro k hk hkN
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkN with hkn | rfl
    · obtain ⟨old,F',L',κ',P',J,J',chain,hVk,hL',init,κzero,mean,src,hJ,hJ',hF',off,offL,eq,early,trace⟩ := ih k hk hkn
      refine ⟨old,F',L',κ',P',J,J',chain,?_,hL',init,κzero,mean,src,hJ,hJ',hF',off,offL,eq,?_,?_⟩
      · rw [Function.update_of_ne (show k ≠ n+1 by omega),Function.update_of_ne hkn.ne,hVk]
      · intro j hj
        rw [Function.update_of_ne (show j ≠ n+1 by omega),Function.update_of_ne (show j ≠ n by omega),early j hj]
      · intro x θ
        rw [Function.update_of_ne (show k+1 ≠ n+1 by omega)]
        by_cases he : k+1 = n
        · rw [he,Function.update_self]
          have hx := trace x θ
          rw [he] at hx
          simpa [hData,hZero,(show ((0:Space),(0:ℝ)) = (0:SoundState) from rfl)] using hx
        · rw [Function.update_of_ne he]
          exact trace x θ
    · refine ⟨W,F,L,κ,P,K,K',prev,by simp,hL,hData,hZero,hMean,hSource,hK,hK',hF,
        meanSource_off_compact (Z := Z) hK hMean hOff,hOff,hEq,?_,fun x θ => by simp⟩
      intro j hj
      rw [Function.update_of_ne (show j ≠ k+1 by omega),Function.update_of_ne hj.ne]

theorem FiniteProfileConstruction.completed_step_decomposition
    (h : FiniteProfileConstruction T p Z m initial N V) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ∀ k : ℕ, 2 ≤ k → k < N →
      ∃ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState)
        (κ : SpaceTime × ℝ → Space) (P : SoundProfile) (K K' : Set Space),
        FiniteProfileConstruction T p Z m initial k before ∧
        V k = (fun e => before k e+L e.1+(κ e,0)) ∧
        ContDiffOn ℝ ∞ L S ∧ (∀ x, L (0,x) = 0) ∧ (∀ x θ, κ ((0,x),θ) = 0) ∧
        EqOn (soundJetLinearizationWithin S Z L) F S ∧
        EqOn F (fun z => -averageOf p (fun θ => profileKnownForce k (m z) before (z,θ)+
          (⟪m z,(before k (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O ∧
        IsCompact K ∧ IsCompact K' ∧ ContDiffOn ℝ ∞ F S ∧
        (∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ K, F (t,x) = 0) ∧
        (∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ K, L (t,x) = 0) ∧
        ClosedProfileStepEquations T p k Z L m before κ P K K' := by
  intro S O k hk hkN
  obtain ⟨before,F,L,κ,P,K,J,chain,eq,sm,init,zero,mean,src,hK,hJ,hF,off,offL,step,_,_⟩ :=
    h.completed_step_with_prefix k hk hkN
  exact ⟨before,F,L,κ,P,K,J,chain,eq,sm,init,zero,mean,src,hK,hJ,hF,off,offL,step⟩

end ChaplyginBlowup.Seed
