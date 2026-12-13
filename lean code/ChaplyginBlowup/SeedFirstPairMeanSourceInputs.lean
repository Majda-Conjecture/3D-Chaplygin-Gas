import ChaplyginBlowup.SeedMeanInputsFromPhysicalProfiles

/-! For the first mean equation the preceding family consists exactly of
the leading profile (whose scalar is zero) and the incoming P₂. Recover
all of its source inputs from the mixed estimates for these two profiles. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

private theorem word_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) (l : List X) : orderedDerivativeWithin S l (0 : X → ℝ) = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    funext z
    change fderivWithin ℝ (orderedDerivativeWithin S l (0 : X → ℝ)) S z e = 0
    rw [ih,fderivWithin_zero]
    rfl

private theorem mixed_zero (T t : ℝ) (i j : ℕ) (l : List (Fin 3)) :
    profileMixedJet T (0 : SpaceTime × ℝ → ℝ) t i j l = 0 := by
  funext y
  simp only [profileMixedJet,word_zero,Pi.zero_apply]
  exact congrFun (orderedDerivative_zero (E := ℝ) (l.map axis)) y.1

theorem first_pair_mean_source_inputs {T X μ Hm Rm : ℝ} (hT : 0 < T) (hx : 2 ≤ X)
    (hμ : 0 ≤ μ) (hM : 0 ≤ Hm) (hR : 0 ≤ Rm) (k b : ℕ) (m : SpaceTime → Space)
    (U : ℕ → SoundProfile) (t : Icc (0:ℝ) T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let R := X^k
    let H := 1+Hm+Rm+16*R^2+16*R
    ContDiffOn ℝ ∞ (U 1) Ω → ContDiffOn ℝ ∞ (U 2) Ω →
    (∀ e, (U 1 e).snd = 0) →
    (∀ i ≤ b, SpatialGevreySup (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) m (t,x))
      (Hm*μ^(if i = 0 then 0 else 1)) Rm) →
    (∀ i ≤ b, ∀ j (l : List (Fin 3)),
      let A := μ^(if i = 0 then 1 else 2 : ℕ)*(X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)
      ProfileMixedBounds (profileMixedJet T (fun e => (U 1 e).fst) t i j l) A ∧
      ProfileMixedBounds (profileMixedJet T (fun e => (U 2 e).fst) t i j l) A) →
    ∀ θ, MeanSourceTimeInputs T μ H H 2 b t m U θ := by
  intro S Ω R H sm₁ sm₂ silent gm budget
  have u₀ : (fun e => (U 1 e).snd) = (0 : SpaceTime × ℝ → ℝ) := funext silent
  have r₀ := (zero_lt_two.trans_le hx).le
  have amount (j : ℕ) (l : List (Fin 3)) :
      0 ≤ μ^2*(X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2) := by positivity
  have zeroBounds {A : ℝ} (hA : 0 ≤ A) : ProfileMixedBounds (0 : Space × ℝ → ℝ) A := by
    refine ⟨fun y => by simpa using hA,fun θ => ⟨MemLp.zero,by simpa using hA⟩,MemLp.zero,?_⟩
    simpa using (mul_nonneg (Real.sqrt_nonneg period) hA)
  apply mean_source_inputs_of_physical_profiles hT hx hμ hM hR k b 2 (by decide) m U t
  · intro p hp hp'
    rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
    · exact sm₁
    · exact sm₂
  · exact gm
  · intro p hp hp' i hi j l
    rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
    · exact (budget i hi j l).1
    · exact (budget i hi j l).2
  · intro p hp hp' i hi l y
    obtain rfl : p = 1 := by omega
    rw [u₀,mixed_zero]
    simpa only [Pi.zero_apply,norm_zero] using amount 0 l
  · intro p hp hp' i hi j l hjl
    obtain rfl : p = 1 := by omega
    rw [u₀,mixed_zero]
    exact zeroBounds (amount j l)

end ChaplyginBlowup.Seed
