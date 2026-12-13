import ChaplyginBlowup.SeedConsecutiveIncomingOnSameHistory
import ChaplyginBlowup.SeedMeanInputsFromPhysicalProfiles

/-! In the mean equation at n+1 the velocity factor can come from the
new incoming profile. Every differentiated scalar factor belongs to a
completed index at most n. This distinction retains the weaker undifferentiated
scalar spatial L² grade in the manuscript. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem mean_source_inputs_on_successor_prefix {T X μ Hm Rm : ℝ}
    (hT : 0 < T) (hX : 2 ≤ X) (hμ : 0 ≤ μ) (hM : 0 ≤ Hm) (hR : 0 ≤ Rm)
    (q b n : ℕ) (hn : 1 ≤ n) (m : SpaceTime → Space) (V next : ℕ → SoundProfile)
    (U : SoundProfile) (t : Icc (0:ℝ) T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let H := 1+Hm+Rm+16*(X^q)^2+16*X^q
    let size (j : ℕ) (l : List (Fin 3)) := X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
    (∀ p, 1 ≤ p → p ≤ n → next p = V p) → EqOn U (next (n+1)) Ω →
    (∀ p, 1 ≤ p → p ≤ n+1 → ContDiffOn ℝ ∞ (next p) Ω) →
    (∀ i ≤ b, SpatialGevreySup (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) m (t,x))
      (Hm*μ^(if i=0 then 0 else 1 : ℕ)) Rm) →
    (∀ p, 1 ≤ p → p ≤ n → ∀ i ≤ b, ∀ j l,
      ProfileMixedBounds (profileMixedJet T (fun e => (V p e).fst) t i j l)
        (μ^(if i=0 then 1 else 2 : ℕ)*size j l)) →
    (∀ i ≤ b, ∀ j l, ProfileMixedBounds (profileMixedJet T (fun e => (U e).fst) t i j l)
      (μ^(if i=0 then 1 else 2 : ℕ)*size j l)) →
    (∀ p, 1 ≤ p → p ≤ n → ∀ i ≤ b, ∀ l y,
      ‖profileMixedJet T (fun e => (V p e).snd) t i 0 l y‖ ≤ μ^2*size 0 l) →
    (∀ p, 1 ≤ p → p ≤ n → ∀ i ≤ b, ∀ j l, 0 < j+l.length →
      ProfileMixedBounds (profileMixedJet T (fun e => (V p e).snd) t i j l) (μ^2*size j l)) →
    ∀ θ, MeanSourceTimeInputs T μ H H (n+1) b t m next θ := by
  intro S Ω H size past current reg normal v incoming value derivative
  have eq : EqOn (fun e => (U e).fst) (fun e => (next (n+1) e).fst) Ω :=
    fun _ he => congrArg Prod.fst (current he)
  apply mean_source_inputs_of_physical_profiles hT hX hμ hM hR q b (n+1) (by omega) m next t reg normal
  · intro p hp top i hi j l
    by_cases old : p ≤ n
    · rw [past p hp old]
      exact v p hp old i hi j l
    · have same : p = n+1 := by omega
      subst p
      rw [← profileMixedJet_congr_on_slab eq t i j l]
      exact incoming i hi j l
  · intro p hp top i hi l y
    rw [past p hp (by omega)]
    exact value p hp (by omega) i hi l y
  · intro p hp top i hi j l pos
    rw [past p hp (by omega)]
    exact derivative p hp (by omega) i hi j l pos

end ChaplyginBlowup.Seed
