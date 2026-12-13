import ChaplyginBlowup.LeadingProfileCylinderWordCost
import ChaplyginBlowup.SoundProfileTimeGradeBudget

/-! Pay the derivative-weight exponent of the actual first wave before
beginning the longitudinal construction. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open Finset

theorem closedLeadingProfileCylinderWordCosts_exponent_le
    {Cg Ct A r ρ H L θ frameNorm w R Dpos dY Δinv Jinv Δ Jdet H₂ H₀ : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hStep : 2*((N:ℝ)+1)*θ ≤ 1) :
    let data := closedLeadingProfileCylinderWordCosts Cg Ct A r ρ H L θ frameNorm w R Dpos dY
      Δinv Jinv Δ Jdet H₂ H₀ N
    1+data.2.1 ≤ ((N:ℝ)+1)*((1+A)*Real.exp 1) := by
  intro data
  let B := A+θ*(1+A)
  let d : ℕ → ℝ := Nat.rec B (fun _ s => s+θ*(1+s))
  have h := transverseProfileExponentSum_le (q := 0) (N := N) hA hθ (Nat.zero_le N) hStep
  change (1:ℝ)+(∑ j ∈ range (N+1), Nat.rec (motive := fun _ => ℝ) (max B B)
    (fun _ s => s+θ*(1+s)) j) ≤ _ at h
  rw [max_self] at h
  have h₁ : 1+A ≤ ((N:ℝ)+1)*((1+A)*Real.exp 1) := by
    have hN : (1:ℝ) ≤ (N:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
    calc
      _ ≤ (1+A)*Real.exp 1 := le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hN
  change 1+max A (∑ j ∈ range (N+1), d j) ≤ _
  rw [add_max]
  exact max_le h₁ h

end ChaplyginBlowup.Acoustic
