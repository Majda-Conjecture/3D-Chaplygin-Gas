import ChaplyginBlowup.LeadingProfileFrameWordCost
import ChaplyginBlowup.ProfilePhysicalFrameTimeWeights

/-! The actual homogeneous leading-wave costs, including the period
cylinder readout before and after the label flow. -/

noncomputable section

open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Finset Ray

def leadingProfileLabelWordCap (CP Δ J w R : ℝ) (p : ℝ≥0∞) (H : ℝ) : ℝ :=
  3*CP*(((1+Δ/R)^(2*w)*J)^(1/p).toReal*H)

/-- Prefactor, derivative exponent and word radius for the same leading
wave's two closed-cylinder norms. The constants `Cg` and `Ct` come from
the fixed shift-cost lemmas. -/
def closedLeadingProfileCylinderWordCosts (Cg Ct A r ρ H L θ frameNorm w R Dpos dY
    Δinv Jinv Δ Jdet H₂ H₀ : ℝ) (N : ℕ) : ℝ × ℝ × ℝ :=
  let C := closedProfileFrameWordCosts Cg A r H L θ frameNorm N
  let AΓ := A+θ*(1+A)
  let rΓ := 2*max r (2*r*(1+3*(1+H)^2*(frameNorm*H)^2))
  let rₗ := 2*(ρ*((Dpos+1)*(4*r)+2)*Real.exp A)
  let s := max rₗ rΓ
  let HB₂ := leadingProfileLabelWordCap C.projection Δinv Jinv w R 2 H₂
  let HB₀ := leadingProfileLabelWordCap C.projection Δinv Jinv 0 R ∞ H₀
  let HB := max HB₂ HB₀
  let AW : ℕ → ℝ := Nat.rec AΓ (fun _ b => b+θ*(1+b))
  let RW : ℕ → ℝ := Nat.rec s (fun _ z => 8*z)
  let HW := HB*(1+3*C.generator*(2:ℝ)^N)^N
  let loss (j : ℕ) := 4*RW j*Real.exp (Ct*(1+AW j)*2^16*(θ⁻¹)^15)
  let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*C.frame*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*C.transport*loss j)))
  let RJ (j : ℕ) := 2*(r*((dY+1)*(4*RW j)+2)*Real.exp (AW j))
  let bound (p : ℝ≥0∞) (w' : ℝ) (j : ℕ) := ((1+Δ/R)^(2*w')*Jdet)^(1/p).toReal*HJ j
  ⟨∑ j ∈ range (N+1), (bound 2 w j+bound ∞ 0 j),max A (∑ j ∈ range (N+1), AW j),
    max r (1+∑ j ∈ range (N+1), RJ j)⟩

end ChaplyginBlowup.Acoustic
