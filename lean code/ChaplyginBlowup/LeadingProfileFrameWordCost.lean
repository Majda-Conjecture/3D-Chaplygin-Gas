import ChaplyginBlowup.ProfileClosedGramUniformOfActualFlow

/-! The explicit costs of the four measured frame coefficients in the
homogeneous leading-wave equation. -/

noncomputable section

namespace ChaplyginBlowup.Ray

open Finset

structure ClosedProfileFrameWordCosts where
  frame : ℝ
  projection : ℝ
  generator : ℝ
  transport : ℝ

/-- Evaluate the original Gram and transport word costs on the common
weight used for the actual first wave. -/
def closedProfileFrameWordCosts (Cs A r H L θ frameNorm : ℝ) (N : ℕ) :
    ClosedProfileFrameWordCosts :=
  let Hq := frameNorm*H
  let Kf := 1+H
  let radius := 2*r*(1+3*Kf^2*Hq^2)
  let Ci := 2*Kf^2
  let Lp := max L (1+9*Ci*(6*Hq^2*((N:ℝ)+1)))
  let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
  let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
  let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
  let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
  let Acap (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
  let ρ := 2*max r radius
  let cost (C : ℕ → ℝ) (shift : ℕ) := ∑ j ∈ range (N+1),
    C j*ρ^(j+shift)*Real.exp (Cs*(1+A)*(1+(↑(j+shift):ℝ))^16*(θ⁻¹)^15)
  ⟨cost (fun k => Hq*profileTimeFactor L k) 0,cost Pcap 0,cost Bcap 1,cost Acap 0⟩

/-- At time grade zero the frame and generator sums have one term.
The only extra spatial grade is the generator's original first derivative. -/
theorem closedProfileFrameWordCosts_zero (Cs A r H L frameNorm : ℝ) :
    let Hq := frameNorm*H
    let Kf := 1+H
    let ρ := 2*max r (2*r*(1+3*Kf^2*Hq^2))
    let B := closedProfileFrameWordCosts Cs A r H L 1 frameNorm 0
    B.frame = Hq*Real.exp (Cs*(1+A)) ∧
      B.generator = (36*Kf^2*Hq^2)*ρ*Real.exp (Cs*(1+A)*(2:ℝ)^16) := by
  intro Hq Kf ρ B
  constructor
  · simp [B,closedProfileFrameWordCosts,profileTimeFactor,Hq]
  · simp [B,closedProfileFrameWordCosts,profileTimeFactor,Hq,Kf,ρ]
    ring_nf

end ChaplyginBlowup.Ray
