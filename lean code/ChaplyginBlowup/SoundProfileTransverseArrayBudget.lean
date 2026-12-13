import ChaplyginBlowup.SoundProfileTransverseForcingEnvelope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The actual forcing, historical inverse and forward propagation
costs in the finite transverse solve. -/

noncomputable section

open Finset
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

/-- Propagation, history and return to the physical frame in the transverse solve. -/
def closedTransverseGeometryArrayBudget (Cg Cm T s w Rw Δ Jdet d a r H L θ Kh Lv Jprop frameNorm H₂ H₀ rf : ℝ)
    (N : ℕ) : ℝ × ℝ × ℝ :=
  let Kf := 1+H
  let q := N-1
  let A₀ := a+θ*(1+a)
  let AforceAt : ℕ → ℝ := Nat.rec A₀ (fun _ a => a+θ*(1+a))
  let Aforce := AforceAt q
  let Hq := frameNorm*H
  let rGram := 2*r*(1+3*Kf^2*Hq^2)
  let Ci := 2*Kf^2
  let Lp := max L (1+9*Ci*(6*Hq^2*((N:ℝ)+1)))
  let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
  let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
  let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
  let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
  let Acap (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
  let ρ := 2*max r rGram
  let cost (C : ℕ → ℝ) (o : ℕ) := ∑ j ∈ range (N+1),
    C j*ρ^(j+o)*Real.exp (Cg*(1+a)*(1+(↑(j+o):ℝ))^16*(θ⁻¹)^15)
  let Cq := cost (fun k => Hq*profileTimeFactor L k) 0
  let Cq₁ := cost (fun k => Hq*profileTimeFactor L k) 1
  let Cp := cost Pcap 0
  let Cb := cost Bcap 1
  let Cv := cost Acap 0
  let A := max (a+θ*(1+a)) Aforce
  let rUse := max r ρ
  let coercivity := (1-Kh*(s/Real.pi)^2)/(Kf^2*(1+(s/Real.pi)*Lv)^2)
  let Amax := 2*Kf*(Hq*weight 1 a r)
  let Kbase := 2*Real.sqrt s*(1+Amax*((s/Real.pi)*Hq^2/coercivity))
  let D₀ := 1+Kbase*(Real.sqrt s*Amax)
  let K₀ := (1+Jprop)*max (max 1 D₀) (2*(Kbase*Real.sqrt s+(T-s)))
  let CP := 6*Kf^2*Cq
  let radius := 2*max (max (16*rUse*(1+3*Kf^2*Cq^2)) rf) 0*(1+K₀*(6*CP*Cq₁))
  let Hhom := 2*K₀*(6*CP*(H₂+H₀))
  let sMix := max rUse (max rf radius)
  let Fb := (2:ℝ)^N*(3*Cp*(H₂+H₀))
  let HW := (Fb+Hhom)*(1+3*Cb*(2:ℝ)^N)^N
  let A' : ℕ → ℝ := Nat.rec A (fun _ a => a+θ*(1+a))
  let R' : ℕ → ℝ := Nat.rec sMix (fun _ r => 8*r)
  let loss (j : ℕ) := 4*R' j*Real.exp (Cm*(1+A' j)*2^16*(θ⁻¹)^15)
  let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*Cq*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*Cv*loss j)))
  let Rout (j : ℕ) := 2*(rUse*((d+1)*(4*R' j)+2)*Real.exp (A' j))
  let mul₂ := ((1+Δ/Rw)^(2*w)*Jdet)^(1/(2:ℝ≥0∞)).toReal
  let Dκ := ∑ j ∈ range (N+1), (mul₂*HJ j+HJ j)
  let Aκ := ∑ j ∈ range (N+1), A' j
  let rκ := 1+∑ j ∈ range (N+1), Rout j
  (Dκ,Aκ,rκ)
/-- The prefactor, differentiated exponent and radius of the same
closed transverse profile. -/
def closedTransverseProfileArrayBudget (Cg Cm Cs Cv Cp T s w Rw Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv
      Peak Kh Lv Jprop frameNorm : ℝ) (N n : ℕ) (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ) :
    ℝ × ℝ × ℝ :=
  let C := closedTransverseForcingArrayBudget Cs Cv Cp a r θ ρpos Dpos Δinv Jinv w Rw Peak N n Hv Hb Hc Hi Hm Hu
  closedTransverseGeometryArrayBudget Cg Cm T s w Rw Δ Jdet d a r H L θ Kh Lv Jprop frameNorm C.1 C.2.1 C.2.2 N


end ChaplyginBlowup.Acoustic
