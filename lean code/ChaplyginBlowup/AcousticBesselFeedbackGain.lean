import ChaplyginBlowup.AcousticSobolevWeakProduct

/-! The terms left after extracting the material derivative from the
weighted acoustic feedback gain one actual spatial Sobolev order. -/

noncomputable section

open MeasureTheory TemperedDistribution ContinuousLinearMap LineDeriv
open scoped SchwartzMap LineDeriv Laplacian ENNReal

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)

def gradientBesselRemainder (v : Fin 3 → Space → ℂ) (z : Dist)
    (q : Fin 3 → Dist) (r : Dist) (i : Fin 3) : Dist :=
  physicalBesselDist (q i)+
    (-advectionDist (fun j => partialCoeff (axis i) (v j)) (physicalBesselDist z)+
      ∂_{axis i} (advectionDist v (physicalBesselDist z)-
        physicalBesselDist (advectionDist v z)))+
    ∂_{axis i} (physicalBesselDist r)

def divergenceBesselRemainder (v : Fin 3 → Space → ℂ) (y : Dist)
    (q H : Fin 3 → Dist) : Dist :=
  let Dq := ∑ i : Fin 3, ∂_{axis i} (q i)
  physicalBesselDist y+
    (advectionDist v (physicalBesselDist Dq)-physicalBesselDist (advectionDist v Dq)-
      physicalBesselDist
        (∑ i : Fin 3, advectionDist (fun j => partialCoeff (axis i) (v j)) (q i)))+
    physicalBesselDist (∑ i : Fin 3, ∂_{axis i} (H i))

theorem gradientBesselRemainder_memSobolev (n : ℕ) {v : Fin 3 → Space → ℂ}
    {z r : Dist} {q : Fin 3 → Dist}
    (hv : ∀ j, boundedSobolevCoefficient (n+3) (v j))
    (hz : MemSobolev (n:ℝ) 2 z) (hq : ∀ i, MemSobolev (n:ℝ) 2 (q i))
    (hr : MemSobolev (n:ℝ) 2 r) (i : Fin 3) :
    MemSobolev ((n:ℝ)+1) 2 (gradientBesselRemainder v z q r i) := by
  have hB := (physicalBesselDist_memSobolev (hq i)).mono (show (n:ℝ)+1 ≤ (n:ℝ)+2 by linarith)
  exact (hB.add (memSobolev_material_gradient_bessel_remainder n hz hv i)).add
    (physicalBesselDist_lineDeriv_memSobolev (d := axis i) hr)

theorem divergenceBesselRemainder_memSobolev (n : ℕ) {v : Fin 3 → Space → ℂ}
    {y : Dist} {q H : Fin 3 → Dist}
    (hv : ∀ j, boundedSobolevCoefficient (n+2) (v j))
    (hy : MemSobolev (n:ℝ) 2 y) (hq : ∀ i, MemSobolev (n:ℝ) 2 (q i))
    (hH : ∀ i, MemSobolev (n:ℝ) 2 (H i)) :
    MemSobolev ((n:ℝ)+1) 2 (divergenceBesselRemainder v y q H) := by
  have hB := (physicalBesselDist_memSobolev hy).mono (show (n:ℝ)+1 ≤ (n:ℝ)+2 by linarith)
  have hC := memSobolev_advection_physicalBesselDist_commutator n hv
    (physicalBesselDist_divergence_memSobolev hq)
  have hA : MemSobolev ((n:ℝ)-1) 2
      (∑ i : Fin 3, advectionDist (fun j => partialCoeff (axis i) (v j)) (q i)) := by
    apply memSobolev_finset_sum
    intro i _
    have h : ∀ j, boundedSobolevCoefficient (n+1) (partialCoeff (axis i) (v j)) :=
      fun j J hJ => hv j (i::J) (by simpa only [List.length_cons] using Nat.succ_le_succ hJ)
    exact memSobolev_advectionDist n h (hq i)
  have hD := physicalBesselDist_memSobolev hA
  rw [show ((n:ℝ)-1)+2 = (n:ℝ)+1 by ring] at hD
  exact (hB.add (hC.sub hD)).add (physicalBesselDist_divergence_memSobolev hH)

end ChaplyginBlowup.Sobolev
