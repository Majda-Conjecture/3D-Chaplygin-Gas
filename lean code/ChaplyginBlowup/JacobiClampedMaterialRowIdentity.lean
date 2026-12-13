import ChaplyginBlowup.ClampedCoefficientTime
import ChaplyginBlowup.AcousticJacobiBesselValue

/-! The true material-rate coefficients in the fixed Jacobi double
source are unchanged when the time variable is clamped outside the slab. -/

noncomputable section

open Set
open scoped Topology

namespace ChaplyginBlowup.Acoustic

/-- Forming the material row from the clamped background gives the
original physical row throughout the open cylinder. -/
theorem jacobiBesselMaterialRow_clampTime_eq_on_openSlab {T : ℝ} (hT : 0 ≤ T)
    (a R : ℝ) (v : SpaceTime → Space) (i : Fin 3) (j : Bool × Fin 3) :
    let row (w : SpaceTime → Space) (t : ℝ) (x : Space) :=
      (jacobiBesselValueCoefficient a R w i j (t,x) : ℂ)
    let rate (w : SpaceTime → Space) (z : SpaceTime) :=
      ((directional (1,0) (jacobiBesselValueCoefficient a R w i j) z : ℝ) : ℂ) +
      ∑ k : Fin 3, Sobolev.partialCoeff (axis k) (row w z.1) z.2 * (w z k : ℂ)
    EqOn (rate (v ∘ clampTime hT)) (rate v) (Ioo 0 T ×ˢ (univ : Set Space)) := by
  intro row rate
  let O := Ioo 0 T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have he : EqOn (jacobiBesselValueCoefficient a R (v ∘ clampTime hT) i j)
      (jacobiBesselValueCoefficient a R v i j) O := by
    intro z hz
    rw [jacobiBesselValueCoefficient_clampTime hT]
    change jacobiBesselValueCoefficient a R v i j (clampTime hT z) = _
    rw [clampTime_eq_of_mem hT (Ioo_subset_Icc_self hz.1)]
  intro z hz
  have hRow : row (v ∘ clampTime hT) z.1 = row v z.1 := by
    funext y
    exact congrArg Complex.ofReal (he (x := (z.1,y)) ⟨hz.1,mem_univ y⟩)
  have hv : (v ∘ clampTime hT) z = v z :=
    congrArg v (clampTime_eq_of_mem hT (Ioo_subset_Icc_self hz.1))
  have hTime := directional_congr hO (1,0) he hz
  simp only [rate,hTime,hRow,hv]

end ChaplyginBlowup.Acoustic
