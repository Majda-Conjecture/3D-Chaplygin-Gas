import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Commute the true time derivative and the Cartesian derivative.
This is the uniform slope argument from
TorusEuler/EndpointJointWordRegularity.lean at revision
fd3a1588967810b9abe42a1dcf46ee662d6434e2, applied to the physical acoustic jets. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Acoustic

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 6900000 in
theorem hasFDerivAt_soundTimeJet_spatial {T : ℝ} (hT : 0 < T)
    (Z : List (Fin 3) → TimeSobolev.Trace T Cᵇ)
    (D : List (Fin 3) → Icc (0:ℝ) T → Cᵇ)
    (hZ : ∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x)
    (hD : ∀ l t, HasDerivWithinAt (TimeSobolev.traceExtension hT.le (Z l)) (D l t) (Icc 0 T) t)
    (l : List (Fin 3)) (t : Icc (0:ℝ) T) (x : Space) :
    HasFDerivAt (D l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => D (i::l) t x)) x := by
  let I := Icc (0:ℝ) T
  let L := 𝓝[I \ {(t:ℝ)}] (t:ℝ)
  letI : NeBot L := accPt_principal_iff_nhdsWithin.mp ((uniqueDiffOn_Icc hT t t.2).accPt)
  let Q (s : ℝ) (j : List (Fin 3)) :=
    (s-(t:ℝ))⁻¹ • (Z j (projIcc 0 T hT.le s)-Z j t)
  have hQ (j : List (Fin 3)) : Tendsto (fun s => Q s j) L (𝓝 (D j t)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hD j t)
    have hSlope : slope (TimeSobolev.traceExtension hT.le (Z j)) (t:ℝ) = fun s => Q s j := by
      funext s
      rw [slope_def_module]
      simp only [Q,TimeSobolev.traceExtension,projIcc_of_mem hT.le t.2]
    rw [hSlope] at h
    exact h
  refine hasFDerivAt_of_uniform_soundSpatialJets Q (fun j => D j t) hQ ?_ l x
  intro s j y
  let a := (s-(t:ℝ))⁻¹
  let s' := projIcc 0 T hT.le s
  change HasFDerivAt (fun z => a • (Z j s' z-Z j t z))
    (soundSpatialDifferential (fun i => a • (Z (i::j) s' y-Z (i::j) t y))) y
  have he : a • (soundSpatialDifferential (fun i => Z (i::j) s' y)-
      soundSpatialDifferential (fun i => Z (i::j) t y)) =
      soundSpatialDifferential (fun i => a • (Z (i::j) s' y-Z (i::j) t y)) :=
    soundSpatialDifferential_eq_of_axes _ _ (fun i => by
      simp only [smul_apply,sub_apply,soundSpatialDifferential_axis])
  rw [← he]
  exact ((hZ j s' y).sub (hZ j t y)).const_smul a

end ChaplyginBlowup.Acoustic
