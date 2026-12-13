import ChaplyginBlowup.SoundJetFormula
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Read the state and the right time derivative in the actual velocity
and sound-speed coordinates of the exact Friedrichs limit. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff Topology

namespace ChaplyginBlowup.Acoustic

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

theorem soundTrace_projected_rightDerivative {T : ℝ} (hT : 0 < T)
    (Z : TimeSobolev.Trace T Cᵇ) (D : Icc 0 T → Cᵇ)
    (hD : ∀ t : Icc 0 T, HasDerivWithinAt (TimeSobolev.traceExtension hT.le Z) (D t) (Icc 0 T) t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : AcousticFibre →L[ℝ] E) (u : ℝ → Space → E) (a : E)
    (hU : ∀ (t : Icc 0 T) x, u t x = a+P (Z t x))
    {s : ℝ} (hs : s ∈ Ico 0 T) (x : Space) :
    derivWithin (fun t => u t x) (Ici 0) s = P (D ⟨s,Ico_subset_Icc_self hs⟩ x) := by
  let t : Icc 0 T := ⟨s,Ico_subset_Icc_self hs⟩
  let L := P.comp (BoundedContinuousFunction.evalCLM ℝ x)
  let U := TimeSobolev.traceExtension hT.le Z
  have h : HasDerivWithinAt (fun r => a+L (U r)) (L (D t)) (Icc 0 T) s :=
    (L.hasFDerivAt.comp_hasDerivWithinAt s (hD t)).const_add a
  have hu (r : ℝ) (hr : r ∈ Icc 0 T) : u r x = a+L (U r) := by
    change u r x = a+P (Z (projIcc 0 T hT.le r) x)
    rw [projIcc_of_mem hT.le hr]
    exact hU ⟨r,hr⟩ x
  have hEq := h.congr hu (hu s t.2)
  have hNear : Icc 0 T ∈ 𝓝[Ici 0] s := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hs.2)] with r hr₀ hrT
    exact ⟨hr₀,le_of_lt hrT⟩
  exact (hEq.mono_of_mem_nhdsWithin hNear).derivWithin (uniqueDiffOn_Ici _ s hs.1)

/-- The operator norm of a projected spatial derivative is bounded by
the sum of the norms of its three Cartesian columns. -/
theorem soundSpatialDifferential_project_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : AcousticFibre →L[ℝ] E) (u : Fin 3 → AcousticFibre) :
    ‖P.comp (soundSpatialDifferential u)‖ ≤ ‖P‖*∑ i : Fin 3, ‖u i‖ := by
  apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  intro x
  rw [comp_apply,mul_assoc]
  apply ((P.le_opNorm _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [soundSpatialDifferential_apply,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_smul,mul_comm ‖u i‖]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _))

theorem soundTrace_projected_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : AcousticFibre →L[ℝ] E) (Z : List (Fin 3) → Space → AcousticFibre)
    (hZ : ∀ l x, HasFDerivAt (Z l) (soundSpatialDifferential (fun i => Z (i::l) x)) x)
    (a : E) (x : Space) (l : List (Fin 3)) :
    fderiv ℝ (fun y => a+P (Z l y)) x = P.comp (soundSpatialDifferential (fun i => Z (i::l) x)) :=
  ((P.hasFDerivAt.comp x (hZ l x)).const_add a).fderiv

end ChaplyginBlowup.Acoustic
