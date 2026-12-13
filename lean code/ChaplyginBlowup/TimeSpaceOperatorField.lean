import ChaplyginBlowup.L2OperatorField
import ChaplyginBlowup.TimeSobolevSpace
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Action of spatial multiplication operators on Bochner spaces in time. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup.TimeSobolev

variable {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α}

omit [NormedSpace ℝ E] in
private theorem norm_toLp_top_le {f : α → E} (hf : MemLp f ∞ μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top, ← ENNReal.toReal_ofReal hC]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hf.coeFn_toLp, hb] with x hx hn
  rwa [hx]

/-- The actual spatial (L²) multiplier at a fixed time. -/
def spatialCoefficient (A : ℝ → α → E →L[ℝ] F) (hA : ∀ t, MemLp (A t) ∞ μ) (t : ℝ) :
    Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  operatorFieldOnL2 μ ((hA t).toLp (A t))

theorem spatialCoefficient_norm_le (A : ℝ → α → E →L[ℝ] F)
    (hA : ∀ t, MemLp (A t) ∞ μ) (t : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖A t x‖ ≤ C) : ‖spatialCoefficient A hA t‖ ≤ C :=
  (operatorFieldOnL2_norm μ ((hA t).toLp (A t))).trans (norm_toLp_top_le (hA t) hC hb)

theorem spatialCoefficient_norm_sub_le (A : ℝ → α → E →L[ℝ] F)
    (hA : ∀ t, MemLp (A t) ∞ μ) (s t : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖A s x - A t x‖ ≤ C) :
    ‖spatialCoefficient A hA s - spatialCoefficient A hA t‖ ≤ C := by
  have hmem : MemLp (fun x => A s x - A t x) ∞ μ := (hA s).sub (hA t)
  have heq : (hA s).toLp (A s) - (hA t).toLp (A t) = hmem.toLp (fun x => A s x - A t x) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((hA s).toLp (A s)) ((hA t).toLp (A t)),
      (hA s).coeFn_toLp, (hA t).coeFn_toLp, hmem.coeFn_toLp] with x hx hs ht hf
    rw [hx, hf]
    exact congrArg₂ (· - ·) hs ht
  unfold spatialCoefficient
  rw [← map_sub, heq]
  exact (operatorFieldOnL2_norm μ _).trans (norm_toLp_top_le hmem hC hb)

/-- Uniform spatial bounds for coefficient differences give operator-norm
Lipschitz continuity of the corresponding family on spatial (L²). -/
theorem spatialCoefficient_lipschitzOnWith (A : ℝ → α → E →L[ℝ] F)
    (hA : ∀ t, MemLp (A t) ∞ μ) {I : Set ℝ} {L : ℝ≥0}
    (hlip : ∀ s ∈ I, ∀ t ∈ I, ∀ᵐ x ∂μ, ‖A s x - A t x‖ ≤ L * dist s t) :
    LipschitzOnWith L (spatialCoefficient A hA) I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [dist_eq_norm]
  exact spatialCoefficient_norm_sub_le A hA s t (mul_nonneg L.coe_nonneg dist_nonneg)
    (hlip s hs t ht)

/-- Time-dependent spatial operators act on the genuine Bochner (L²) space. -/
theorem spatialCoefficient_memLp_time (A : ℝ → α → E →L[ℝ] F)
    (hA : ∀ t, MemLp (A t) ∞ μ) {T : ℝ}
    (hc : ContinuousOn (spatialCoefficient A hA) (Ioc 0 T))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t ∈ Ioc 0 T, ∀ᵐ x ∂μ, ‖A t x‖ ≤ C) :
    MemLp (spatialCoefficient A hA) ∞ (timeMeasure T) := by
  apply memLp_top_of_bound (hc.aestronglyMeasurable measurableSet_Ioc) C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact spatialCoefficient_norm_le A hA t hC (hb t ht)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The nested multiplier on the actual Bochner (L²) space. -/
def spaceTimeCoefficient {T : ℝ} (A : ℝ → α → E →L[ℝ] F)
    (hA : ∀ t, MemLp (A t) ∞ μ)
    (ht : MemLp (spatialCoefficient A hA) ∞ (timeMeasure T)) :
    TimeL2 T (Lp E 2 μ) →L[ℝ] TimeL2 T (Lp F 2 μ) :=
  operatorFieldOnL2 (timeMeasure T) (ht.toLp _)

theorem spaceTimeCoefficient_ae {T : ℝ} (A : ℝ → α → E →L[ℝ] F)
    (hA : ∀ t, MemLp (A t) ∞ μ)
    (ht : MemLp (spatialCoefficient A hA) ∞ (timeMeasure T))
    (u : TimeL2 T (Lp E 2 μ)) :
    (spaceTimeCoefficient A hA ht u : ℝ → Lp F 2 μ) =ᵐ[timeMeasure T]
      fun t => spatialCoefficient A hA t (u t) := by
  filter_upwards [operatorFieldOnL2_ae (timeMeasure T) (ht.toLp _) u, ht.coeFn_toLp]
    with t h hAeq
  exact h.trans (congrArg (fun L : Lp E 2 μ →L[ℝ] Lp F 2 μ => L (u t)) hAeq)

/-- A pointwise comparison in space and time lifts to the nested Hilbert norm. -/
theorem spaceTimeCoefficient_compare {T : ℝ}
    (A : ℝ → α → E →L[ℝ] F) (B : ℝ → α → E →L[ℝ] G)
    (hA : ∀ t, MemLp (A t) ∞ μ) (hB : ∀ t, MemLp (B t) ∞ μ)
    (htA : MemLp (spatialCoefficient A hA) ∞ (timeMeasure T))
    (htB : MemLp (spatialCoefficient B hB) ∞ (timeMeasure T))
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, ∀ e : E, ‖A t x e‖ ≤ r * ‖B t x e‖)
    (u : TimeL2 T (Lp E 2 μ)) :
    ‖spaceTimeCoefficient A hA htA u‖ ≤ r * ‖spaceTimeCoefficient B hB htB u‖ := by
  apply operatorFieldOnL2_compare (timeMeasure T) _ _ hr _ u
  filter_upwards [h, htA.coeFn_toLp, htB.coeFn_toLp] with t ht ha hb
  rw [ha, hb]
  intro v
  apply operatorFieldOnL2_compare μ _ _ hr _ v
  filter_upwards [ht, (hA t).coeFn_toLp, (hB t).coeFn_toLp] with x hx hax hbx
  rwa [hax, hbx]

end ChaplyginBlowup.TimeSobolev
