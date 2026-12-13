import ChaplyginBlowup.SpatialDifferenceDerivative
import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Bounded spatial derivative families of a measurable path give genuine
time L² fields. The derivatives themselves need no extra time regularity. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

/-- Spatial difference quotients recover measurability of the actual weak
derivative from that of the underlying field. -/
theorem aestronglyMeasurable_of_spatialWeakDerivative {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {e : Space} {u d : α → L²}
    (hu : AEStronglyMeasurable u μ) (hd : ∀ᵐ t ∂μ, IsSpatialWeakDerivative e (u t) (d t)) :
    AEStronglyMeasurable d μ := by
  let h (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hh : Tendsto h atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (show 0 < h n by dsimp only [h]; positivity).ne'⟩
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun t => spatialDifference e (h n) (u t)) μ := by
    have hC : Continuous (spatialDifference (K := K) e (h n)) := by
      change Continuous (fun z : L² => (h n)⁻¹ • (translateSpatialL2 (h n • e) z-z))
      exact (continuous_const (y := (h n)⁻¹)).smul
        ((translateSpatialL2 (E := K) (h n • e)).continuous.sub continuous_id)
    exact hC.comp_aestronglyMeasurable hu
  apply aestronglyMeasurable_of_tendsto_ae atTop hMeas
  filter_upwards [hd] with t ht
  have hlim := (ht.hasDerivAt_translate 0).tendsto_slope_zero
  simpa only [Function.comp_def,zero_add,zero_smul,translateSpatialL2_zero,spatialDifference] using
    hlim.comp hh

/-- The finite physical derivatives on the closed slab admit their own L²
representatives with the same pointwise slice identities. -/
theorem exists_timeL2_finiteSpatialJets {T : ℝ} {m : ℕ} (U : List Space → ℝ → L²)
    (hU₀ : AEStronglyMeasurable (U []) (timeMeasure T))
    (hU : ∀ t ∈ Icc 0 T, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hB : ∀ l : List (Fin 3), l.length ≤ m → ∃ B : ℝ, ∀ t ∈ Icc 0 T, ‖U (l.map axis) t‖ ≤ B) :
    ∃ V : ∀ l : List (Fin 3), l.length ≤ m → TimeL2 T L²,
      ∀ l hl, (V l hl : ℝ → L²) =ᵐ[timeMeasure T] U (l.map axis) := by
  let τ := timeMeasure T
  let _ : IsFiniteMeasure τ := ⟨by simp [τ,timeMeasure,Real.volume_Ioc]⟩
  have ht : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))).mono
      (fun _ h => Ioc_subset_Icc_self h)
  have hMeas (l : List (Fin 3)) (hl : l.length ≤ m) : AEStronglyMeasurable (U (l.map axis)) τ := by
    induction l with
    | nil => exact hU₀
    | cons e l ih =>
      have hl' : l.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
      exact aestronglyMeasurable_of_spatialWeakDerivative (ih hl'.le)
        (ht.mono fun t hs => hU t hs (l.map axis) (axis e) (by simpa only [List.length_map] using hl'))
  have hMem (l : List (Fin 3)) (hl : l.length ≤ m) : MemLp (U (l.map axis)) 2 τ := by
    obtain ⟨B,hB⟩ := hB l hl
    exact MemLp.of_bound (hMeas l hl) B (ht.mono hB)
  exact ⟨fun l hl => (hMem l hl).toLp (U (l.map axis)),fun l hl => (hMem l hl).coeFn_toLp⟩

end ChaplyginBlowup.TimeSobolev
