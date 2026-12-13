import ChaplyginBlowup.WeightedPhysicalDerivativeL2
import ChaplyginBlowup.SobolevCoordinateRepresentativeIdentity
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.CoordinateJetNorm
import ChaplyginBlowup.SpatialSobolevTraceBounds
import ChaplyginBlowup.SpatialWeakTranslationOperator
import ChaplyginBlowup.AcousticSymmetricCoefficient

/-! The same closed Sobolev representative supplies the weighted
physical spatial derivatives that drive the complete particle flow. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option maxHeartbeats 13000000 in
theorem weightedPhysicalJetBounds_of_sobolevTrace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T a R : ℝ} (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (z : Icc (0:ℝ) T → Space → E) (hz : ∀ t, Continuous (z t))
    (hRep : ∀ t, (U [] t : Space → E) =ᵐ[volume] fun x => conjugatingWeight a R x • z t x)
    (q : ℕ) (t : Icc (0:ℝ) T) :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    MemLp (iteratedFDeriv ℝ q (z t)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ q (z t)) 2 μ ≤ (3:ℝ)^q*((2:ℝ)^(q+4*(q+1)^3)*‖spatialSobolevTraceSize U q‖) := by
  intro μ
  let χ := conjugatingWeight a R
  let η (x : Space) := (χ x)⁻¹
  let u (x : Space) := χ x • z t x
  have hχ := conjugatingWeight_contDiff a R
  have hu : Continuous u := hχ.continuous.smul (hz t)
  obtain ⟨B,hB,hSmooth⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives U hU
  have hBase : u = (B [] t : Space → E) :=
    Measure.eq_of_ae_eq ((hRep t).symm.trans (hB [] t)) hu (B [] t).continuous
  have huS : ContDiff ℝ ∞ u := hBase ▸ hSmooth [] t
  have hZ : z t = fun x => η x • u x := by
    funext x
    change z t x = (χ x)⁻¹ • (χ x • z t x)
    rw [smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul]
  have hzS : ContDiff ℝ ∞ (z t) := hZ ▸
    (hχ.inv (fun x => (conjugatingWeight_pos a R x).ne')).smul huS
  let M := ‖spatialSobolevTraceSize U q‖
  have hWord (w : List (Fin 3)) (hw : w.length ≤ q) :
      MemLp (orderedDerivative (w.map axis) u) 2 volume ∧
      lpNorm (orderedDerivative (w.map axis) u) 2 volume ≤ M := by
    have h := orderedDerivative_eq_sobolevCoordinateRepresentative (fun l => U l t)
      (fun n => hU n t) (fun l => B l t) (fun l => hB l t) w
    rw [← hBase] at h
    have hAe : (U (w.map axis) t : Space → E) =ᵐ[volume] orderedDerivative (w.map axis) u :=
      (hB (w.map axis) t).trans (Filter.EventuallyEq.of_eq h.symm)
    have hm : MemLp (orderedDerivative (w.map axis) u) 2 volume :=
      (memLp_congr_ae hAe).mp (Lp.memLp (U (w.map axis) t))
    refine ⟨hm,?_⟩
    rw [← toReal_eLpNorm (p := 2) hm.1,← eLpNorm_congr_ae hAe,← Lp.norm_def]
    exact ((U (w.map axis)).norm_coe_le_norm t).trans (by
      simpa only [List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize U hw w.get)
  apply lpNorm_iteratedFDeriv_le_coordinateWords hzS q μ (by positivity)
  intro w hw
  exact weighted_orderedDerivative_memLp_le_of_weightedRepresentative ha hUpper hR (z t) u huS
    (fun _ => rfl) q w hw.le (norm_nonneg _) hWord

set_option maxHeartbeats 10500000 in
theorem weightedPhysicalJetBounds_of_projectedSoundTrace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T a R : ℝ} (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (L : AcousticFibre →L[ℝ] E) (U : List Space → Trace T EnergySpace)
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (z : Icc (0:ℝ) T → Space → AcousticFibre) (hz : ∀ t, Continuous (z t))
    (hRep : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • z t x)
    (q : ℕ) (t : Icc (0:ℝ) T) :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let f := fun x => L (z t x)
    MemLp (iteratedFDeriv ℝ q f) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ q f) 2 μ ≤
        (3:ℝ)^q*((2:ℝ)^(q+4*(q+1)^3)*((2:ℝ)^q*(‖L‖*‖spatialSobolevTraceSize U q‖))) := by
  intro μ f
  let P : EnergySpace →L[ℝ] HilbertSpatialL2 E := L.compLpL (μ := volume) 2
  let V (l : List Space) : Trace T (HilbertSpatialL2 E) := P.compLeftContinuous ℝ (Icc 0 T) (U l)
  have hV (k : ℕ) (s : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo k (fun l => V l s) := by
    intro l e hl
    exact (hU k s l e hl).compLpL L
  have hVRep (s : Icc (0:ℝ) T) : (V [] s : Space → E) =ᵐ[volume]
      fun x => conjugatingWeight a R x • L (z s x) := by
    filter_upwards [L.coeFn_compLpL (U [] s),hRep s] with x hx hU₀
    change (P (U [] s) : Space → E) x = _
    rw [show P (U [] s) x = L (U [] s x) from hx,hU₀,L.map_smul]
  obtain ⟨hMem,hBound⟩ := weightedPhysicalJetBounds_of_sobolevTrace ha hUpper hR V hV
    (fun s x => L (z s x)) (fun s => L.continuous.comp (hz s)) hVRep q t
  have hOp : ‖P‖ ≤ ‖L‖ := L.norm_compLpL_le
  have hNorm := (norm_spatialSobolevTraceSize_map_le q P U).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOp (norm_nonneg _)) (by positivity))
  exact ⟨hMem,hBound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm (by positivity)) (by positivity))⟩

end ChaplyginBlowup.Acoustic
