import ChaplyginBlowup.SymmetricSlabCoefficients
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm

/-! Translate a closed time subinterval to start at zero, preserving the
background bounds and the actual spatial operators. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup

open TimeSobolev

/-- Embed the translated subinterval in the original closed time interval. -/
def slabTimeEmbedding {T a d : ℝ} (ha : 0 ≤ a) (had : a+d ≤ T) :
    C(Icc (0:ℝ) d,Icc (0:ℝ) T) :=
  ⟨fun s => ⟨a+s,add_nonneg ha s.property.1,(add_le_add (le_refl a) s.property.2).trans had⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

namespace SymmetricSlabCoefficients

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The same physical coefficients at times `a+s`, with the original
uniform bounds on every closed subinterval. -/
def onTimeSubinterval {T a d : ℝ} (S : SymmetricSlabCoefficients T K)
    (ha : 0 ≤ a) (had : a+d ≤ T) : SymmetricSlabCoefficients d K where
  principal s := S.principal (a+s)
  principalMemLp s := S.principalMemLp (a+s)
  principalContinuous i := (S.principalContinuous i).comp
    (continuous_const.add continuous_id).continuousOn
    (fun _ hs => (slabTimeEmbedding ha had ⟨_,hs⟩).property)
  principalSpatial s hs := S.principalSpatial (a+s) (slabTimeEmbedding ha had ⟨s,hs⟩).property
  principalSymmetric s hs := S.principalSymmetric (a+s) (slabTimeEmbedding ha had ⟨s,hs⟩).property
  principalBound := S.principalBound
  principalNorm s hs := S.principalNorm (a+s) (slabTimeEmbedding ha had ⟨s,hs⟩).property
  derivativeBound := S.derivativeBound
  derivativeBoundNonneg := S.derivativeBoundNonneg
  principalDerivativeNorm s hs := S.principalDerivativeNorm (a+s)
    (slabTimeEmbedding ha had ⟨s,hs⟩).property
  lower s := S.lower (a+s)
  lowerContinuous := S.lowerContinuous.comp (continuous_const.add continuous_id).continuousOn
    (fun _ hs => (slabTimeEmbedding ha had ⟨_,hs⟩).property)
  lowerBound := S.lowerBound
  lowerBoundNonneg := S.lowerBoundNonneg
  lowerNorm s hs := S.lowerNorm (a+s) (slabTimeEmbedding ha had ⟨s,hs⟩).property

@[simp]
theorem energyGrowth_onTimeSubinterval [CompleteSpace K] {T a d : ℝ}
    (S : SymmetricSlabCoefficients T K) (ha : 0 ≤ a) (had : a+d ≤ T) :
    (S.onTimeSubinterval ha had).energyGrowth = S.energyGrowth := rfl

end SymmetricSlabCoefficients

namespace Acoustic

theorem norm_spatialSobolevTraceSize_comp_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T d : ℝ} (e : C(Icc (0:ℝ) d,Icc (0:ℝ) T))
    (G : List Space → Trace T (HilbertSpatialL2 E)) (m : ℕ) :
    ‖spatialSobolevTraceSize (fun l => (G l).comp e) m‖ ≤ ‖spatialSobolevTraceSize G m‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro s
  change ‖spatialSobolevTraceSize G m (e s)‖ ≤ ‖spatialSobolevTraceSize G m‖
  exact (spatialSobolevTraceSize G m).norm_coe_le_norm (e s)

end Acoustic
end ChaplyginBlowup
