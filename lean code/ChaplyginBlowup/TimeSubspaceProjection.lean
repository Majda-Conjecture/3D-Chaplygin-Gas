import ChaplyginBlowup.TimeDerivativeProjection
import ChaplyginBlowup.CommutingOrthogonalProjections

/-! The time derivative constraint is both mean zero and in a fixed spatial subspace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

open Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}

theorem totalTimeIntegral_compLpL (hT : 0 ≤ T) (A : E →L[ℝ] E) (u : TimeL2 T E) :
    totalTimeIntegral hT (A.compLpL 2 (timeMeasure T) u) = A (totalTimeIntegral hT u) := by
  let : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  have hi : Integrable (u : ℝ → E) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num))
  simp only [totalTimeIntegral_apply, intervalIntegral.integral_of_le hT]
  exact (integral_congr_ae (A.coeFn_compLpL u)).trans (A.integral_comp_comm hi)

omit [CompleteSpace E] in
theorem compLpL_timeConstant (A : E →L[ℝ] E) (e : E) :
    A.compLpL 2 (timeMeasure T) (timeConstant T e) = timeConstant T (A e) := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (timeConstant T e), timeConstant_ae e, timeConstant_ae (A e)]
    with t ht he ha
  exact ht.trans ((congrArg A he).trans ha.symm)

theorem meanZero_compLpL_commutes (hT : 0 ≤ T) (A : E →L[ℝ] E) (u : TimeL2 T E) :
    timeMeanZeroProjection hT (A.compLpL 2 (timeMeasure T) u) =
      A.compLpL 2 (timeMeasure T) (timeMeanZeroProjection hT u) := by
  let P := A.compLpL 2 (timeMeasure T)
  change P u - timeConstant T (T⁻¹ • totalTimeIntegral hT (P u)) =
    P (u - timeConstant T (T⁻¹ • totalTimeIntegral hT u))
  dsimp only [P]
  rw [map_sub, totalTimeIntegral_compLpL hT A u, compLpL_timeConstant, A.map_smul]

/-- Lift a genuine orthogonal projection to each time slice of Bochner (L²). -/
def pointwiseTimeProjection (V : Submodule ℝ E) [CompleteSpace V] (T : ℝ) :
    TimeL2 T E →L[ℝ] TimeL2 T E :=
  V.starProjection.compLpL 2 (timeMeasure T)

def timeSubspace (V : Submodule ℝ E) [CompleteSpace V] (T : ℝ) : Submodule ℝ (TimeL2 T E) :=
  (1 - pointwiseTimeProjection V T).ker

instance (V : Submodule ℝ E) [CompleteSpace V] : CompleteSpace (timeSubspace V T) :=
  (1 - pointwiseTimeProjection V T).isClosed_ker.completeSpace_coe

omit [CompleteSpace E] in
theorem mem_timeSubspace_iff (V : Submodule ℝ E) [CompleteSpace V] (u : TimeL2 T E) :
    u ∈ timeSubspace V T ↔ ∀ᵐ t ∂timeMeasure T, u t ∈ V := by
  change (u - pointwiseTimeProjection V T u = 0) ↔ _
  rw [sub_eq_zero]
  have h := V.starProjection.coeFn_compLpL (μ := timeMeasure T) u
  change (pointwiseTimeProjection V T u : ℝ → E) =ᵐ[timeMeasure T] fun t => V.starProjection (u t) at h
  constructor
  · intro he
    filter_upwards [h] with t ht
    change pointwiseTimeProjection V T u t = V.starProjection (u t) at ht
    rw [← he] at ht
    exact Submodule.starProjection_eq_self_iff.mp ht.symm
  · intro hv
    apply Lp.ext
    filter_upwards [hv,h] with t ht hp
    exact (Submodule.starProjection_eq_self_iff.mpr ht).symm.trans hp.symm

theorem pointwiseTimeProjection_eq_starProjection (V : Submodule ℝ E) [CompleteSpace V] :
    pointwiseTimeProjection V T = (timeSubspace V T).starProjection := by
  apply ContinuousLinearMap.ext
  intro u
  symm
  let p := pointwiseTimeProjection V T u
  have hP := V.starProjection.coeFn_compLpL (μ := timeMeasure T) u
  change (p : ℝ → E) =ᵐ[timeMeasure T] fun t => V.starProjection (u t) at hP
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · apply (mem_timeSubspace_iff V p).mpr
    filter_upwards [hP] with t ht
    rw [ht]
    exact V.starProjection_apply_mem _
  · intro v hv
    rw [L2.inner_def]
    calc
      _ = ∫ t, (0 : ℝ) ∂timeMeasure T := by
        apply integral_congr_ae
        filter_upwards [hP,(mem_timeSubspace_iff V v).mp hv,Lp.coeFn_sub u p] with t hp hvt ht
        change (u - p) t = u t - p t at ht
        rw [ht,hp]
        exact V.starProjection_inner_eq_zero _ _ hvt
      _ = 0 := integral_zero _ _

def meanZeroTimeSubspace (hT : 0 ≤ T) (V : Submodule ℝ E) [CompleteSpace V] : Submodule ℝ (TimeL2 T E) :=
  (totalTimeIntegral hT).ker ⊓ timeSubspace V T

instance (hT : 0 ≤ T) (V : Submodule ℝ E) [CompleteSpace V] : CompleteSpace (meanZeroTimeSubspace hT V) :=
  ((totalTimeIntegral hT).isClosed_ker.inter (1 - pointwiseTimeProjection V T).isClosed_ker).completeSpace_coe

/-- The two original projections compose to the projection onto the
actual derivative space of zero-endpoint tests with the spatial constraint. -/
theorem meanZeroTimeSubspace_projection (hT : 0 < T) (V : Submodule ℝ E) [CompleteSpace V] :
    (meanZeroTimeSubspace hT.le V).starProjection =
      (timeMeanZeroProjection hT.le).comp (pointwiseTimeProjection V T) := by
  rw [timeMeanZeroProjection_eq_starProjection hT, pointwiseTimeProjection_eq_starProjection V]
  let M := (totalTimeIntegral (E := E) hT.le).ker
  let N := timeSubspace V T
  let : CompleteSpace ↥(M ⊓ N) := inferInstanceAs (CompleteSpace (meanZeroTimeSubspace hT.le V))
  change (M ⊓ N).starProjection = M.starProjection.comp N.starProjection
  refine starProjection_inf_eq_comp M N ?_
  intro u
  change (totalTimeIntegral (E := E) hT.le).ker.starProjection ((timeSubspace V T).starProjection u) =
    (timeSubspace V T).starProjection ((totalTimeIntegral (E := E) hT.le).ker.starProjection u)
  rw [← timeMeanZeroProjection_eq_starProjection hT, ← pointwiseTimeProjection_eq_starProjection V]
  exact meanZero_compLpL_commutes hT.le V.starProjection u

end ChaplyginBlowup.TimeSobolev
