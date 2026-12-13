import ChaplyginBlowup.SpatialWeakProduct
import ChaplyginBlowup.TimeSubspaceWeakLimit

/-! A spatial weak derivative graph is closed under weak time L² limits. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K
local notation "Pair" => WithLp 2 (L² × L²)

private def spatialWeakDerivativeGraph (e : Space) : Submodule ℝ Pair where
  carrier := {p | IsSpatialWeakDerivative e p.fst p.snd}
  zero_mem' := by intro φ; simp
  add_mem' := fun hu hv => IsSpatialWeakDerivative.add hu hv
  smul_mem' := by
    intro c p hp φ
    change IsSpatialWeakDerivative e p.fst p.snd at hp
    change ⟪c • p.snd,spatialTestL2 φ⟫_ℝ =
      -⟪c • p.fst,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_left,hp φ,mul_neg]

omit [CompleteSpace K] in
private theorem isClosed_spatialWeakDerivativeGraph (e : Space) :
    IsClosed (spatialWeakDerivativeGraph (K := K) e : Set Pair) := by
  have he : (spatialWeakDerivativeGraph (K := K) e : Set Pair) = ⋂ φ : SpatialTest K,
      {p : Pair | ⟪p.snd,spatialTestL2 φ⟫_ℝ =
        -⟪p.fst,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫_ℝ} := by
    ext p
    simp [spatialWeakDerivativeGraph,IsSpatialWeakDerivative]
  rw [he]
  apply isClosed_iInter
  intro φ
  exact isClosed_eq ((WithLp.sndL 2 ℝ L² L²).continuous.inner continuous_const)
    (((WithLp.fstL 2 ℝ L² L²).continuous.inner continuous_const).neg)

private def timePairLeft (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    H →L[ℝ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ H).prod 0)

private def timePairRight (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    H →L[ℝ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    ((0 : H →L[ℝ] H).prod (ContinuousLinearMap.id ℝ H))

private def timeL2Pair {T : ℝ} (u v : TimeL2 T H) : TimeL2 T (WithLp 2 (H × H)) :=
  (timePairLeft H).compLpL 2 (timeMeasure T) u + (timePairRight H).compLpL 2 (timeMeasure T) v

omit [CompleteSpace H] in
private theorem timeL2Pair_ae {T : ℝ} (u v : TimeL2 T H) :
    ∀ᵐ t ∂timeMeasure T, timeL2Pair u v t = WithLp.toLp 2 (u t,v t) := by
  let A := (timePairLeft H).compLpL 2 (timeMeasure T)
  let B := (timePairRight H).compLpL 2 (timeMeasure T)
  filter_upwards [Lp.coeFn_add (A u) (B v),(timePairLeft H).coeFn_compLpL (μ := timeMeasure T) u,
    (timePairRight H).coeFn_compLpL (μ := timeMeasure T) v] with t ha hu hv
  change timeL2Pair u v t = A u t + B v t at ha
  rw [ha,hu,hv]
  simp only [timePairLeft,timePairRight,comp_apply,prod_apply,id_apply,zero_apply,
    ContinuousLinearEquiv.coe_coe,WithLp.prodContinuousLinearEquiv_symm_apply,← WithLp.toLp_add,
    Prod.mk_add_mk,zero_add,add_zero]

/-- Pass the directional derivative of the actual time slices to the limit.
The value and derivative converge along the same filter. -/
theorem ae_spatialWeakDerivative_of_weakTimeL2 {ι : Type*} {l : Filter ι} [l.NeBot] {T : ℝ}
    {e : Space} {U D : ι → TimeL2 T L²} {u d : TimeL2 T L²}
    (h : ∀ i, ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (U i t) (D i t))
    (hU : ∀ φ : TimeL2 T L², Tendsto (fun i => ⟪U i,φ⟫_ℝ) l (𝓝 ⟪u,φ⟫_ℝ))
    (hD : ∀ φ : TimeL2 T L², Tendsto (fun i => ⟪D i,φ⟫_ℝ) l (𝓝 ⟪d,φ⟫_ℝ)) :
    ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (u t) (d t) := by
  let W := spatialWeakDerivativeGraph (K := K) e
  let _ : CompleteSpace W := (isClosed_spatialWeakDerivativeGraph (K := K) e).completeSpace_coe
  have hMem (i : ι) : timeL2Pair (U i) (D i) ∈ timeSubspace W T := by
    apply (mem_timeSubspace_iff W _).mpr
    filter_upwards [timeL2Pair_ae (U i) (D i),h i] with t hRep ht
    rw [hRep]
    exact ht
  have hPair (φ : TimeL2 T Pair) :
      Tendsto (fun i => ⟪timeL2Pair (U i) (D i),φ⟫_ℝ) l (𝓝 ⟪timeL2Pair u d,φ⟫_ℝ) := by
    let A := (timePairLeft L²).compLpL 2 (timeMeasure T)
    let B := (timePairRight L²).compLpL 2 (timeMeasure T)
    simpa only [timeL2Pair,inner_add_left,adjoint_inner_right,A,B] using
      (hU (A.adjoint φ)).add (hD (B.adjoint φ))
  have hLim := mem_timeSubspace_of_weak_limit W hMem hPair
  filter_upwards [(mem_timeSubspace_iff W _).mp hLim,timeL2Pair_ae u d] with t ht hRep
  rw [hRep] at ht
  exact ht

omit [CompleteSpace K] in
/-- Continuous traces of a weak derivative pair retain the spatial relation
at every time of the closed slab, including its endpoints. -/
theorem trace_spatialWeakDerivative_of_ae {T : ℝ} (hT : 0 < T) {e : Space}
    (u d : Trace T L²)
    (h : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (traceToLp hT.le u t) (traceToLp hT.le d t))
    (t : Icc (0:ℝ) T) : IsSpatialWeakDerivative e (u t) (d t) := by
  intro φ
  let U := traceExtension hT.le u
  let D := traceExtension hT.le d
  let f (s : ℝ) := ⟪D s,spatialTestL2 φ⟫_ℝ
  let g (s : ℝ) := -⟪U s,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫_ℝ
  have hF : Continuous f := (d.continuous.comp continuous_projIcc).inner continuous_const
  have hG : Continuous g := ((u.continuous.comp continuous_projIcc).inner continuous_const).neg
  have hEq : f =ᵐ[timeMeasure T] g := by
    filter_upwards [h,traceToLp_ae hT.le u,traceToLp_ae hT.le d] with s hs hu hd
    change traceToLp hT.le u s = U s at hu
    change traceToLp hT.le d s = D s at hd
    rw [hu,hd] at hs
    exact hs φ
  have hOpen : EqOn f g (Ioo 0 T) := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hEq) isOpen_Ioo hF.continuousOn hG.continuousOn
  have hCl : Icc (0:ℝ) T ⊆ closure (Ioo 0 T) := by rw [closure_Ioo (ne_of_lt hT)]
  have ht := hOpen.of_subset_closure hF.continuousOn hG.continuousOn Ioo_subset_Icc_self hCl t.property
  simpa only [f,g,U,D,traceExtension,projIcc_of_mem hT.le t.property] using ht

end ChaplyginBlowup.TimeSobolev
