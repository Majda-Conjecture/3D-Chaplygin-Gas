import ChaplyginBlowup.SymmetricSlabResidual
import ChaplyginBlowup.SymmetricSlabComparison

/-! The weak energy solution has an actual continuous time representative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 7600000 in
theorem SymmetricSlabCoefficients.exists_continuousTrace {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {x : L²} (hx : x ∈ W) (F y : TimeL2 T L²) (hY : S.IsWeakEvolution W x F y) :
    ∃ U : Trace T L², traceToLp hT.le U = y ∧ U (leftEndpoint hT.le) = x := by
  let J (n : ℕ) := spatialMollifier (K := K) n
  let P := W.starProjection
  let l := leftEndpoint hT.le
  choose u hU h₀ hD using fun n => S.exists_mollifiedH1 hT n W hW x F y hY
  obtain ⟨e,he,hEq⟩ := S.exists_mollifiedResiduals W hW F y hY.1 u hU hD
  let De (n : ℕ) (t : ℝ) (i : Fin 3) := spatialMollifierDerivative n (axis i) (y t)
  have hEn (n : ℕ) : S.HasEnergyEquation W F (u n) (De n) (e n) := by
    filter_upwards [hEq n,(mem_timeSubspace_iff W y).mp hY.1] with t ht hy
    have hJmem : J n (y t) ∈ W := by
      apply W.starProjection_eq_self_iff.1
      have h := spatialTranslationAverage_commute (spatialSmoothingKernel n)
        (spatialSmoothingKernel_smooth n).continuous (spatialSmoothingKernel_compact n) P hW (y t)
      change P (J n (y t)) = J n (P (y t)) at h
      rwa [W.starProjection_eq_self_iff.2 hy] at h
    refine ⟨ht.1.symm ▸ hJmem,fun i => ?_,ht.2⟩
    rw [ht.1]
    exact spatialMollifier_hasWeakDerivative n (axis i) (y t)
  let X (n : ℕ) := trace hT (u n)
  have hXL (n : ℕ) : X n l = J n x := by
    simpa only [X,l,comp_apply,W.starProjection_eq_self_iff.2 hx] using h₀ n
  let C := Real.sqrt (Real.exp ((2*S.energyGrowth+1)*T))
  have hC : 0 < C := Real.sqrt_pos.2 (Real.exp_pos _)
  have hBound (n m : ℕ) : ‖X n-X m‖ ≤ C * (‖J n x-J m x‖+‖e n-e m‖) := by
    have h := S.norm_trace_sub_le W hT F (hEn n) (hEn m)
    change ‖X n-X m‖ ≤ C * (‖X n l-X m l‖+‖e n-e m‖) at h
    rwa [hXL,hXL] at h
  have hX : Tendsto (fun n => J n x) atTop (𝓝 x) := spatialMollifier_tendsto x
  have hCauchy : CauchySeq X := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    let δ := ε / (2*C)
    have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hC)
    obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.1 hX.cauchySeq) δ hδ
    obtain ⟨M,hM⟩ := (Metric.cauchySeq_iff.1 he.cauchySeq) δ hδ
    refine ⟨max N M,fun n hn m hm => ?_⟩
    have hJnm := hN n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
    have hEnm := hM n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
    rw [dist_eq_norm] at hJnm hEnm ⊢
    have hCδ : C * (δ+δ) = ε := by dsimp only [δ]; field_simp [hC.ne'] <;> ring
    exact (hBound n m).trans_lt
      ((mul_lt_mul_of_pos_left (add_lt_add hJnm hEnm) hC).trans_eq hCδ)
  obtain ⟨U,hLim⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨U,?_,?_⟩
  · let μ := timeMeasure T
    let A (n : ℕ) (_ : ℝ) := J n
    have hA (n : ℕ) : MemLp (A n) ∞ μ :=
      memLp_top_of_timeContinuousOn (T := T) (E := L² →L[ℝ] L²) (f := A n) continuousOn_const
    have hAb (n : ℕ) : ∀ᵐ _ ∂μ, ‖A n 0‖ ≤ 1 := Eventually.of_forall fun _ => spatialMollifier_norm_le n
    have hAy : ∀ᵐ _ ∂μ, ∀ z : L², Tendsto (fun n => J n z) atTop (𝓝 z) :=
      Eventually.of_forall fun _ z => spatialMollifier_tendsto z
    obtain ⟨z,hz,hzLim⟩ := exists_timeL2_limit_of_bounded_operator_action A hA hAb
      (fun _ => ContinuousLinearMap.id ℝ L²) hAy y
    have hz' : z = y := Lp.ext (by simpa only [id_apply] using hz)
    rw [hz'] at hzLim
    have hLpX (n : ℕ) : traceToLp hT.le (X n) = boundedL2Multiplier (hA n) y := by
      change traceToLp hT.le (trace hT (u n)) = _
      rw [trace_toLp hT,hU n]
      apply Lp.ext
      filter_upwards [((J n).comp P).coeFn_compLpL (μ := μ) y,
        boundedL2Multiplier_ae (hA n) y,(mem_timeSubspace_iff W y).mp hY.1]
        with t ht hA' hy
      exact ht.trans ((congrArg (J n) (W.starProjection_eq_self_iff.2 hy)).trans hA'.symm)
    have hYLim := hzLim.congr' (Eventually.of_forall fun n => (hLpX n).symm)
    exact tendsto_nhds_unique (((traceToLp hT.le).continuous.tendsto U).comp hLim) hYLim
  · have hEval := ((ContinuousMap.evalCLM ℝ l).continuous.tendsto U).comp hLim
    exact tendsto_nhds_unique hEval (hX.congr' (Eventually.of_forall fun n => (hXL n).symm))

/-- An actual energy trajectory for the original projected differential operator. -/
theorem exists_symmetricSlabEnergyEvolution {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (F : TimeL2 T L²) (hFW : F ∈ timeSubspace W T)
    {x : L²} (hx : x ∈ W) :
    ∃ U : Trace T L², U (leftEndpoint hT.le) = x ∧ (∀ t, U t ∈ W) ∧
      S.IsWeakEvolution W x F (traceToLp hT.le U) := by
  obtain ⟨y,hy⟩ := exists_symmetricSlabWeakEvolution hT.le S W hW F hFW hx
  obtain ⟨U,hu,h₀⟩ := S.exists_continuousTrace hT W hW hx F y hy
  rw [← hu] at hy
  exact ⟨U,h₀,trace_mem_timeSubspace hT W U hy.1,hy⟩

end ChaplyginBlowup
