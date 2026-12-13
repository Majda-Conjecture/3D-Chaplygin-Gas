import ChaplyginBlowup.SymmetricSlabContinuous
import ChaplyginBlowup.TimeGraphMapTrace

/-! The weak solution satisfies the energy estimate on every closed-slab
time slice. Applying the estimate to differences gives uniqueness. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 6800000 in
theorem IsWeakEvolution.trace_norm_sq_le {T : ℝ} {S : SymmetricSlabCoefficients T K}
    (hT : 0 < T) {W : Submodule ℝ L²} [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {x : L²} {F : TimeL2 T L²} {U : Trace T L²}
    (hU : S.IsWeakEvolution W x F (traceToLp hT.le U)) (t : Icc (0 : ℝ) T) :
    ‖U t‖^2 ≤ Real.exp ((2*S.energyGrowth+1)*(t:ℝ)) * (‖x‖^2 + ‖F‖^2) := by
  let y := traceToLp hT.le U
  let P := W.starProjection
  let J (n : ℕ) := spatialMollifier (K := K) n
  let H := P.compLpL 2 (timeMeasure T) F
  choose u hu h₀ hD using fun n => S.exists_mollifiedH1 hT n W hW x F y hU
  obtain ⟨e,he,hEq⟩ := S.exists_mollifiedResiduals W hW F y hU.1 u hu hD
  have hBound (n : ℕ) := S.trace_norm_sq_of_projected_energy W hT (u n) (H+e n)
  have hEn (n : ℕ) : ∀ s : Icc (0:ℝ) T, ‖trace hT (u n) s‖^2 ≤
      Real.exp ((2*S.energyGrowth+1)*(s:ℝ)) * (‖J n (P x)‖^2 + ‖H+e n‖^2) := by
    have hb := hBound n (by
      filter_upwards [hEq n,(mem_timeSubspace_iff W y).mp hU.1,P.coeFn_compLpL (μ := timeMeasure T) F,
        Lp.coeFn_add H (e n)] with r hr hy hH hSum
      intro _
      have hJmem : J n (y r) ∈ W := by
        have hJ := projectedSpatialMollifier_mem n W hW (y r)
        change J n (P (y r)) ∈ W at hJ
        rwa [W.starProjection_eq_self_iff.2 hy] at hJ
      refine ⟨fun i => spatialMollifierDerivative n (axis i) (y r),hr.1.symm ▸ hJmem,
        fun i => hr.1.symm ▸ spatialMollifier_hasWeakDerivative n (axis i) (y r),?_⟩
      have hH' : H r = P (F r) := hH
      have hSum' : (H+e n) r = H r + e n r := hSum
      rw [hr.2,hSum',hH',map_add,add_assoc])
    intro s
    simpa only [h₀ n,comp_apply] using hb s
  have hUt : U t ∈ W := trace_mem_timeSubspace hT W U hU.1 t
  have hTrace (n : ℕ) : trace hT (u n) t = J n (U t) := by
    have hh : trace hT (u n) = ContinuousLinearMap.compLeftContinuous ℝ (Icc (0:ℝ) T)
        ((J n).comp P) U := trace_eq_map_of_graphValue hT ((J n).comp P) U (u n) (hu n)
    have hv := congrArg (fun V : Trace T L² => V t) hh
    change trace hT (u n) t = J n (P (U t)) at hv
    rwa [W.starProjection_eq_self_iff.2 hUt] at hv
  have hLeft : Tendsto (fun n => ‖trace hT (u n) t‖^2) atTop (𝓝 (‖U t‖^2)) := by
    simp only [hTrace]
    exact (spatialMollifier_tendsto (U t)).norm.pow 2
  have hHlim : Tendsto (fun n => H+e n) atTop (𝓝 H) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := H)).add he
  have hRight := ((spatialMollifier_tendsto (P x)).norm.pow 2).add (hHlim.norm.pow 2)
  have hLim : ‖U t‖^2 ≤ Real.exp ((2*S.energyGrowth+1)*(t:ℝ)) * (‖P x‖^2+‖H‖^2) := by
    apply le_of_tendsto_of_tendsto' hLeft
      (tendsto_const_nhds.mul hRight)
    exact fun n => hEn n t
  have hH : ‖H‖ ≤ ‖F‖ := ((P.compLpL 2 (timeMeasure T)).le_of_opNorm_le
    ((P.norm_compLpL_le (p := 2) (μ := timeMeasure T)).trans W.starProjection_norm_le) F).trans_eq (one_mul _)
  exact hLim.trans (mul_le_mul_of_nonneg_left (add_le_add
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (W.norm_starProjection_apply_le x))
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hH)) (Real.exp_pos _).le)

theorem IsWeakEvolution.trace_eq_of_same_data {T : ℝ} {S : SymmetricSlabCoefficients T K}
    (hT : 0 < T) {W : Submodule ℝ L²} [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {x : L²} {F : TimeL2 T L²} {U V : Trace T L²}
    (hU : S.IsWeakEvolution W x F (traceToLp hT.le U))
    (hV : S.IsWeakEvolution W x F (traceToLp hT.le V)) : U = V := by
  have hD : S.IsWeakEvolution W 0 0 (traceToLp hT.le (U-V)) := by
    simpa only [map_sub,sub_self] using hU.sub hV
  apply ContinuousMap.ext
  intro t
  have h := hD.trace_norm_sq_le hT hW t
  have hNorm : ‖(U-V) t‖^2 ≤ 0 := by simpa using h
  have hNorm₀ : ‖(U-V) t‖ ≤ 0 := (sq_le_sq₀ (norm_nonneg _) (show (0:ℝ) ≤ 0 from le_rfl)).mp
    (by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hNorm)
  have hz : (U-V) t = 0 := norm_eq_zero.mp (le_antisymm hNorm₀ (norm_nonneg _))
  exact sub_eq_zero.mp (show U t - V t = 0 from hz)

end ChaplyginBlowup.SymmetricSlabCoefficients
