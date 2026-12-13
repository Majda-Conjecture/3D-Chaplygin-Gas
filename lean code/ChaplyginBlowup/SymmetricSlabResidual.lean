import ChaplyginBlowup.SymmetricWeakMollifiedTrace
import ChaplyginBlowup.SymmetricMollifierDefect

/-! The mollified time trajectories solve the same equation up to strongly vanishing L² errors. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 6500000 in
theorem SymmetricSlabCoefficients.exists_mollifiedResiduals {T : ℝ}
    (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (F y : TimeL2 T L²) (hY : y ∈ timeSubspace W T)
    (u : ℕ → H1 (E := L²) T)
    (hu : ∀ n, (u n : Graph T L²).fst =
      ((spatialMollifier n).comp W.starProjection).compLpL 2 (timeMeasure T) y)
    (hD : ∀ n, ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc 0 T,
      let P := W.starProjection
      let J := spatialMollifier n
      let D (i : Fin 3) := spatialMollifierDerivative n (axis i)
      (u n : Graph T L²).snd t =
        (∑ i, (D i (P (S.principalOperator t i (y t))) - J (P (S.differentiatedPrincipal t ht i (y t))))) +
        J (P (S.lower t (y t))) + J (P (F t))) :
    ∃ e : ℕ → TimeL2 T L², Tendsto e atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ t ∂timeMeasure T,
        (u n : Graph T L²).fst t = spatialMollifier n (y t) ∧
        (u n : Graph T L²).snd t =
          W.starProjection ((∑ i, S.principalOperator t i (spatialMollifierDerivative n (axis i) (y t))) +
            S.lower t ((u n : Graph T L²).fst t) + F t) + e n t := by
  let μ := timeMeasure T
  let P := W.starProjection
  let D (n : ℕ) (i : Fin 3) := (spatialMollifierDerivative n (axis i)).compLpL 2 μ y
  let A (i : Fin 3) := boundedL2Multiplier
    (memLp_top_of_timeContinuousOn (S.principalContinuous i))
  let B := boundedL2Multiplier (memLp_top_of_timeContinuousOn S.lowerContinuous)
  let L (n : ℕ) := (∑ i, A i (D n i)) + B (u n : Graph T L²).fst + F
  let e (n : ℕ) := (u n : Graph T L²).snd - P.compLpL 2 μ (L n)
  have hPos : ∀ᵐ t ∂μ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hPy : ∀ᵐ t ∂μ, P (y t) = y t :=
    ((mem_timeSubspace_iff W y).mp hY).mono fun t ht => W.starProjection_eq_self_iff.2 ht
  have hFst (n : ℕ) : ∀ᵐ t ∂μ, (u n : Graph T L²).fst t = spatialMollifier n (y t) := by
    rw [hu n]
    filter_upwards [((spatialMollifier n).comp P).coeFn_compLpL (μ := μ) y,hPy] with t ht htP
    exact ht.trans (congrArg (spatialMollifier n) htP)
  have hA (n : ℕ) (i : Fin 3) : ∀ᵐ t ∂μ,
      A i (D n i) t = S.principalOperator t i (spatialMollifierDerivative n (axis i) (y t)) := by
    filter_upwards [boundedL2Multiplier_ae
      (memLp_top_of_timeContinuousOn (S.principalContinuous i)) (D n i),
      (spatialMollifierDerivative n (axis i)).coeFn_compLpL (μ := μ) y] with t ht hd
    exact ht.trans (congrArg (S.principalOperator t i) hd)
  have hL (n : ℕ) : ∀ᵐ t ∂μ,
      L n t = (∑ i, S.principalOperator t i (spatialMollifierDerivative n (axis i) (y t))) +
        S.lower t ((u n : Graph T L²).fst t) + F t := by
    have ha := ae_all_iff.mpr (hA n)
    let X := ∑ i, A i (D n i)
    let Y := B (u n : Graph T L²).fst
    filter_upwards [ha,Lp.coeFn_add (X+Y) F,Lp.coeFn_add X Y,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => A i (D n i)),
      boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn S.lowerContinuous) (u n : Graph T L²).fst]
      with t ht hSum hSub hX hB
    change (X+Y+F) t = (X+Y) t + F t at hSum
    change (X+Y) t = X t + Y t at hSub
    change X t = ∑ i, A i (D n i) t at hX
    change (X+Y+F) t = _
    rw [hSum,hSub,hX]
    change (∑ i, A i (D n i) t) + B (u n : Graph T L²).fst t + F t = _
    rw [show B (u n : Graph T L²).fst t = S.lower t ((u n : Graph T L²).fst t) from hB]
    simp only [ht]
  have hRep (n : ℕ) : ∀ᵐ t ∂μ, e n t = (u n : Graph T L²).snd t - P (L n t) := by
    filter_upwards [Lp.coeFn_sub (u n : Graph T L²).snd (P.compLpL 2 μ (L n)),
      P.coeFn_compLpL (L n)] with t hSub hOp
    change e n t = (u n : Graph T L²).snd t - (P.compLpL 2 μ (L n)) t at hSub
    exact hSub.trans (congrArg ((u n : Graph T L²).snd t - ·) hOp)
  have hE (n : ℕ) : ∀ᵐ t ∂μ, ∀ ht : t ∈ Icc 0 T,
      e n t = S.mollifierDefect n W t ht (y t) (F t) := by
    filter_upwards [hRep n,hD n,hL n,hFst n] with t ht hDt hLt hUt
    intro htime
    rw [ht,hDt htime,hLt,hUt]
    exact S.mollifierDefect_eq n W hW t htime (y t) (F t)
  obtain ⟨C,_,hC⟩ := S.exists_mollifierDefect_bound W
  let G (t : ℝ) := C * ‖y t‖ + 2 * ‖F t‖
  have hG : MemLp G 2 μ := ((Lp.memLp y).norm.const_mul C).add ((Lp.memLp F).norm.const_mul 2)
  have hB (n : ℕ) : ∀ᵐ t ∂μ, ‖e n t‖ ≤ G t := by
    filter_upwards [hE n,hPos] with t ht hp
    rw [ht hp]
    exact hC n t hp (y t) (F t)
  have hLim : ∀ᵐ t ∂μ, Tendsto (fun n => e n t) atTop (𝓝 (0:L²)) := by
    filter_upwards [ae_all_iff.mpr hE,hPos] with t ht hp
    exact (S.tendsto_mollifierDefect_zero W t hp (y t) (F t)).congr'
      (Eventually.of_forall fun n => (ht n hp).symm)
  obtain ⟨e₀,he₀,hE₀⟩ := exists_hilbertL2_limit_of_dominated e hG hB hLim
  have heZ : e₀ = 0 := Lp.ext (he₀.trans (Lp.coeFn_zero _ _ _).symm)
  refine ⟨e,heZ ▸ hE₀,?_⟩
  intro n
  filter_upwards [hFst n,hL n,hRep n] with t hU hLt he
  refine ⟨hU,?_⟩
  rw [he,← hLt]
  abel

end ChaplyginBlowup
