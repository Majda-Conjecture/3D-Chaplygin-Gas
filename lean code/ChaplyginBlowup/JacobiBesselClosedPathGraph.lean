import ChaplyginBlowup.AcousticJacobiBesselValue
import ChaplyginBlowup.ClosedSlabComplexCoefficientGraph

/-! Apply the actual time coefficient graphs to each of the six original
Bessel values and retain their joint zero initial trace. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 19500000 in
theorem exists_jacobiBesselValue_graph_of_closedPaths {T : ℝ} (hT : 0 < T)
    (A B : (Bool × Fin 3) → SpaceTime → ℂ →L[ℝ] ℂ)
    (X Q : Fin 3 → H1 (E := Sobolev.SpatialL2) T)
    (hX : ∀ j, trace hT (X j) (leftEndpoint hT.le) = 0)
    (hQ : ∀ j, trace hT (Q j) (leftEndpoint hT.le) = 0)
    (F D : (Bool × Fin 3) → Icc (0:ℝ) T → Space →ᵇ (ℂ →L[ℝ] ℂ))
    (hF : ∀ j, Continuous (F j)) (hD : ∀ j, Continuous (D j))
    (hFrep : ∀ j t x, F j t x = A j (t,x)) (hDrep : ∀ j t x, D j t x = B j (t,x))
    (hRate : ∀ j (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => A j (s,x))
      (B j (t,x)) (Icc 0 T) (t:ℝ)) :
    let Z := H1 (E := Sobolev.SpatialL2) T
    let U (j : Bool × Fin 3) : Z := if j.1 then X j.2 else Q j.2
    ∃ W : Z,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (W : Graph T Sobolev.SpatialL2).fst t x =
          ∑ j : Bool × Fin 3, A j (t,x) ((U j : Graph T Sobolev.SpatialL2).fst t x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (W : Graph T Sobolev.SpatialL2).snd t x = ∑ j : Bool × Fin 3,
          (B j (t,x) ((U j : Graph T Sobolev.SpatialL2).fst t x)+
            A j (t,x) ((U j : Graph T Sobolev.SpatialL2).snd t x))) ∧
      trace hT W (leftEndpoint hT.le) = 0 := by
  intro Z U
  have hU (j : Bool × Fin 3) : trace hT (U j) (leftEndpoint hT.le) = 0 := by
    rcases j with ⟨j₀,j⟩
    cases j₀ <;> simp [U,hX,hQ]
  have hExists (j : Bool × Fin 3) : ∃ V : Z,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (V : Graph T Sobolev.SpatialL2).fst t x = A j (t,x) ((U j : Graph T Sobolev.SpatialL2).fst t x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (V : Graph T Sobolev.SpatialL2).snd t x =
          B j (t,x) ((U j : Graph T Sobolev.SpatialL2).fst t x)+
            A j (t,x) ((U j : Graph T Sobolev.SpatialL2).snd t x)) ∧
      trace hT V (leftEndpoint hT.le) = 0 := by
    have hGraph := exists_timeSpatialCoefficient_graph_of_closedPaths hT (A j) (B j)
      (F j) (D j) (hF j) (hD j) (hFrep j) (hDrep j) (hRate j) (U j)
    rcases hGraph with ⟨V,hV,hDV,hVt⟩
    refine ⟨V,hV,hDV,?_⟩
    apply Lp.ext
    filter_upwards [hVt (leftEndpoint hT.le),Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x hx h₀
    rw [hU j,h₀] at hx
    change trace hT V (leftEndpoint hT.le) x =
      A j (leftEndpoint hT.le,x) (0:ℂ) at hx
    rw [map_zero] at hx
    exact hx.trans h₀.symm
  choose V hV hDV hV₀ using hExists
  let W : Z := ∑ j : Bool × Fin 3, V j
  refine ⟨W,?_,?_,?_⟩
  · filter_upwards [graphValue_sum_ae V,ae_all_iff.mpr hV] with t hs hTerms
    filter_upwards [hs,ae_all_iff.mpr hTerms] with x hx he
    exact hx.trans (Finset.sum_congr rfl fun j _ => he j)
  · filter_upwards [graphDerivative_sum_ae V,ae_all_iff.mpr hDV] with t hs hTerms
    filter_upwards [hs,ae_all_iff.mpr hTerms] with x hx he
    exact hx.trans (Finset.sum_congr rfl fun j _ => he j)
  · change (ContinuousMap.evalCLM ℝ (leftEndpoint hT.le)) (trace hT (∑ j, V j)) = 0
    rw [map_sum,map_sum]
    exact Finset.sum_eq_zero (fun j _ => hV₀ j)

end ChaplyginBlowup.Acoustic
