import ChaplyginBlowup.SpatialWeakGradientCurl
import ChaplyginBlowup.AcousticPotentialDifference

/-! An L² scalar with actual square-integrable weak derivatives is the
canonical homogeneous potential of its reconstructed gradient. This
removes the possible additive harmonic function in the flux remainder. -/

noncomputable section

open Filter MeasureTheory Set InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

open Acoustic Newtonian VectorPotential TimeSobolev

set_option maxHeartbeats 4400000 in
theorem canonicalPotential_of_spatialWeakDerivatives
    (u : HilbertSpatialL2 ℝ) (D : Fin 3 → HilbertSpatialL2 ℝ)
    (hD : ∀ i, IsSpatialWeakDerivative (axis i) u (D i)) :
    ∃ g : gradientSpace (volume : Measure Space),
      (g.val : Space → Space) =ᵐ[volume] (fun x => WithLp.toLp 2 (fun i => D i x)) ∧
      (potentialOf g : Space → ℝ) =ᵐ[volume] u := by
  let Q : SpatialL2 := ∑ i : Fin 3, spatialAxisInsert i (D i)
  let g : gradientSpace (volume : Measure Space) := ⟨Q,mem_gradientSpace_of_weakDerivatives D hD⟩
  have hQ : (Q : Space → Space) =ᵐ[volume] fun x => WithLp.toLp 2 (fun i => D i x) := by
    have hAxes := ae_all_iff.mpr (fun i : Fin 3 => spatialAxisInsert_ae i (D i))
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 3 => spatialAxisInsert i (D i)),
      hAxes] with x hx ha
    change Q x = _ at hx ⊢
    rw [hx]
    simp only [ha]
    apply PiLp.ext
    intro i
    change (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (∑ j : Fin 3, D j x • axis j) = D i x
    rw [map_sum]
    simp [map_smul,axis,PiLp.single_apply]
  have hComp (i : Fin 3) : spatialComponent i Q = D i := by
    apply Lp.ext
    filter_upwards [spatialComponent_ae i Q,hQ] with x h₁ h₂
    rw [h₁,h₂,PiLp.toLp_apply]
  have hTest (φ : ScalarTest) :
      -⟪Q,testGradient volume φ⟫ = ⟪u,spatialTestL2 (laplacianTest φ)⟫ := by
    rw [testGradient_eq_sum_spatialAxis,inner_sum,← Finset.sum_neg_distrib,laplacianTest,map_sum,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    let ψ := spatialTestL2 (coordinateTest φ i)
    have hInner : ⟪Q,spatialAxisInsert i ψ⟫ = ⟪D i,ψ⟫ := by
      calc
        _ = ⟪spatialAxisInsert i ψ,Q⟫ := real_inner_comm _ _
        _ = ⟪ψ,spatialComponent i Q⟫ := spatialAxisInsert_inner i ψ Q
        _ = ⟪D i,ψ⟫ := by rw [hComp,real_inner_comm]
    change -⟪Q,spatialAxisInsert i ψ⟫ = _
    rw [hInner,(hD i) (coordinateTest φ i),spatialTest_lineDeriv_axis_eq,neg_neg]
  have hPot := potential_difference_of_integrated_flux (potentialOf_mem g) u (0:Potential) (fun φ => by
    change -⟪Q,testGradient volume φ⟫ = _
    rw [hTest,L2.inner_def]
    have hZero : (∫ x, (0:Potential) x*laplacianTest φ x) = 0 := by
      calc
        _ = ∫ _ : Space, (0:ℝ) := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 6) (μ := (volume : Measure Space))] with x hx
          change (0:Potential) x*laplacianTest φ x = 0
          rw [hx,Pi.zero_apply,zero_mul]
        _ = 0 := integral_zero _ _
    rw [hZero,add_zero]
    apply integral_congr_ae
    filter_upwards [spatialTestL2_ae (laplacianTest φ)] with x hx
    simp only [hx,Real.inner_apply])
  refine ⟨g,hQ,?_⟩
  filter_upwards [hPot,Lp.coeFn_zero (E := ℝ) (p := 6) (μ := (volume : Measure Space))] with x hx h0
  simpa only [h0,Pi.zero_apply,add_zero] using hx

end ChaplyginBlowup.Helmholtz
