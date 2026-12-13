import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema
import ChaplyginBlowup.WeightedFlowMeasure

/-! The two Jacobians in the flow class are in particle labels. For
the inverse matrix, the derivative of the reverse map is evaluated
at the actual physical point on the same forward flow. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

theorem flow_shiftedJacobian_spatialL2 {Y : Space → Space}
    (hY : ContDiff ℝ ∞ Y) (μ : Measure Space) (m : ℕ)
    (h : MemLp (iteratedFDeriv ℝ (m+1) (fun x => Y x-x)) 2 μ) :
    let F (x : Space) := fderiv ℝ Y x-1
    MemLp (iteratedFDeriv ℝ m F) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m F) 2 μ =
        lpNorm (iteratedFDeriv ℝ (m+1) (fun x => Y x-x)) 2 μ := by
  let W (x : Space) := Y x-x
  have hW : ContDiff ℝ ∞ W := hY.sub contDiff_id
  intro F
  have hF : F = fderiv ℝ W := by
    funext x
    have hD := ((hY.differentiable (by simp) x).hasFDerivAt).sub (hasFDerivAt_id (𝕜 := ℝ) x)
    exact hD.fderiv.symm
  rw [hF]
  have hSmooth : ContDiff ℝ ∞ (fderiv ℝ W) := hW.fderiv_right (by simp)
  have hMeas : AEStronglyMeasurable (iteratedFDeriv ℝ m (fderiv ℝ W)) μ :=
    (contDiff_infty.mp hSmooth m).continuous_iteratedFDeriv'.aestronglyMeasurable
  have hEq (x : Space) : ‖iteratedFDeriv ℝ (m+1) W x‖ = ‖iteratedFDeriv ℝ m (fderiv ℝ W) x‖ :=
    norm_iteratedFDeriv_fderiv.symm
  have hMem := h.congr_norm hMeas (Eventually.of_forall hEq)
  refine ⟨hMem,?_⟩
  rw [← lpNorm_norm hMem.1,← lpNorm_norm h.1]
  exact congrArg (fun f : Space → ℝ => lpNorm f 2 μ) (funext fun x => (hEq x).symm)

set_option maxHeartbeats 13500000 in
theorem flow_shiftedJacobians_weightedBounds (Φ : ℝ → Space ≃ₜ Space) (t : ℝ)
    (hX : ContDiff ℝ ∞ (Φ t : Space → Space))
    (hY : ContDiff ℝ ∞ ((Φ t).symm : Space → Space))
    {μ : Measure Space} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hMap : μ.map (Φ t) ≤ ENNReal.ofReal C • μ) (m : ℕ)
    (hXD : ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (Φ t : Space → Space) x‖ ≤ D^i)
    (hXF : MemLp (iteratedFDeriv ℝ (m+1) (fun x => Φ t x-x)) 2 μ)
    (hYF : ∀ i, i ≤ m → MemLp (iteratedFDeriv ℝ (i+1) (fun x => (Φ t).symm x-x)) 2 μ) :
    let X (z : SpaceTime) := Φ z.1 z.2
    let F (x : Space) := velocityJacobian X (t,x)-1
    let G (x : Space) := inverseFlowJacobian X (t,x)-1
    (MemLp (iteratedFDeriv ℝ m F) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m F) 2 μ =
        lpNorm (iteratedFDeriv ℝ (m+1) (fun x => Φ t x-x)) 2 μ) ∧
    (MemLp (iteratedFDeriv ℝ m G) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m G) 2 μ ≤
        ((m.factorial:ℝ)*D^m)*C^(1/2:ℝ)*
          ∑ i : Fin (m+1), lpNorm (iteratedFDeriv ℝ (i.val+1) (fun x => (Φ t).symm x-x)) 2 μ) := by
  intro X F G
  refine ⟨flow_shiftedJacobian_spatialL2 hX μ m hXF,?_⟩
  let P (x : Space) := fderiv ℝ ((Φ t).symm : Space → Space) x-1
  have hP : ContDiff ℝ ∞ P := (hY.fderiv_right (by simp)).sub contDiff_const
  have hEq : G = P ∘ (Φ t : Space → Space) := by
    funext x
    exact congrArg (fun H : Space →L[ℝ] Space => H-1)
      (inverseFlowJacobian_eq_fderiv_symm Φ t x (hX.differentiable (by simp)) (hY.differentiable (by simp)))
  have hPLp (i : ℕ) (hi : i ≤ m) := flow_shiftedJacobian_spatialL2 hY μ i (hYF i hi)
  rw [hEq]
  have h := weighted_lpNorm_iteratedFDeriv_comp_of_map_le hX hP hC hD hMap m hXD
    (fun i hi => (hPLp i hi).1)
  refine ⟨h.1,h.2.trans_eq ?_⟩
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact (hPLp i.val (Nat.le_of_lt_succ i.isLt)).2

end ChaplyginBlowup.Acoustic
