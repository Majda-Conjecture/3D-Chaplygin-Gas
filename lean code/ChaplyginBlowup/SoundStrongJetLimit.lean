import ChaplyginBlowup.SpatialWeakProduct
import Mathlib.Topology.ContinuousMap.Compact

/-! Strong convergence of the base trajectories propagates to each
spatial derivative using the actual weak integration by parts identity. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem IsSpatialWeakDerivative.intermediate_norm_sq_le {e : Space}
    {u d d₂ : HilbertSpatialL2 E}
    (h : IsSpatialWeakDerivative e u d) (h₂ : IsSpatialWeakDerivative e d d₂) :
    ‖d‖^2 ≤ ‖u‖*‖d₂‖ := by
  rw [← real_inner_self_eq_norm_sq,h.inner_parts h₂]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

set_option maxHeartbeats 6100000 in
theorem cauchySeq_of_base_and_bounded_spatialJets {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (W : ℕ → List (Fin 3) → C(I,HilbertSpatialL2 E))
    (hD : ∀ n t l e, IsSpatialWeakDerivative (axis e) (W n l t) (W n (e :: l) t))
    (hB : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖W n l‖ ≤ C)
    (hBase : CauchySeq (fun n => W n [])) (l : List (Fin 3)) :
    CauchySeq (fun n => W n l) := by
  induction l with
  | nil => exact hBase
  | cons e l ih =>
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨D,hD₀,hBd⟩ := hB (e :: e :: l)
    let δ := ε^2/(8*(D+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.1 ih δ hδ
    refine ⟨N,fun m hm n hn => ?_⟩
    have hSmall : ‖W m l-W n l‖ < δ := by
      simpa only [dist_eq_norm] using hN m hm n hn
    have hNorm : ‖W m (e :: l)-W n (e :: l)‖ ≤ ε/2 := by
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro t
      change ‖W m (e :: l) t-W n (e :: l) t‖ ≤ ε/2
      have h := ((hD m t l e).sub (hD n t l e)).intermediate_norm_sq_le
        ((hD m t (e :: l) e).sub (hD n t (e :: l) e))
      have hFirst : ‖W m l t-W n l t‖ ≤ δ :=
        ((W m l-W n l).norm_coe_le_norm t).trans hSmall.le
      have hSecond : ‖W m (e :: e :: l) t-W n (e :: e :: l) t‖ ≤ 2*D := by
        apply (norm_sub_le _ _).trans
        rw [two_mul]
        exact add_le_add (((W m (e :: e :: l)).norm_coe_le_norm t).trans (hBd m))
          (((W n (e :: e :: l)).norm_coe_le_norm t).trans (hBd n))
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h.trans ?_)
      calc
        _ ≤ δ*(2*D) := mul_le_mul hFirst hSecond (norm_nonneg _) hδ.le
        _ ≤ δ*(2*(D+1)) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = (ε/2)^2 := by dsimp only [δ]; field_simp [show D+1 ≠ 0 by positivity] <;> ring
    rw [dist_eq_norm]
    exact hNorm.trans_lt (half_lt_self hε)

end ChaplyginBlowup
