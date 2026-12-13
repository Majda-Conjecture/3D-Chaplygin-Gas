import ChaplyginBlowup.SpatialWeakCommutator
import ChaplyginBlowup.SmoothSpatialWeakJets

/-! A uniform derivative bound passes to the same weak derivative of
an L² limit. This permits applying the smooth flow composition
estimate to a spatial mollification of a physical trace. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace Topology

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem exists_weakSpatialJets_of_smooth {f : Space → K}
    (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (hMem : ∀ l : List Space, l.length ≤ n → MemLp (orderedDerivative l f) 2 (volume : Measure Space)) :
    ∃ U : List Space → HilbertSpatialL2 K,
      HasSpatialWeakDerivativesTo n U ∧
      ∀ l : List Space, l.length ≤ n → (U l : Space → K) =ᵐ[volume] orderedDerivative l f := by
  classical
  let U (l : List Space) : HilbertSpatialL2 K :=
    if h : l.length ≤ n then (hMem l h).toLp _ else 0
  have hRep (l : List Space) (hl : l.length ≤ n) :
      (U l : Space → K) =ᵐ[volume] orderedDerivative l f := by
    rw [show U l = (hMem l hl).toLp (orderedDerivative l f) by
      simp only [U,dif_pos hl]]
    exact (hMem l hl).coeFn_toLp
  refine ⟨U,?_,hRep⟩
  intro l e hl
  have hD : Differentiable ℝ (orderedDerivative l f) :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)).differentiable (by simp)
  exact spatialWeakDerivative_of_differentiable_ae hD e (hRep l hl.le)
    (hRep (e::l) (by simpa only [List.length_cons,Nat.succ_le_iff] using hl))

theorem HasSpatialWeakDerivativesTo.norm_le_of_base_approximation {n : ℕ}
    {U : List Space → HilbertSpatialL2 K} (hU : HasSpatialWeakDerivativesTo n U)
    (V : ℕ → List Space → HilbertSpatialL2 K)
    (hV : ∀ k, HasSpatialWeakDerivativesTo n (V k))
    (hBase : Tendsto (fun k => V k []) atTop (𝓝 (U [])))
    (l : List Space) (hl : l.length ≤ n) {M : ℝ} (hM : ∀ k, ‖V k l‖ ≤ M) :
    ‖U l‖ ≤ M := by
  have hPair (w : List Space) (hw : w.length ≤ n) (φ : SpatialTest K) :
      Tendsto (fun k => ⟪V k w,spatialTestL2 φ⟫_ℝ) atTop (𝓝 ⟪U w,spatialTestL2 φ⟫_ℝ) := by
    induction w generalizing φ with
    | nil => exact hBase.inner tendsto_const_nhds
    | cons e w ih =>
      have hlen : w.length < n := by simpa only [List.length_cons,Nat.succ_le_iff] using hw
      let ψ : SpatialTest K := TestFunction.lineDerivCLM ℝ e φ
      have h := (ih hlen.le ψ).neg
      have he : (fun k => -⟪V k w,spatialTestL2 ψ⟫_ℝ) =
          (fun k => ⟪V k (e::w),spatialTestL2 φ⟫_ℝ) :=
        funext fun k => (hV k w e hlen φ).symm
      rw [he,← hU w e hlen φ] at h
      exact h
  have hTest (φ : SpatialTest K) : ‖⟪U l,spatialTestL2 φ⟫_ℝ‖ ≤ M*‖spatialTestL2 φ‖ :=
    le_of_tendsto (hPair l hl φ).norm (Eventually.of_forall fun k =>
      (norm_inner_le_norm (V k l) (spatialTestL2 φ)).trans
        (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)))
  have hBound (w : HilbertSpatialL2 K) : ‖⟪U l,w⟫_ℝ‖ ≤ M*‖w‖ := by
    refine (denseRange_spatialTestL2 (K := K)).induction_on w ?_ hTest
    exact isClosed_le (continuous_const.inner continuous_id).norm (continuous_const.mul continuous_norm)
  by_cases hZero : U l = 0
  · rw [hZero,norm_zero]
    exact (norm_nonneg (V 0 l)).trans (hM 0)
  · have h := hBound (U l)
    rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),pow_two] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hZero)

end ChaplyginBlowup
