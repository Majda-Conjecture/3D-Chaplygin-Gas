import ChaplyginBlowup.AcousticFeedbackCommutatorWord
import ChaplyginBlowup.SpatialWordTimeControl
import ChaplyginBlowup.WeightedPhysicalSobolevTrace

/-! The actual feedback commutator is dominated by an L² time
function built from preceding acoustic derivative norms. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 19500000 in
/-- Lift the finite spatial commutator estimate to the time budget of
the same acoustic trace. A zero low-order norm is allowed. -/
theorem exists_tame_acousticFeedbackCommutator_timeControl
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (hT : 0 ≤ T) (w : List (Fin 3)) (b : ℕ), let m := w.length
    4 ≤ b → b < m →
    ∀ (Q : Icc (0:ℝ) T → Space → AcousticFibre →L[ℝ] AcousticFibre)
      (Q₀ : Space → AcousticFibre →L[ℝ] AcousticFibre),
    (∀ t, ContDiff ℝ ∞ (Q t)) → ContDiff ℝ ∞ Q₀ →
    ∀ (U : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (m-1) (fun l => U l t)) →
    ∀ {B₀ B₁ D : ℝ}, 0 < B₀ → 0 ≤ B₁ → 0 ≤ D →
    (∀ s : Icc (0:ℝ) T,
      let A (l : List Space) := orderedDerivative l
        (fun x => hilbertOperatorEntries basis (Q s x-Q₀ x))
      (∀ l, l.length ≤ m → MemLp (A l) 2 (volume : Measure Space)) ∧
      (∀ l : List (Fin 3), l.length ≤ b → lpNorm (A (l.map axis)) 2 volume ≤ B₀) ∧
      ∀ l : List (Fin 3), l.length ≤ m → lpNorm (A (l.map axis)) 2 volume ≤ B₁) →
    (∀ l : List (Fin 3), l ≠ [] → l.length ≤ m → ∀ x, ‖orderedDerivative (l.map axis) Q₀ x‖ ≤ D) →
    let V (l : List Space) := traceToLp hT (U l)
    (∀ s : Icc (0:ℝ) T, MemLp (acousticFeedbackCommutatorWord (Q s) (fun l => U l s) w) 2
      (volume : Measure Space)) ∧
    ∃ g : TimeL2 T ℝ,
      (∀ᵐ t ∂timeMeasure T, let s := projIcc 0 T hT t
        lpNorm (acousticFeedbackCommutatorWord (Q s) (fun l => U l s) w) 2 volume ≤ ‖g t‖) ∧
      ‖g‖ ≤ (2:ℝ)^m*C*B₁*‖timeSpatialWordControl V b‖+
        (2:ℝ)^m*(C*B₀+D)*‖timeSpatialWordControl V (m-1)‖ := by
  obtain ⟨C,hC,hEst⟩ := exists_tame_acousticFeedbackCommutatorWord_bound basis
  refine ⟨C,hC,?_⟩
  intro T hT w b m hb hbm Q Q₀ hQ hQ₀ U hU B₀ B₁ D hB₀ hB₁ hD hCoeff hFixed V
  let A := (2:ℝ)^m*C*B₁
  let B := (2:ℝ)^m*(C*B₀+D)
  let x := timeSpatialWordControl V b
  let y := timeSpatialWordControl V (m-1)
  let g : TimeL2 T ℝ := A • x+B • y
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRep : ∀ᵐ t ∂timeMeasure T, ∀ j : ℕ, ∀ i : Fin j → Fin 3,
      V ((List.ofFn i).map axis) t = U ((List.ofFn i).map axis) (projIcc 0 T hT t) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => traceToLp_ae hT (U ((List.ofFn i).map axis))
  refine ⟨?_,g,?_,?_⟩
  · intro s
    let W (l : List Space) := U l s
    let K := spatialWordNormSum W (m-1)
    have hK : 0 ≤ K := spatialWordNormSum_nonneg _ _
    have hCap (j : ℕ) (hj : j ≤ m-1) : spatialWordMaximum W j ≤ K := by
      apply Finset.sup'_le
      intro i _
      exact norm_coordinateWord_le_spatialWordNormSum W hj i
    have hS := hEst w b hb hbm (hQ s) hQ₀ W (hU s)
      (hCoeff s).1 hB₀ (add_pos_of_nonneg_of_pos hK zero_lt_one) hD
      (hCoeff s).2.1 (hCoeff s).2.2
      (fun j hj => (hCap j (by omega)).trans (le_add_of_nonneg_right zero_le_one)) hCap hFixed
    exact hS.1
  · filter_upwards [hRep,timeSpatialWordControl_dominates V b,
      timeSpatialWordControl_dominates V (m-1),Lp.coeFn_add (A • x) (B • y),
      Lp.coeFn_smul A x,Lp.coeFn_smul B y] with t hRepT hx hy hSum hxS hyS
    let s := projIcc 0 T hT t
    let W (l : List Space) := U l s
    have hWords (j : ℕ) : spatialWordMaximum W j = spatialWordMaximum (fun l => V l t) j := by
      simp only [spatialWordMaximum,W,s,← hRepT j]
    have hg : g t = A*x t+B*y t := by
      change g t = (A • x) t+(B • y) t at hSum
      rw [hSum,show (A • x) t = A • x t from hxS,show (B • y) t = B • y t from hyS]
      rfl
    have hAt {δ : ℝ} (hδ : 0 < δ) := hEst w b hb hbm (hQ s) hQ₀ W (hU s)
      (hCoeff s).1 hB₀ (add_pos_of_nonneg_of_pos hx.1 hδ) hD (hCoeff s).2.1 (hCoeff s).2.2
      (fun j hj => (hWords j).trans_le ((hx.2 j hj).trans (le_add_of_nonneg_right hδ.le)))
      (fun j hj => (hWords j).trans_le (hy.2 j hj)) hFixed
    rw [hg,Real.norm_of_nonneg (add_nonneg (mul_nonneg hA hx.1) (mul_nonneg hB hy.1))]
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε/(1+A)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hMax : max (B₁*(x t+δ)) (B₀*y t) ≤ B₁*(x t+δ)+B₀*y t :=
      max_le (le_add_of_nonneg_right (mul_nonneg hB₀.le hy.1))
        (le_add_of_nonneg_left (mul_nonneg hB₁ (add_nonneg hx.1 hδ.le)))
    have hSmall : A*δ ≤ ε := calc
      _ ≤ (1+A)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
      _ = ε := by dsimp only [δ]; field_simp [show 1+A ≠ 0 by linarith]
    calc
      _ ≤ _ := (hAt hδ).2
      _ ≤ (2:ℝ)^m*C*(B₁*(x t+δ)+B₀*y t)+(2:ℝ)^m*D*y t :=
        add_le_add (mul_le_mul_of_nonneg_left hMax (by positivity)) le_rfl
      _ = (A*x t+B*y t)+A*δ := by dsimp only [A,B]; ring
      _ ≤ _ := add_le_add le_rfl hSmall
  · simpa only [g,norm_smul,Real.norm_of_nonneg hA,Real.norm_of_nonneg hB] using
      norm_add_le (A • x) (B • y)

end ChaplyginBlowup.Acoustic
