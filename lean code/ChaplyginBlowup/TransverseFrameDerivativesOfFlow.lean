import ChaplyginBlowup.DerivativeWeightFrameDifferential
import ChaplyginBlowup.DerivativeWeightComposition
import ChaplyginBlowup.Equation

/-! The geometric coefficients are the differential of the given flow
and its product with the actual velocity Jacobian along that flow. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 16500000 in
theorem exists_transverseFrame_iteratedFDerivWithin_le_weight_of_flow :
    ∃ Cx Cv : ℝ, 0 < Cx ∧ 0 < Cv ∧
    ∀ {O : Set D} {U : Set Space} (_hO : IsOpen O) (_hU : IsOpen U) {x : D} (_hx : x ∈ O)
      (X : D → Space) (v : Space → Space) (_hX : ContDiffOn ℝ ∞ X O) (_hv : ContDiffOn ℝ ∞ v U)
      (_hMap : MapsTo X O U) (R : E →L[ℝ] D) {A rX rv HX Hv θ : ℝ},
    0 ≤ A → 1 ≤ rX → 1 ≤ rv → 0 ≤ HX → 0 ≤ Hv → 0 < θ → θ ≤ 1 →
    (∀ j > 0, ‖iteratedFDerivWithin ℝ j X O x‖ ≤ HX*weight j A rX) →
    (∀ j > 0, ‖iteratedFDerivWithin ℝ j v U (X x)‖ ≤ Hv*weight j A rv) →
    let Q (y : D) := (fderiv ℝ X y).comp R
    let M (y : D) := fderiv ℝ v (X y)
    let Q₁ (y : D) := (M y).comp (Q y)
    let A' := A+θ*(1+A)
    let CQ := ‖R‖*HX*rX*Real.exp (Cx*(1+A)*2^16*(θ⁻¹)^15)
    let CM := Hv*rv*Real.exp (Cv*(1+A)*2^16*(θ⁻¹)^15)
    let RM := rX*(HX*rv+2)*Real.exp A'
    ContDiffOn ℝ ∞ Q O ∧ ContDiffOn ℝ ∞ Q₁ O ∧
    ∀ m, ‖iteratedFDerivWithin ℝ m Q O x‖ ≤ CQ*weight m A' rX ∧
      ‖iteratedFDerivWithin ℝ m Q₁ O x‖ ≤ (3*CM*CQ)*weight m A' (max RM rX) := by
  obtain ⟨Cx,hCx,frame⟩ := exists_precomp_fderiv_le_shifted_weight (D := D) (E := E) (F := Space)
  obtain ⟨Cv,hCv,velocity⟩ := exists_precomp_fderiv_le_shifted_weight (D := Space) (E := Space) (F := Space)
  refine ⟨Cx,Cv,hCx,hCv,?_⟩
  intro O U hO hU x hx X v hX hv hMap R A rX rv HX Hv θ hA hrX hrv hHX hHv hθ hθ₁ hXJets hVJets Q M Q₁ A' CQ CM RM
  have hQdata := frame hO hx X hX R hA hrX hHX hθ hθ₁ (fun m => hXJets _ (Nat.succ_pos m))
  have hVdata := velocity hU (hMap hx) v hv (ContinuousLinearMap.id ℝ Space) hA hrv hHv hθ hθ₁
    (fun m => hVJets _ (Nat.succ_pos m))
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hAle : A ≤ A' := by dsimp only [A']; exact le_add_of_nonneg_right (by positivity)
  have hCQ : 0 ≤ CQ := by dsimp only [CQ]; positivity
  have hCM : 0 ≤ CM := by dsimp only [CM]; positivity
  have hRM : 0 ≤ RM := by dsimp only [RM]; positivity
  have hDeriv : ContDiffOn ℝ ∞ (fderiv ℝ v) U :=
    hv.fderiv_of_isOpen hU (show ∞+1 ≤ ∞ from le_rfl)
  have hM : ContDiffOn ℝ ∞ M O := hDeriv.comp hX hMap
  have hQ : ContDiffOn ℝ ∞ Q O := hQdata.1
  have hQ₁ : ContDiffOn ℝ ∞ Q₁ O := hM.clm_comp hQ
  have hX' (j : ℕ) (hj : 0 < j) : ‖iteratedFDerivWithin ℝ j X O x‖ ≤ HX*weight j A' rX := by
    refine (hXJets j hj).trans (mul_le_mul_of_nonneg_left ?_ hHX)
    unfold weight
    gcongr
  have hV' (j : ℕ) : ‖iteratedFDerivWithin ℝ j (fderiv ℝ v) U (X x)‖ ≤ CM*weight j A' rv := by
    have h := hVdata.2 j
    simpa [ContinuousLinearMap.comp_id,CM, norm_id] using h
  have hMJet (j : ℕ) : ‖iteratedFDerivWithin ℝ j M O x‖ ≤ CM*weight j A' RM :=
    norm_iteratedFDerivWithin_comp_le_weight hx hO.uniqueDiffOn hU.uniqueDiffOn hMap hX hDeriv
      hA' hCM hHX (zero_le_one.trans hrX) (zero_le_one.trans hrv) hV' hX' j
  refine ⟨hQ,hQ₁,fun m => ⟨hQdata.2 m,?_⟩⟩
  exact norm_iteratedFDerivWithin_bilinear_le_weight (compL ℝ E Space Space) (norm_compL_le ℝ E Space Space)
    hx hO.uniqueDiffOn hM hQ hA' hRM (zero_le_one.trans hrX) hCM hCQ hMJet hQdata.2 m

end ChaplyginBlowup.Ray
