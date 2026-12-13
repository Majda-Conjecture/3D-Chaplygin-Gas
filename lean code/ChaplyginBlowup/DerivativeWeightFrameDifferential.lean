import ChaplyginBlowup.DerivativeWeightProduct

/-! Differentiating the actual flow differential precomposed with the
fixed reference frame costs exactly one spatial derivative. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.DerivativeWeight

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 10500000 in
theorem norm_iteratedFDerivWithin_precomp_fderiv_le {O : Set D} (hO : IsOpen O)
    {x : D} (hx : x ∈ O) (X : D → F) (hX : ContDiffOn ℝ ∞ X O) (R : E →L[ℝ] D) :
    let Q (y : D) := (fderiv ℝ X y).comp R
    ContDiffOn ℝ ∞ Q O ∧
      ∀ m, ‖iteratedFDerivWithin ℝ m Q O x‖ ≤ ‖R‖*‖iteratedFDerivWithin ℝ (m+1) X O x‖ := by
  intro Q
  let L := (compL ℝ E D F).flip R
  have hL : ‖L‖ ≤ ‖R‖ := by
    apply L.opNorm_le_bound (norm_nonneg R)
    intro B
    exact (B.opNorm_comp_le R).trans_eq (mul_comm _ _)
  have hA : ContDiffOn ℝ ∞ (fderiv ℝ X) O := hX.fderiv_of_isOpen hO (show ∞+1 ≤ ∞ from le_rfl)
  have hQ : ContDiffOn ℝ ∞ Q O := L.contDiff.comp_contDiffOn hA
  refine ⟨hQ,fun m => ?_⟩
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hWithin : EqOn (fderiv ℝ X) (fderivWithin ℝ X O) O :=
    fun _ hy => (fderivWithin_of_isOpen hO hy).symm
  rw [show Q = L ∘ fderiv ℝ X by rfl, L.iteratedFDerivWithin_comp_left (hA x hx) hO.uniqueDiffOn hx hm,
    iteratedFDerivWithin_congr hWithin hx, ← norm_iteratedFDerivWithin_fderivWithin hO.uniqueDiffOn hx]
  exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

set_option maxHeartbeats 10000000 in
theorem exists_precomp_fderiv_le_shifted_weight : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {O : Set D} (_hO : IsOpen O) {x : D} (_hx : x ∈ O) (X : D → F) (_hX : ContDiffOn ℝ ∞ X O)
      (R : E →L[ℝ] D) {A r CX θ : ℝ}, 0 ≤ A → 1 ≤ r → 0 ≤ CX → 0 < θ → θ ≤ 1 →
      (∀ m, ‖iteratedFDerivWithin ℝ (m+1) X O x‖ ≤ CX*weight (m+1) A r) →
      let Q (y : D) := (fderiv ℝ X y).comp R
      let A' := A+θ*(1+A)
      let HQ := ‖R‖*CX*r*Real.exp (Cshift*(1+A)*2^16*(θ⁻¹)^15)
      ContDiffOn ℝ ∞ Q O ∧ ∀ m, ‖iteratedFDerivWithin ℝ m Q O x‖ ≤ HQ*weight m A' r := by
  obtain ⟨Cshift,hCshift,shift⟩ := lemma_3_4
  refine ⟨Cshift,hCshift,?_⟩
  intro O hO x hx X hX R A r CX θ hA hr hCX hθ hθ₁ hJet Q A' HQ
  have h := norm_iteratedFDerivWithin_precomp_fderiv_le hO hx X hX R
  refine ⟨h.1,fun m => (h.2 m).trans ?_⟩
  have hShift := (shift m 1 A 0 r θ hA le_rfl hr hθ hθ₁).1
  have hShift' : weight (m+1) A r ≤ r*Real.exp (Cshift*(1+A)*2^16*(θ⁻¹)^15)*weight m A' r := by
    simpa [A',one_add_one_eq_two] using hShift
  calc
    _ ≤ ‖R‖*(CX*weight (m+1) A r) := mul_le_mul_of_nonneg_left (hJet m) (norm_nonneg R)
    _ ≤ ‖R‖*(CX*(r*Real.exp (Cshift*(1+A)*2^16*(θ⁻¹)^15)*weight m A' r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hShift' hCX) (norm_nonneg R)
    _ = _ := by dsimp only [HQ]; ring

end ChaplyginBlowup.DerivativeWeight
