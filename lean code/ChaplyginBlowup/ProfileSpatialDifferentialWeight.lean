import ChaplyginBlowup.ProfileOrderedFDerivNorm
import ChaplyginBlowup.DerivativeWeightFrameDifferential

/-! The ordered jets of the actual label-angle differential cost one
derivative. The coordinate comparison is absorbed in the radius. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 12500000 in
theorem norm_orderedWordJet_profile_spatialDifferential_le {O : Set (Space × ℝ)} (hO : IsOpen O)
    {u : Space × ℝ → E} (hu : ContDiffOn ℝ ∞ u O) {x : Space × ℝ} (hx : x ∈ O) (m : ℕ) :
    ‖orderedWordJet transverseLabelAngleAxis (fderiv ℝ u) x m‖ ≤
      4*(8:ℝ)^m*‖orderedWordJet transverseLabelAngleAxis u x (m+1)‖ := by
  let D := fderiv ℝ u
  have hD : ContDiffOn ℝ ∞ D O := hu.fderiv_of_isOpen hO (m := ∞) (by simp)
  let B := ‖iteratedFDerivWithin ℝ m D O x‖
  let C := B/(m.factorial:ℝ)^2
  have hFac : C*(m.factorial:ℝ)^2 = B := div_mul_cancel₀ _ (by positivity)
  have h₀ : C*weight m 0 1 = B := by simpa [weight] using hFac
  have h₁ := norm_transverseLabelAngle_orderedWordJet_le_weight hO hx D hD m h₀.ge
  have h₂ : ‖iteratedFDerivWithin ℝ m D O x‖ ≤ ‖iteratedFDerivWithin ℝ (m+1) u O x‖ := by
    simpa only [comp_id,norm_id,one_mul] using
      (norm_iteratedFDerivWithin_precomp_fderiv_le hO hx u hu (ContinuousLinearMap.id ℝ (Space × ℝ))).2 m
  have h₃ := norm_iteratedFDerivWithin_le_labelAngle_jet hO hx u hu (m+1)
  calc
    _ ≤ C*weight m 0 (2*1) := h₁
    _ = 2^m*B := by simp [weight,← hFac]; ring
    _ ≤ 2^m*‖iteratedFDerivWithin ℝ (m+1) u O x‖ := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ 2^m*(4^(m+1)*‖orderedWordJet transverseLabelAngleAxis u x (m+1)‖) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by rw [show (8:ℝ) = 2*4 by norm_num,mul_pow,pow_succ]; ring

set_option maxHeartbeats 16500000 in
theorem exists_profile_spatialDifferential_le_shifted_weight : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {O : Set (Space × ℝ)} (_hO : IsOpen O) {u : Space × ℝ → E} (_hu : ContDiffOn ℝ ∞ u O)
      {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
      (label : X → Space × ℝ) (_hLabel : Continuous label) (_hIn : ∀ x, label x ∈ O)
      (q : ℝ) {ν : Measure X} {p : ℝ≥0∞} {A r H θ : ℝ},
      0 ≤ A → 1 ≤ r → 0 ≤ H → 0 < θ → θ ≤ 1 →
      let U (m : ℕ) (x : X) := q • orderedWordJet transverseLabelAngleAxis u (label x) m
      let D (m : ℕ) (x : X) := q • orderedWordJet transverseLabelAngleAxis (fderiv ℝ u) (label x) m
      (∀ m, MemLp (U (m+1)) p ν ∧ lpNorm (U (m+1)) p ν ≤ H*weight (m+1) A r) →
      ∀ m, MemLp (D m) p ν ∧ lpNorm (D m) p ν ≤
        (4*H*r*Real.exp (Cshift*(1+A)*2^16*(θ⁻¹)^15))*weight m (A+θ*(1+A)) (8*r) := by
  obtain ⟨Cshift,hCshift,shift⟩ := lemma_3_4
  refine ⟨Cshift,hCshift,?_⟩
  intro O hO u hu X _ _ _ _ label hLabel hIn q ν p A r H θ hA hr hH hθ hθ₁ U D hBudget m
  let F := fderiv ℝ u
  have hF : ContDiffOn ℝ ∞ F O := hu.fderiv_of_isOpen hO (m := ∞) (by simp)
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → Fin 4 => (Space × ℝ) →L[ℝ] E)).symm
  have hWord (w : Fin m → Fin 4) :
      Continuous (fun x => orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ w)) F (label x)) :=
    (orderedDerivative_contDiffOn hO _ hF).continuousOn.comp_continuous hLabel hIn
  have hD : Continuous (D m) := (L.continuous.comp (continuous_pi hWord)).const_smul q
  have hPt (x : X) : ‖D m x‖ ≤ (4*(8:ℝ)^m)*‖U (m+1) x‖ := by
    simp only [D,U,norm_smul]
    have h := mul_le_mul_of_nonneg_left (norm_orderedWordJet_profile_spatialDifferential_le hO hu (hIn x) m)
      (norm_nonneg q)
    exact h.trans_eq (by ring)
  let _ := secondCountableTopologyEither_of_left X (FiniteL2Array (Fin m → Fin 4) ((Space × ℝ) →L[ℝ] E))
  obtain ⟨hm,hNorm⟩ := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hD.aestronglyMeasurable
    (hBudget m).1 (by positivity) hPt
  have hShift : weight (m+1) A r ≤ r*Real.exp (Cshift*(1+A)*2^16*(θ⁻¹)^15)*weight m (A+θ*(1+A)) r := by
    simpa [one_add_one_eq_two] using (shift m 1 A 0 r θ hA le_rfl hr hθ hθ₁).1
  use hm
  calc
    _ ≤ (4*8^m)*(H*weight (m+1) A r) := hNorm.trans (mul_le_mul_of_nonneg_left (hBudget m).2 (by positivity))
    _ ≤ (4*8^m)*(H*(r*Real.exp (Cshift*(1+A)*2^16*(θ⁻¹)^15)*weight m (A+θ*(1+A)) r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hShift hH) (by positivity)
    _ = _ := by simp only [weight,mul_pow]; ring

end ChaplyginBlowup.Ray
