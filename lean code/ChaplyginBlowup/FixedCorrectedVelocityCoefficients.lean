import ChaplyginBlowup.PiolaFixedCoefficientSlabContinuous
import ChaplyginBlowup.JacobiMaterialCoefficientBounds

/-! The three physical coefficients in the corrected material equation
are built from the actual background through its fixed Sobolev order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 8000000 in
theorem exists_fixed_correctedVelocityCoefficients (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a R : ℝ}, 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ (v : SpaceTime → Space) (c γ : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    ContinuousOn v (slabInterior T) → ContinuousOn (velocityJacobian v) (slabInterior T) →
    ContinuousOn γ (slabInterior T) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    let N := (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E
    ∃ K : CorrectedVelocityMatrix → List Space → SpaceTime → Space →L[ℝ] Space,
      (∀ k, FinitePiolaSpatialCoefficients T (b+2) (K k)) ∧
      (∀ k y, y ∈ (slabInterior T : Set SpaceTime) → K k [] y = k.field a R v γ y) ∧
      ∀ k (l : List (Fin 3)), l.length ≤ b → ∀ᵐ y ∂labelSlabMeasure T, ‖K k (l.map axis) y‖ ≤ C*N := by
  obtain ⟨B,hB,hMatrix⟩ := exists_correctedMaterial_matrix_word_bounds
  obtain ⟨L,hL,hConstruct⟩ := exists_piolaFixedCoefficientSlab_of_continuousSlices
  let C₀ := 1+(2:ℝ)^(b+2)*((3:ℝ)/2*(2:ℝ)^((b+3)^2))
  refine ⟨L*(B*C₀),by dsimp only [C₀]; positivity,?_⟩
  intro T a R hR ha v c γ I hv hDv hΓ hvx hcx hΓx Bg Γ E hBg hΓj hBg₀ hΓ₀ N
  have hR₀ := zero_lt_one.trans_le hR
  let F (k : CorrectedVelocityMatrix) := k.field a R v γ
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hWeight : ContinuousOn (fun y => ⟪v y,conjugatingLogGradient a R y.2⟫) (slabInterior T) :=
    hv.inner ((conjugatingLogGradient_contDiff a hR₀).continuous.comp continuous_snd).continuousOn
  have hFc (k : CorrectedVelocityMatrix) : ContinuousOn (F k) (slabInterior T) := by
    cases k with
    | transposeJacobian => exact adj.continuous.comp_continuousOn hDv
    | weightDrift => exact hDv.sub (hWeight.smul continuousOn_const)
    | massResidual => exact hDv.sub (hΓ.smul continuousOn_const)
  have hRaw := hMatrix (a := a) hR₀ (b+2) v c γ Bg Γ E hBg hΓj hBg₀ hΓ₀ hvx hcx hΓx
  have hN : 0 ≤ N := by dsimp only [N,weightedInverseBackgroundSobolevNorm]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hW : |a| *(max 1 (R⁻¹))^(b+2+1)*(2:ℝ)^((b+2+1)^2) ≤ (3:ℝ)/2*(2:ℝ)^((b+3)^2) := by
    rw [max_eq_left (inv_le_one_of_one_le₀ hR),one_pow,mul_one,show b+2+1 = b+3 by omega]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hData (t : I) (k : CorrectedVelocityMatrix) :
      CoordinateL2Bound (fun x => spatialOperatorEntries (F k (t,x)-0)) (b+2) (B*C₀*N) := by
    intro l hl
    obtain ⟨hMem,hBound⟩ := (hRaw t k).2 l hl
    simp only [sub_zero]
    refine ⟨hMem,hBound.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ hN
    apply mul_le_mul_of_nonneg_left _ hB.le
    exact add_le_add (le_rfl : (1:ℝ) ≤ 1)
      (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (2:ℝ)^(b+2)))
  have hEach (k : CorrectedVelocityMatrix) :=
    hConstruct hb (F := F k) 0 (mul_nonneg (mul_nonneg hB.le hC₀) hN)
      (fun t ht => (hRaw ⟨t,Ioo_subset_Icc_self ht⟩ k).1) (hFc k)
      ((ae_timeInterior T).mono fun t ht => hData ⟨t,Ioo_subset_Icc_self ht⟩ k)
  choose K hK hRep hCap using hEach
  refine ⟨K,hK,?_,?_⟩
  · intro k y hy
    exact congrFun (hRep k [] y.1 hy.1) y.2
  · intro k l hl
    filter_upwards [hCap k l hl] with y hy
    simpa only [norm_zero,zero_add,← mul_assoc] using hy

end ChaplyginBlowup.Acoustic
