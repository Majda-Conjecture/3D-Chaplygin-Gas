import ChaplyginBlowup.JacobiPhysicalCoefficients
import ChaplyginBlowup.SlabL2Slices
import ChaplyginBlowup.SlabOperatorField
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! The actual physical coefficients act on the mass-normalised graph by pullback. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private abbrev LabelL2 := Lp Space 2 (volume : Measure Space)

/-- An essentially bounded Eulerian coefficient becomes the same pointwise
operator field after flow pullback. -/
theorem exists_pulledSlabOperator {T C : ℝ} (hC : 0 ≤ C) {X : SpaceTime → Space}
    (hX : Measure.QuasiMeasurePreserving (flowLift X) (slabVolume T) (slabVolume T))
    {A : SpaceTime → Space →L[ℝ] Space}
    (hA : AEStronglyMeasurable A (slabVolume T)) (hb : ∀ᵐ y ∂slabVolume T, ‖A y‖ ≤ C) :
    ∃ M : TimeL2 T LabelL2 →L[ℝ] TimeL2 T LabelL2, ‖M‖ ≤ C ∧
      ∀ u : TimeL2 T LabelL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        M u t a = A (flowLift X (t, a)) (u t a) := by
  let B := A ∘ flowLift X
  have hm : AEStronglyMeasurable B (slabVolume T) := hA.comp_quasiMeasurePreserving hX
  have hb' : ∀ᵐ z ∂slabVolume T, ‖B z‖ ≤ C := hX.ae hb
  rw [slabVolume_eq_prod] at hm hb'
  exact exists_slabOperator_of_memLp hC (memLp_top_of_bound hm C hb') hb'

set_option maxHeartbeats 4800000 in
/-- Lift the physical signed curvature and the bounded scalar drift from the
manuscript to the actual label-space Hilbert operators. -/
theorem exists_jacobiSlabOperators_of_contDiffTwo {T k₀ b₀ c₀ k : ℝ}
    (hk₀ : 0 ≤ k₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀) {U : Set SpaceTime} (hU : IsOpen U)
    (hSlab : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : Measure.QuasiMeasurePreserving (flowLift X) (slabVolume T) (slabVolume T))
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U) (hρ₀ : ∀ y ∈ U, ρ y ≠ 0)
    (hbm : AEStronglyMeasurable b (slabVolume T))
    (hK : ∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ k₀)
    (hb : ∀ᵐ y ∂slabVolume T, |b y| ≤ b₀)
    (hc : ∀ᵐ y ∂slabVolume T, ‖b y • velocityJacobian v y‖ ≤ c₀)
    (hk : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q, q⟫ ≤ k * ‖q‖ ^ 2) :
    ∃ K B C : TimeL2 T LabelL2 →L[ℝ] TimeL2 T LabelL2,
      ‖B‖ ≤ b₀ ∧ ‖C‖ ≤ c₀ ∧ (∀ u, ⟪K u, u⟫ ≤ k * ‖u‖ ^ 2) ∧
      ∀ u : TimeL2 T LabelL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        let y := flowLift X (t, a)
        K u t a = jacobiCurvature ρ v y (u t a) ∧
        B u t a = b y • u t a ∧ C u t a = b y • velocityJacobian v y (u t a) := by
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hA : AEStronglyMeasurable (velocityJacobian v) (slabVolume T) :=
    ((velocityJacobian_contDiffOn_one_of_two hU hv).continuousOn.mono hSlab).aestronglyMeasurable hS
  let L (y : SpaceTime) := b y • (1 : Space →L[ℝ] Space)
  have hLm : AEStronglyMeasurable L (slabVolume T) := hbm.smul aestronglyMeasurable_const
  have hL : ∀ᵐ y ∂slabVolume T, ‖L y‖ ≤ b₀ := by
    filter_upwards [hb] with y hy
    have hId : ‖(1 : Space →L[ℝ] Space)‖ ≤ 1 := norm_id_le
    simp only [L, norm_smul, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left hId (abs_nonneg _)).trans_eq (mul_one _)).trans hy
  let M (y : SpaceTime) := b y • velocityJacobian v y
  have hMm : AEStronglyMeasurable M (slabVolume T) := hbm.smul hA
  have hMc : ∀ᵐ y ∂slabVolume T, ‖M y‖ ≤ c₀ := hc
  have hKm : AEStronglyMeasurable (jacobiCurvature ρ v) (slabVolume T) :=
    ((jacobiCurvature_continuousOn_of_contDiffTwo hU hv hρ hρ₀).mono hSlab).aestronglyMeasurable hS
  obtain ⟨K, _, hKrep⟩ := exists_pulledSlabOperator (A := jacobiCurvature ρ v) hk₀ hX hKm hK
  obtain ⟨B, hBbound, hBrep⟩ := exists_pulledSlabOperator (A := L) hb₀ hX hLm hL
  obtain ⟨C, hCbound, hCrep⟩ := exists_pulledSlabOperator (A := M) hc₀ hX hMm hMc
  have hk' : ∀ᵐ z ∂slabVolume T, ∀ q : Space,
      ⟪jacobiCurvature ρ v (flowLift X z) q, q⟫ ≤ k * ‖q‖ ^ 2 :=
    (hX.ae hk).mono fun z hz q => (jacobiCurvature_quadratic_eq ρ v (flowLift X z) q).trans_le (hz q)
  rw [slabVolume_eq_prod] at hk'
  have hkt : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), ∀ q : Space,
      ⟪jacobiCurvature ρ v (flowLift X (t, a)) q, q⟫ ≤ k * ‖q‖ ^ 2 :=
    Measure.ae_ae_of_ae_prod hk'
  have hKquad (u : TimeL2 T LabelL2) : ⟪K u, u⟫ ≤ k * ‖u‖ ^ 2 :=
    slabOperator_quadratic_le (μ := (volume : Measure Space))
      (fun t a => jacobiCurvature ρ v (flowLift X (t, a))) K hKrep hkt u
  refine ⟨K, B, C, hBbound, hCbound, hKquad, ?_⟩
  intro u
  filter_upwards [hKrep u, hBrep u, hCrep u] with t htK htB htC
  filter_upwards [htK, htB, htC] with a haK haB haC
  exact ⟨haK, by simpa only [L, smul_apply, one_apply_eq_self] using haB,
    by simpa only [M, smul_apply] using haC⟩

theorem exists_jacobiSlabOperators {T k₀ b₀ c₀ k : ℝ}
    (hk₀ : 0 ≤ k₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀) {U : Set SpaceTime} (hU : IsOpen U)
    (hSlab : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : Measure.QuasiMeasurePreserving (flowLift X) (slabVolume T) (slabVolume T))
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ y ∈ U, ρ y ≠ 0)
    (hbm : AEStronglyMeasurable b (slabVolume T))
    (hK : ∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ k₀)
    (hb : ∀ᵐ y ∂slabVolume T, |b y| ≤ b₀)
    (hc : ∀ᵐ y ∂slabVolume T, ‖b y • velocityJacobian v y‖ ≤ c₀)
    (hk : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q, q⟫ ≤ k * ‖q‖ ^ 2) :
    ∃ K B C : TimeL2 T LabelL2 →L[ℝ] TimeL2 T LabelL2,
      ‖B‖ ≤ b₀ ∧ ‖C‖ ≤ c₀ ∧ (∀ u, ⟪K u, u⟫ ≤ k * ‖u‖ ^ 2) ∧
      ∀ u : TimeL2 T LabelL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        let y := flowLift X (t, a)
        K u t a = jacobiCurvature ρ v y (u t a) ∧
        B u t a = b y • u t a ∧ C u t a = b y • velocityJacobian v y (u t a) :=
  exists_jacobiSlabOperators_of_contDiffTwo hk₀ hb₀ hc₀ hU hSlab hX
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hρ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hρ₀ hbm hK hb hc hk

end ChaplyginBlowup.Acoustic
