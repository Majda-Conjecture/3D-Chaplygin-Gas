import ChaplyginBlowup.SlabMassGradientRegularity
import ChaplyginBlowup.SlabJointCoefficientDifference

/-! Recover the pressure for the differentiated weak equation from its
fixed mass projection. Dividing the density commutator by the original
positive density gives the raw vector source in the paper. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

set_option maxHeartbeats 4300000 in
theorem spaceFirstSlabMultiplier_slices_ae {T : ℝ}
    {A : SpaceTime → Space →L[ℝ] Space} (hA : MemLp A ⊤ (labelSlabMeasure T))
    (u : spaceFirstL2 T) :
    let L := (slabSpatialSlices T).symm
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      L (spaceFirstSlabMultiplier hA u) t x = A (t,x) (L u t x) := by
  intro L
  let E := spaceFirstSlabEquiv T
  let f := E.symm u
  let g := boundedL2Multiplier hA f
  have hf : E f = u := E.apply_symm_apply _
  have hg : L (spaceFirstSlabMultiplier hA u) = slabL2Slices T g := by
    rw [← hf,spaceFirstSlabMultiplier_apply]
    exact (slabSpatialSlices T).symm_apply_apply _
  have he : L u = slabL2Slices T f := by
    rw [← hf]
    exact (slabSpatialSlices T).symm_apply_apply _
  rw [hg,he]
  filter_upwards [slabL2Slices_ae g,slabL2Slices_ae f,
    Measure.ae_ae_of_ae_prod (boundedL2Multiplier_ae hA f)] with t h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with x h₁' h₂' h₃'
  rw [h₁',h₂']
  exact h₃'

set_option maxHeartbeats 4650000 in
theorem spaceFirstSlabMultiplier_leftInverse {T : ℝ}
    {A B : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ⊤ (labelSlabMeasure T)) (hB : MemLp B ⊤ (labelSlabMeasure T))
    (hAB : ∀ᵐ z ∂labelSlabMeasure T, ∀ x, A z (B z x) = x) (u : spaceFirstL2 T) :
    spaceFirstSlabMultiplier hA (spaceFirstSlabMultiplier hB u) = u := by
  let E := spaceFirstSlabEquiv T
  obtain ⟨f,rfl⟩ := E.surjective u
  rw [spaceFirstSlabMultiplier_apply,spaceFirstSlabMultiplier_apply]
  apply congrArg E
  apply Lp.ext
  filter_upwards [boundedL2Multiplier_ae hA (boundedL2Multiplier hB f),
    boundedL2Multiplier_ae hB f,hAB] with z h₁ h₂ h₃
  rw [h₁,h₂,h₃]

end ChaplyginBlowup.TimeSobolev

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 16500000 in
/-- Recover the physical mass source from the undifferentiated density and
the ordered density remainder already present in the projected equation. -/
theorem isMassSource_of_slabEquation_with_densityRemainder {T : ℝ}
    (ρ : ℝ → Space → ℝ) (hρ : ∀ t, MemLp (ρ t) ⊤ (volume : Measure Space))
    (hρ₀ : ∀ᵐ z ∂labelSlabMeasure T, ρ z.1 z.2 ≠ 0)
    (q u F : spaceFirstL2 T)
    (S : Variables ℝ) (hS : S.Sobolev (timeMeasure T))
    (hSq : ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x)) =ᵐ[volume]
      (slabSpatialSlices T).symm u t) :
    let A (z : SpaceTime) := densityOperator (ρ z.1) z.2
    let C (z : SpaceTime) := densityOperator (fun x => (ρ z.1 x)⁻¹) z.2
    ∀ (hA : MemLp A ⊤ (labelSlabMeasure T)) (hC : MemLp C ⊤ (labelSlabMeasure T)),
    let W := gradientSpace (volume : Measure Space)
    let M (t : ℝ) := spatialCoefficientL2 (densityOperator_memLp (hρ t))
    let B := spaceFirstSlabMultiplier hA
    let E := spaceFirstSlabEquiv T
    let L := (slabSpatialSlices T).symm
    let J : SlabFields T := E.symm (q+spaceFirstSlabMultiplier hC F)
    (∀ᵐ t ∂timeMeasure T, W.starProjection (M t (L u t)) =
      W.starProjection (L (B q+F) t)) →
    IsMassSource (timeMeasure T) ρ (J : SpaceTime → Space) S ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        J (t,x) = L q t x + (ρ t x)⁻¹ • L F t x := by
  intro A C hA hC W M B E L J hEq
  let Q := spaceFirstSlabMultiplier hC F
  have hInv : B Q = F := by
    apply spaceFirstSlabMultiplier_leftInverse hA hC _ F
    filter_upwards [hρ₀] with z hz
    intro x
    change (ρ z.1 z.2 • (1 : Space →L[ℝ] Space))
      ((ρ z.1 z.2)⁻¹ • (1 : Space →L[ℝ] Space) x) = x
    simp only [ContinuousLinearMap.smul_apply,one_apply_eq_self,smul_smul,mul_inv_cancel₀ hz,one_smul]
  have hRaw : L (q+Q) = slabL2Slices T J := by
    have hJ : E J = q+Q := E.apply_symm_apply _
    rw [← hJ]
    exact (slabSpatialSlices T).symm_apply_apply _
  have hJs : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      L (q+Q) t x = J (t,x) := hRaw.symm ▸ slabL2Slices_ae J
  constructor
  · have hJs' : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        J (t,x) = L (q+Q) t x := by
      filter_upwards [hJs] with t ht
      filter_upwards [ht] with x hx
      exact hx.symm
    apply massSource_of_slabProjected_slices hρ hS (L (q+Q)) (L u) hJs' hSq
    have hAct : ∀ᵐ t ∂timeMeasure T, L (B (q+Q)) t = M t (L (q+Q) t) := by
      filter_upwards [spaceFirstSlabMultiplier_slices_ae hA (q+Q)] with t ht
      apply Lp.ext
      filter_upwards [ht,spatialCoefficientL2_ae (densityOperator_memLp (hρ t)) (L (q+Q) t)]
        with x hx hy
      exact hx.trans hy.symm
    rw [map_add,hInv] at hAct
    filter_upwards [hEq,hAct] with t ht ha
    exact ht.trans (congrArg (fun y : SpatialL2 => W.starProjection y) ha)
  · have hAdd := Lp.coeFn_add (L q) (L Q)
    filter_upwards [hJs,hAdd,spaceFirstSlabMultiplier_slices_ae hC F] with t hj ha hq
    change (L q+L Q) t = L q t+L Q t at ha
    have he : L (q+Q) t = L q t+L Q t := by rw [map_add,ha]
    filter_upwards [hj,hq,Lp.coeFn_add (L q t) (L Q t)] with x hJ' hQ hAdd'
    rw [← hJ',he,hAdd',Pi.add_apply,hQ]
    simp only [C,densityOperator,ContinuousLinearMap.smul_apply,one_apply_eq_self] <;> rfl

set_option maxHeartbeats 7500000 in
theorem isMassSource_orderedPressure_of_slabEquation {T : ℝ}
    (ρ : ℝ → Space → ℝ) (hρ : ∀ t, MemLp (ρ t) ⊤ (volume : Measure Space))
    (hρ₀ : ∀ᵐ z ∂labelSlabMeasure T, ρ z.1 z.2 ≠ 0)
    (q u : List Space → spaceFirstL2 T) (l : List Space)
    (S : Variables ℝ) (hS : S.Sobolev (timeMeasure T))
    (hSq : ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x)) =ᵐ[volume]
      (slabSpatialSlices T).symm (u l) t) :
    let A (k : List Space) (z : SpaceTime) := orderedDerivative k (densityOperator (ρ z.1)) z.2
    let C (z : SpaceTime) := densityOperator (fun x => (ρ z.1 x)⁻¹) z.2
    ∀ (hA : ∀ k, MemLp (A k) ⊤ (labelSlabMeasure T))
      (hC : MemLp C ⊤ (labelSlabMeasure T)),
    let W := gradientSpace (volume : Measure Space)
    let M (t : ℝ) := spatialCoefficientL2 (densityOperator_memLp (hρ t))
    let B (k : List Space) := spaceFirstSlabMultiplier (hA k)
    let F := spatialWeakCommutator B (fun k => q k-u k) l
    let E := spaceFirstSlabEquiv T
    let L := (slabSpatialSlices T).symm
    let J : SlabFields T := E.symm (q l+spaceFirstSlabMultiplier hC F)
    (∀ᵐ t ∂timeMeasure T, W.starProjection (M t (L (u l) t)) =
      W.starProjection (L (B [] (q l)+F) t)) →
    IsMassSource (timeMeasure T) ρ (J : SpaceTime → Space) S ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        J (t,x) = L (q l) t x + (ρ t x)⁻¹ • L F t x := by
  intro A C hA hC W M B F E L J hEq
  exact isMassSource_of_slabEquation_with_densityRemainder ρ hρ hρ₀ (q l) (u l) F
    S hS hSq (hA []) hC hEq

end ChaplyginBlowup.Acoustic
