import ChaplyginBlowup.JacobiMassSlabReadout
import ChaplyginBlowup.JacobiMaterialCoefficientBounds

/-! Physical representatives of the three matrix products in the equation for Dz. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem correctedMaterial_matrix_action_ae {T : ℝ} {ρ γ : SpaceTime → ℝ}
    (a R : ℝ) (v : SpaceTime → Space)
    (hAC : slabVolume T ≪ slabMassMeasure T ρ)
    (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
    (hN : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x))
    (hA : MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ))
    (hw : MemLp (fun y => ⟪v y,conjugatingLogGradient a R y.2⟫ • (1:Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ))
    (hg : MemLp (fun y => γ y / 2) ∞ (slabMassMeasure T ρ)) :
    let μ := slabMassMeasure T ρ
    let A := operatorFieldOnL2 μ (hA.toLp _)
    let W := operatorFieldOnL2 μ (hw.toLp _)
    let S : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
    let D := operatorFieldOnL2 μ ((S.comp_memLp' hg).toLp _)
    ∀ f : MassSlabL2 T ρ, ∀ k : CorrectedVelocityMatrix,
      let M := match k with
        | .transposeJacobian => A.adjoint
        | .weightDrift => A-W
        | .massResidual => A-D-D
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        N (M f) t x = k.field a R v γ (t,x) (N f t x) := by
  intro μ A W S D f k M
  have hM : ∀ᵐ y ∂μ, M f y = k.field a R v γ y (f y) := by
    cases k with
    | transposeJacobian => exact massField_adjoint_pointwise hA f
    | weightDrift =>
      filter_upwards [Lp.coeFn_sub (A f) (W f),operatorFieldOnL2_ae μ (hA.toLp _) f,
        operatorFieldOnL2_ae μ (hw.toLp _) f,hA.coeFn_toLp,hw.coeFn_toLp] with y hsub ha hw hA hw'
      change (A f-W f) y = velocityJacobian v y (f y) - (⟪v y,conjugatingLogGradient a R y.2⟫ • (1:Space →L[ℝ] Space)) (f y)
      have ha' : A f y = velocityJacobian v y (f y) := ha.trans (congrArg (fun L : Space →L[ℝ] Space => L (f y)) hA)
      have hw'' : W f y = (⟪v y,conjugatingLogGradient a R y.2⟫ • (1:Space →L[ℝ] Space)) (f y) :=
        hw.trans (congrArg (fun L : Space →L[ℝ] Space => L (f y)) hw')
      exact hsub.trans (congrArg₂ (·-·) ha' hw'')
    | massResidual =>
      filter_upwards [Lp.coeFn_sub (A f-D f) (D f),Lp.coeFn_sub (A f) (D f),
        operatorFieldOnL2_ae μ (hA.toLp _) f,operatorFieldOnL2_ae μ ((S.comp_memLp' hg).toLp _) f,
        hA.coeFn_toLp,(S.comp_memLp' hg).coeFn_toLp] with y hs ht ha hd he hd'
      change (A f-D f-D f) y = velocityJacobian v y (f y) - (γ y) • f y
      change (A f-D f-D f) y = (A f-D f) y - D f y at hs
      change (A f-D f) y = A f y - D f y at ht
      have hDh : D f y = (γ y / 2) • f y := hd.trans (congrArg (fun L : Space →L[ℝ] Space => L (f y)) hd')
      have hAh : A f y = velocityJacobian v y (f y) := ha.trans (congrArg (fun L : Space →L[ℝ] Space => L (f y)) he)
      rw [hs,ht,hAh,hDh,sub_sub,← add_smul,add_halves]
  have hAC' : (timeMeasure T).prod (volume : Measure Space) ≪ μ := (slabVolume_eq_prod T) ▸ hAC
  filter_upwards [hN f,hN (M f),Measure.ae_ae_eq_curry_of_prod (hAC'.ae_le hM)] with t hf hd he
  filter_upwards [hf,hd,he] with x hf hd he
  rw [hd,hf]
  exact he

end ChaplyginBlowup.Acoustic
