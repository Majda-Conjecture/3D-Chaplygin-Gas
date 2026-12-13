import ChaplyginBlowup.AcousticVariablesOriginReflection
import ChaplyginBlowup.AcousticMassSourceSplits

/-! The actual mass-source equation is transported by reflection in
the original compactly supported elliptic tests. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Helmholtz

set_option maxHeartbeats 9500000 in
theorem SolvesMassEquation.originReflection {ρ : Space → ℝ} (hρ : ∀ x, ρ (-x) = ρ x)
    {H : VelocityL2} {p : Potential × VelocityL2} (h : SolvesMassEquation ρ H p) :
    let N := Measure.measurePreserving_neg (volume : Measure Space)
    SolvesMassEquation ρ (originReflectFields N H)
      (originReflectPotential p.1,originReflectFields N p.2) := by
  intro N
  refine ⟨homogeneousSpace_originReflection N h.1,?_⟩
  intro φ
  let ψ := originReflectScalarTest φ
  have hEmb : MeasurableEmbedding (fun x : Space => -x) :=
    (Homeomorph.neg Space).toMeasurableEquiv.measurableEmbedding
  calc
    _ = ∫ x, ρ (-x)*⟪H (-x)-p.2 (-x),gradient ψ (-x)⟫ := by
      apply integral_congr_ae
      filter_upwards [originReflectFields_ae N H,originReflectFields_ae N p.2] with x hH hG
      change ρ x*⟪originReflectFields N H x-originReflectFields N p.2 x,gradient φ x⟫ =
        ρ (-x)*⟪H (-x)-p.2 (-x),gradient ψ (-x)⟫
      change originReflectFields N H x = -H (-x) at hH
      change originReflectFields N p.2 x = -p.2 (-x) at hG
      have hGrad : gradient ψ (-x) = -gradient φ x := by
        change gradient (fun y => φ (-y)) (-x) = _
        simpa only [neg_neg] using gradient_comp_originReflection (φ : Space → ℝ) φ.contDiff (-x)
      rw [hH,hG,hρ x,hGrad,show -H (-x)-(-p.2 (-x)) = -(H (-x)-p.2 (-x)) by abel,
        inner_neg_left,inner_neg_right]
    _ = ∫ x, ρ x*⟪H x-p.2 x,gradient ψ x⟫ :=
      N.integral_comp hEmb (fun x : Space => ρ x*⟪H x-p.2 x,gradient ψ x⟫)
    _ = 0 := h.2 ψ

set_option maxHeartbeats 10000000 in
theorem IsMassSource.originReflection {τ : Measure ℝ} {ρ : ℝ → Space → ℝ}
    (hρ : ∀ᵐ t ∂τ, ∀ x, ρ t (-x) = ρ t x) {J : SpaceTime → Space} {S : Variables ℝ}
    (h : IsMassSource τ ρ J S) :
    IsMassSource τ ρ (fun z => -J (z.1,-z.2)) S.originReflection := by
  unfold IsMassSource at h ⊢
  filter_upwards [h,hρ] with t ht hEven
  obtain ⟨H,g,hSol,hJ,hQ,hP⟩ := ht
  let N := Measure.measurePreserving_neg (volume : Measure Space)
  let G : gradientSpace (volume : Measure Space) :=
    ⟨originReflectFields N g.val,originReflectFields_mem_gradientSpace N g.property⟩
  have hPot : potentialOf G = originReflectPotential (potentialOf g) := potentialOf_originReflection g
  refine ⟨originReflectFields N H,G,?_,?_,?_,?_⟩
  · rw [hPot]
    exact SolvesMassEquation.originReflection hEven hSol
  · filter_upwards [N.quasiMeasurePreserving.ae_eq_comp hJ,originReflectFields_ae N H] with x hx hy
    exact (congrArg Neg.neg hx).trans hy.symm
  · filter_upwards [N.quasiMeasurePreserving.ae_eq_comp hQ,originReflectFields_ae N g.val] with x hx hy
    exact (congrArg Neg.neg hx).trans hy.symm
  · rw [hPot]
    exact (N.quasiMeasurePreserving.ae_eq_comp hP).trans (originReflectPotential_ae (potentialOf g)).symm

end ChaplyginBlowup.Acoustic
