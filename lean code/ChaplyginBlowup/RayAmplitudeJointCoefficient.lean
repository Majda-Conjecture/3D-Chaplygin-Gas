import ChaplyginBlowup.RayAmplitudeCoefficientPaths

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Ray

theorem contDiffOn_of_amplitudeRhs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X}
    {M B : X → Space →L[ℝ] Space} {m : X → Space}
    (hM : ContDiffOn ℝ ∞ M S) (hm : ContDiffOn ℝ ∞ m S)
    (hn : ∀ z ∈ S, m z ≠ 0)
    (hB : ∀ z ∈ S, ∀ u, B z u = amplitudeRhs (M z) (m z) u) :
    ContDiffOn ℝ ∞ B S := by
  let R (z : X) := (2:ℝ)/‖m z‖^2
  let U (z : X) := toSpanSingleton ℝ (m z)
  let V (z : X) := innerSL ℝ (m z)
  have hR : ContDiffOn ℝ ∞ R S :=
    contDiffOn_const.div (hm.norm_sq (𝕜 := ℝ)) (fun z hz =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (hn z hz)))
  have hU : ContDiffOn ℝ ∞ U S :=
    (toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).toContinuousLinearMap.contDiff.comp_contDiffOn hm
  have hV : ContDiffOn ℝ ∞ V S :=
    (innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hm
  refine (hM.neg.add (hR.smul (hU.clm_comp (hV.clm_comp hM)))).congr ?_
  intro z hz
  ext u : 1
  rw [hB z hz u]
  change amplitudeRhs (M z) (m z) u = (-M z+R z • (U z).comp ((V z).comp (M z))) u
  simp only [R,U,V,amplitudeRhs,add_apply,neg_apply,smul_apply,comp_apply,
    toSpanSingleton_apply,smul_smul,innerSL_apply_apply,div_mul_eq_mul_div]

end ChaplyginBlowup.Ray
