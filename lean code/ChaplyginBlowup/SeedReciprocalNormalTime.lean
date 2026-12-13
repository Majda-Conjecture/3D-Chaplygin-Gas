import ChaplyginBlowup.SeedPhaseNormalTimeGrade
import ChaplyginBlowup.SeedFirstAcousticSpatialGrades

/-! Differentiate the inverse squared length times the transported normal
along the original closed time interval, without differentiating a chosen
extension at either endpoint. -/
noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed
open Acoustic

theorem firstAcoustic_reciprocalNormal_time {T : ℝ} (hT : 0 < T) {m : SpaceTime → Space} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let g (z : SpaceTime) := ‖m z‖^2
    let b (z : SpaceTime) := (g z)⁻¹ • m z
    let Dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : SpaceTime → E) (z : SpaceTime) :=
      fderivWithin ℝ f S z (1,0)
    ContDiffOn ℝ ∞ m S → (∀ z ∈ S, m z ≠ 0) →
    ContDiffOn ℝ ∞ b S ∧ ∀ z ∈ S, Dt b z = (g z)⁻¹ •
      (Dt m z - (2*⟪m z,Dt m z⟫_ℝ) • b z) := by
  intro S g b Dt hm hm₀
  have hg : ContDiffOn ℝ ∞ g S := hm.norm_sq (𝕜 := ℝ)
  have hg₀ (z : SpaceTime) (hz : z ∈ S) : g z ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hm₀ z hz))
  have hb : ContDiffOn ℝ ∞ b S := (hg.inv hg₀).smul hm
  refine ⟨hb,?_⟩
  intro z hz
  have hS : UniqueDiffWithinAt ℝ S z := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) z hz
  have hmd := ((hm.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hNorm : Dt g z = 2*⟪m z,Dt m z⟫_ℝ := by
    change (fderivWithin ℝ (fun y => ‖m y‖^2) S z) (1,0) = _
    simp only [← real_inner_self_eq_norm_sq]
    rw [(hmd.inner ℝ hmd).fderivWithin hS]
    simp only [comp_apply,prod_apply,fderivInnerCLM_apply]
    change ⟪m z,Dt m z⟫_ℝ+⟪Dt m z,m z⟫_ℝ = _
    rw [real_inner_comm (Dt m z),two_mul]
  have hId : EqOn (fun y => g y • b y) m S := by
    intro y hy
    simp only [b,smul_smul,mul_inv_cancel₀ (hg₀ y hy),one_smul]
  have he := fderivWithin_congr (𝕜 := ℝ) hId (hId hz)
  rw [fderivWithin_fun_smul hS ((hg.differentiableOn (by simp)) z hz)
    ((hb.differentiableOn (by simp)) z hz)] at he
  have hh := congrArg (fun L : SpaceTime →L[ℝ] Space => L (1,0)) he
  have hRead : g z • Dt b z+(2*⟪m z,Dt m z⟫_ℝ) • b z = Dt m z := by
    rw [← hNorm]
    exact hh
  rw [← eq_sub_of_add_eq hRead,smul_smul,inv_mul_cancel₀ (hg₀ z hz),one_smul]

end ChaplyginBlowup.Seed
