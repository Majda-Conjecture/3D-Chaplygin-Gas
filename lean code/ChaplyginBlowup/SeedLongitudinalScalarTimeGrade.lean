import ChaplyginBlowup.SeedBilinearClosedTimeGrade
import ChaplyginBlowup.SeedFirstAcousticSpatialGrades

/-! Differentiate the scalar coefficient 2 c⁻¹ ⟪b,(∇v)a⟫ from the first
acoustic profile on the closed slab. Each of the four differentiated terms
still contains one factor from the Jacobian and one from the amplitude. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem firstLongitudinal_scalarCoefficient_timeGrade {T t μ R B : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hR : 0 ≤ R) (hB : 0 ≤ B) (hμ : 0 ≤ μ)
    {ci : SpaceTime → ℝ} {b a : SpaceTime → Space} {J : SpaceTime → Op} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : SpaceTime → E) (z : SpaceTime) :=
      fderivWithin ℝ f S z (1,0)
    let E := ContinuousLinearMap.id ℝ Op
    let I := innerSL ℝ (E := Space)
    let M := (2 : ℝ) • lsmul ℝ ℝ (E := ℝ)
    let C := 4*‖M‖*‖I‖*‖E‖*B^4
    ContDiffOn ℝ ∞ ci S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ J S → ContDiffOn ℝ ∞ a S →
    SpatialGevreySup (fun x => ci (t,x)) B R → SpatialGevreySup (fun x => Dt ci (t,x)) B R →
    SpatialGevreySup (fun x => b (t,x)) B R → SpatialGevreySup (fun x => Dt b (t,x)) B R →
    SpatialGevreySup (fun x => J (t,x)) (B*μ) R → SpatialGevreySup (fun x => Dt J (t,x)) (B*μ) R →
    SpatialGevreyL2 (fun x => a (t,x)) (B*μ) R → SpatialGevreyL2 (fun x => Dt a (t,x)) (B*μ) R →
    SpatialGevreyL2 (fun x => Dt (fun z => 2*ci z*⟪b z,J z (a z)⟫_ℝ) (t,x))
      (C*μ^2) (8*R) := by
  intro S Dt E I M C hc hb hJ ha hcG hctG hbG hbtG hJG hJtG haG hatG
  let u (z : SpaceTime) := J z (a z)
  let g (z : SpaceTime) := I (b z) (u z)
  have hu : ContDiffOn ℝ ∞ u S := hJ.clm_apply ha
  have hg : ContDiffOn ℝ ∞ g S := (I.contDiff.comp_contDiffOn hb).clm_apply hu
  have hn := mul_nonneg hB hμ
  obtain ⟨huG,hutG⟩ := bilinear_closedTime_gevreyL2 E hT ht hR hn hn hn hn hJ ha hJG hJtG haG hatG
  have hR₂ : R ≤ 2*R := by linarith
  have hR₄ : R ≤ 2*(2*R) := by linarith
  obtain ⟨hgG,hgtG⟩ := bilinear_closedTime_gevreyL2 I hT ht (by positivity)
    hB hB (by positivity) (by positivity) hb hu
    (spatialGevreySup_mono hB hR le_rfl hR₂ hbG) (spatialGevreySup_mono hB hR le_rfl hR₂ hbtG) huG hutG
  obtain ⟨_,hct⟩ := bilinear_closedTime_gevreyL2 M hT ht (by positivity)
    hB hB (by positivity) (by positivity) hc hg
    (spatialGevreySup_mono hB hR le_rfl hR₄ hcG) (spatialGevreySup_mono hB hR le_rfl hR₄ hctG) hgG hgtG
  have he (z : SpaceTime) : M (ci z) (g z) = 2*ci z*⟪b z,J z (a z)⟫_ℝ := by
    change 2*(ci z*⟪b z,J z (a z)⟫_ℝ) = _
    ring
  simp_rw [he] at hct
  convert hct using 1 <;> (try dsimp only [C]) <;> ring

end ChaplyginBlowup.Seed
