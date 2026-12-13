import ChaplyginBlowup.SeedRayCoefficientGevrey
import ChaplyginBlowup.ClosedTransverseProfileForce

/-! The outer projection in the seed transport force uses only the fixed
phase-normal bounds. Its multiplier constants are independent of the Mach
grade and radius of the field to which it is applied. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem exists_phaseTransverse_spatial_action {M R P : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hP : 1 ≤ P) :
    ∃ C Q : ℝ, 0 ≤ C ∧ 0 < Q ∧ ∀ {m u : Space → Space} {A r : ℝ}, 0 ≤ A → Q ≤ r →
      ContDiff ℝ ∞ m → ContDiff ℝ ∞ u → (∀ x, ‖m x‖^2 ∈ Icc P⁻¹ P) →
      SpatialGevreySup m M R → SpatialGevreyL2 u A r →
      SpatialGevreyL2 (fun x => phaseTransverse (m x) (u x)) (C*A) (2*r) := by
  obtain ⟨B,Q,hB,hQ,hProj⟩ := exists_seedPhaseLongitudinal_spatialGevrey hM hR hP
  let E := ContinuousLinearMap.id ℝ Op
  refine ⟨‖E‖*(‖(1:Op)‖+B),Q,by positivity,hQ,?_⟩
  intro m u A r hA hQr hm hu hRange hmG huG
  have hm₀ (x : Space) : m x ≠ 0 := by
    intro he
    have h := (hRange x).1
    rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact (inv_pos.mpr (zero_lt_one.trans_le hP)).not_ge h
  have hT : ContDiff ℝ ∞ (fun x => phaseTransverse (m x)) :=
    contDiffOn_univ.mp (phaseTransverse_contDiffOn hm.contDiffOn (fun x _ => hm₀ x))
  have hL : ContDiff ℝ ∞ (phaseLongitudinal ∘ m) := by
    have he : (phaseLongitudinal ∘ m) = (fun x => (1:Op)-phaseTransverse (m x)) := by
      funext x
      simp [phaseTransverse]
    rw [he]
    exact contDiff_const.sub hT
  have hOne : SpatialGevreySup (fun _ : Space => (1:Op)) ‖(1:Op)‖ Q := by
    intro l x
    cases l with
    | nil => simp [orderedDerivative]
    | cons j l =>
      simp only [List.map_cons,orderedDerivative_const_nonempty _ _ (List.cons_ne_nil _ _),Pi.zero_apply,norm_zero]
      positivity
  have hQG : SpatialGevreySup (fun x => phaseTransverse (m x)) (‖(1:Op)‖+B) Q :=
    hOne.sub contDiff_const hL (hProj hm hmG hRange)
  exact SpatialGevreyL2.bilinear E hT hu (by positivity) hA (hQ.le.trans hQr)
    (spatialGevreySup_mono (by positivity) hQ.le le_rfl hQr hQG) huG

end ChaplyginBlowup.Seed
