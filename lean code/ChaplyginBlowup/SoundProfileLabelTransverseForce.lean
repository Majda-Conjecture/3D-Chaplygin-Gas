import ChaplyginBlowup.ProjectedSoundProfiles
import ChaplyginBlowup.ProfileAngularPrimitive

/-! The transverse force used by the label equation is the projection
of the actual closed remainder on the same particle flow. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 2800000 in
theorem profile_transverseForce_on_labels {T p : ℝ} (X m : SpaceTime → Space)
    (R : SoundProfile) {U K : Set Space} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := I ×ˢ (U ×ˢ (univ : Set ℝ))
    let pull (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,X (z.1,z.2.1)),z.2.2)
    let F (z : ℝ × (Space × ℝ)) := -phaseTransverse (m (pull z).1) (R (pull z)).fst
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ R Ω →
    (∀ t ∈ I, ∀ y ∈ U, m (t,X (t,y)) ≠ 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) →
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, R ((t,X (t,y)),θ) = 0) →
    ContDiffOn ℝ ∞ F D ∧
      (∀ t ∈ I, ∀ y, Function.Periodic (fun θ => F (t,(y,θ))) p ∧
        averageOf p (fun θ => F (t,(y,θ))) = 0) ∧
      (∀ t ∈ I, ∀ y ∈ U, ∀ θ, inner ℝ (m (t,X (t,y))) (F (t,(y,θ))) = 0) ∧
      (∀ t ∈ I, ∀ y ∉ K, ∀ θ, F (t,(y,θ)) = 0) := by
  intro I S Ω D pull F hX hm hR hNonzero hPer hOff
  let collapse (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  have hCol : ContDiff ℝ ∞ collapse := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hXC : ContDiffOn ℝ ∞ (X ∘ collapse) D := hX.comp hCol.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hPull : ContDiffOn ℝ ∞ pull D :=
    (contDiff_fst.contDiffOn.prodMk hXC).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn
  have hMap : MapsTo pull D Ω := fun z hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  let b (z : ℝ × (Space × ℝ)) := m (pull z).1
  let u (z : ℝ × (Space × ℝ)) := (R (pull z)).fst
  have hb : ContDiffOn ℝ ∞ b D := hm.comp (contDiff_fst.comp_contDiffOn hPull) (fun z hz => (hMap hz).1)
  have hu : ContDiffOn ℝ ∞ u D := (hR.comp hPull hMap).fst
  have hSq : ContDiffOn ℝ ∞ (fun z => ‖b z‖^2) D := (contDiff_norm_sq ℝ).comp_contDiffOn hb
  have hDenom (z : ℝ × (Space × ℝ)) (hz : z ∈ D) : ‖b z‖^2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hNonzero z.1 hz.1 z.2.1 hz.2.1))
  have hFormula (z : ℝ × (Space × ℝ)) : F z = - (u z - (inner ℝ (b z) (u z)/‖b z‖^2) • b z) := by
    change -phaseTransverse (b z) (u z) = _
    rw [phaseTransverse,sub_apply,one_apply_eq_self,phaseLongitudinal_apply]
  have hF : ContDiffOn ℝ ∞ F D :=
    ((hu.sub (((hb.inner ℝ hu).div hSq hDenom).smul hb)).neg).congr (fun z _ => hFormula z)
  refine ⟨hF,?_,?_,?_⟩
  · intro t ht y
    let z : SpaceTime := (t,X (t,y))
    have hz : z ∈ S := ⟨ht,mem_univ _⟩
    let L := (-phaseTransverse (m z)).comp (fst ℝ Space ℝ)
    have hTrace : Continuous (fun θ : ℝ => R (z,θ)) := continuousOn_univ.mp
      (hR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ _ => ⟨hz,mem_univ θ⟩))
    have hEq (θ : ℝ) : F (t,(y,θ)) = L (R (z,θ)) := rfl
    refine ⟨fun θ => ?_,?_⟩
    · simp only [hEq,(hPer z hz).1 θ]
    · simp only [hEq,averageOf]
      rw [L.intervalIntegral_comp_comm (hTrace.intervalIntegrable _ _),← map_smul]
      change L (averageOf p (fun θ => R (z,θ))) = 0
      rw [(hPer z hz).2,map_zero]
  · intro t ht y hy θ
    have hN : ‖m (t,X (t,y))‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hNonzero t ht y hy))
    rw [hFormula]
    change inner ℝ (m (t,X (t,y))) (-(u (t,(y,θ))-
      (inner ℝ (m (t,X (t,y))) (u (t,(y,θ)))/‖m (t,X (t,y))‖^2) • m (t,X (t,y)))) = 0
    rw [inner_neg_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hN,sub_self,neg_zero]
  · intro t ht y hy θ
    change -phaseTransverse (m (t,X (t,y))) (R ((t,X (t,y)),θ)).fst = 0
    rw [hOff t ht y hy θ,Prod.fst_zero,map_zero,neg_zero]

end ChaplyginBlowup.Acoustic
