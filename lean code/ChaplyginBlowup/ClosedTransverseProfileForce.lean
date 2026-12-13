import ChaplyginBlowup.SoundProfileSlabRemainder
import ChaplyginBlowup.ProjectedSoundProfiles

/-! The transverse profile source is the orthogonal projection of the
actual angle-centered velocity remainder. Centering and projection
preserve the common spatial support. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

theorem phaseTransverse_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {m : E → Space} (hm : ContDiffOn ℝ ∞ m S) (hm₀ : ∀ z ∈ S, m z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => phaseTransverse (m z)) S := by
  have hQ : ContDiffOn ℝ ∞ (fun z => (‖m z‖^2)⁻¹) S :=
    (hm.norm_sq (𝕜 := ℝ)).inv (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (hm₀ z hz)))
  have hU : ContDiffOn ℝ ∞ (fun z => toSpanSingleton ℝ (m z)) S :=
    (toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).toContinuousLinearMap.contDiff.comp_contDiffOn hm
  have hV : ContDiffOn ℝ ∞ (fun z => innerSL ℝ (m z)) S :=
    (innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hm
  exact contDiffOn_const.sub (hQ.smul (hU.clm_comp hV))

theorem inner_phaseTransverse {m : Space} (hm : m ≠ 0) (v : Space) :
    ⟪m,phaseTransverse m v⟫_ℝ = 0 := by
  rw [phaseTransverse,sub_apply,one_apply_eq_self,phaseLongitudinal_apply,inner_sub_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hm)),sub_self]

set_option maxHeartbeats 15800000 in
theorem closedTransverseProfileForce_properties {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {R : SoundProfile} {m : SpaceTime → Space} {K : Set Space} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let U (w : SpaceTime × ℝ) := (R w).fst
    let M (z : SpaceTime) := averageOf p (fun θ => U (z,θ))
    let F (w : SpaceTime × ℝ) := -(phaseTransverse (m w.1) (U w-M w.1))
    ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, m z ≠ 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p) →
    (∀ t ∈ I, ∀ x ∉ K, ∀ θ, R ((t,x),θ) = 0) →
    ContDiffOn ℝ ∞ F Ω ∧
    (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) p ∧ averageOf p (fun θ => F (z,θ)) = 0) ∧
    (∀ w ∈ Ω, ⟪m w.1,F w⟫_ℝ = 0) ∧ (∀ t ∈ I, ∀ x ∉ K, ∀ θ, F ((t,x),θ) = 0) ∧
    (∀ w ∈ Ω, averageOf p (fun θ => R (w.1,θ)) = 0 → F w = -(phaseTransverse (m w.1) (R w).fst)) := by
  intro I S Ω U M F hR hm hm₀ hPer hOff
  have hU : ContDiffOn ℝ ∞ U Ω := hR.fst
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hM : ContDiffOn ℝ ∞ M S :=
    (intervalIntegral_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
      ((convex_Icc _ _).prod convex_univ) hS hp.le hU).const_smul p⁻¹
  have hF : ContDiffOn ℝ ∞ F Ω :=
    (((phaseTransverse_contDiffOn hm hm₀).comp contDiff_fst.contDiffOn (fun _ h => h.1)).clm_apply
      (hU.sub (hM.comp contDiff_fst.contDiffOn (fun _ h => h.1)))).neg
  refine ⟨hF,?_,?_,?_,?_⟩
  · intro z hz
    refine ⟨fun θ => ?_,?_⟩
    · change -(phaseTransverse (m z) ((R (z,θ+p)).fst-M z)) = _
      exact congrArg (fun W : SoundState => -(phaseTransverse (m z) (W.fst-M z))) (hPer z hz θ)
    · let P := -(phaseTransverse (m z))
      have hUs : Continuous (fun θ => U (z,θ)) :=
        continuousOn_univ.mp (hU.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ _ => ⟨hz,mem_univ θ⟩))
      let B (θ : ℝ) := U (z,θ)-M z
      have hB : Continuous B := hUs.sub continuous_const
      change averageOf p (fun θ => P (B θ)) = 0
      have hAvg : averageOf p B = 0 := by
        unfold averageOf
        dsimp only [B]
        rw [intervalIntegral.integral_sub (hUs.intervalIntegrable _ _) intervalIntegrable_const,
          smul_sub,intervalIntegral.integral_const,sub_zero,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
        exact sub_self (M z)
      unfold averageOf at hAvg ⊢
      rw [P.intervalIntegral_comp_comm (hB.intervalIntegrable _ _),← map_smul,hAvg,map_zero]
  · intro w hw
    change ⟪m w.1,-(phaseTransverse (m w.1) (U w-M w.1))⟫_ℝ = 0
    rw [inner_neg_right,inner_phaseTransverse (hm₀ w.1 hw.1),neg_zero]
  · intro t ht x hx θ
    have h0 : ∀ θ, U ((t,x),θ) = 0 := fun θ => congrArg Prod.fst (hOff t ht x hx θ)
    have hM0 : M (t,x) = 0 := by simp only [M,h0,averageOf,intervalIntegral.integral_zero,smul_zero]
    change -(phaseTransverse (m (t,x)) (U ((t,x),θ)-M (t,x))) = 0
    rw [h0,hM0,sub_self,map_zero,neg_zero]
  · intro w hw h
    have hS : Continuous (fun θ => R (w.1,θ)) :=
      continuousOn_univ.mp (hR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ _ => ⟨hw.1,mem_univ θ⟩))
    let A := fst ℝ Space ℝ
    have h0 : M w.1 = 0 := by
      change averageOf p (fun θ => A (R (w.1,θ))) = 0
      unfold averageOf at h ⊢
      rw [A.intervalIntegral_comp_comm (hS.intervalIntegrable _ _),← map_smul,h,map_zero]
    change -(phaseTransverse (m w.1) ((R w).fst-M w.1)) = _
    rw [h0,sub_zero]

end ChaplyginBlowup.Acoustic
