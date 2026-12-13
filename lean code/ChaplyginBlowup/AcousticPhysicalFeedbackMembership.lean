import ChaplyginBlowup.AcousticFiniteProjectedFeedbackIdentity
import ChaplyginBlowup.AcousticMassCauchy

/-! Lebesgue membership of the actual undifferentiated weight and velocity
feedback, with only the zero and first spatial background bounds. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 14000000 in
theorem weightedSymmetricAcousticFeedback_memLp_of_contDiffOne
    {T a R C V D : ℝ} (hR : 0 < R) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : ℝ, ContDiff ℝ 1 (fun x : Space => c (t,x)))
    (hv : ∀ t : ℝ, ContDiff ℝ 1 (fun x : Space => v (t,x)))
    (hcI : ContDiffOn ℝ 1 c (slabInterior T))
    (hvI : ContDiffOn ℝ 1 v (slabInterior T))
    (hC₀ : ∀ z, c z ≠ 0) (hC : ∀ z, |c z| ≤ C)
    (hV : ∀ z, ‖v z‖ ≤ V) (hD : ∀ z, ‖velocityJacobian v z‖ ≤ D) :
    (∀ t, MemLp (fun x => weightedSymmetricAcousticFeedback a R c v (t,x)) ∞ (volume : Measure Space)) ∧
      MemLp (weightedSymmetricAcousticFeedback a R c v) ∞ (slabVolume T) := by
  let g := conjugatingLogGradient a R
  let N := staticScalarFeedbackMap+staticPressureFeedbackMap
  obtain ⟨G,hG,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hG₀ (x : Space) : ‖g x‖ ≤ G [] := hG [] x
  let M := (V*G [])*‖ContinuousLinearMap.id ℝ AcousticFibre‖ + ‖N‖*(C*G []) + ‖pressureSkewMap‖*(2*D)
  have hM (z : SpaceTime) : ‖weightedSymmetricAcousticFeedback a R c v z‖ ≤ M := by
    rw [← rawSymmetricAcousticFeedback_eq_weighted a R c v z (hC₀ z)]
    change ‖(⟪v z,g z.2⟫_ℝ • ContinuousLinearMap.id ℝ AcousticFibre + N (c z • g z.2))
      +pressureSkewMap (velocitySkew v z)‖ ≤ M
    apply (norm_add_le ..).trans
    apply add_le_add
    · apply (norm_add_le ..).trans
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hV z) (hG₀ _) (norm_nonneg _) ((norm_nonneg _).trans (hV z)))) (norm_nonneg _)
      · apply (N.le_opNorm _).trans
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hC z) (hG₀ _) (norm_nonneg _) ((abs_nonneg _).trans (hC z))) (norm_nonneg _)
    · exact (pressureSkewMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((velocitySkew_norm v z).trans (mul_le_mul_of_nonneg_left (hD z) (by norm_num))) (norm_nonneg _))
  refine ⟨?_,?_⟩
  · intro t
    have hg : Continuous g := (conjugatingLogGradient_contDiff a hR).continuous
    have hSkew : Continuous (fun x => pressureSkewMap (velocitySkew v (t,x))) := by
      let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
      have hd := (hv t).continuous_fderiv one_ne_zero
      exact pressureSkewMap.continuous.comp (hd.sub (adj.continuous.comp hd))
    have hInner : Continuous (fun x => ⟪v (t,x), g x⟫_ℝ) := (hv t).continuous.inner hg
    have hId : Continuous (fun _ : Space => ContinuousLinearMap.id ℝ AcousticFibre) := continuous_const
    have hW : Continuous (fun x => acousticWeightFeedback a R c v (t,x)) :=
      (hInner.smul hId).add
        (N.continuous.comp ((hc t).continuous.smul hg))
    have hK : Continuous (fun x => weightedSymmetricAcousticFeedback a R c v (t,x)) :=
      (hW.add hSkew).congr (fun x => rawSymmetricAcousticFeedback_eq_weighted a R c v (t,x) (hC₀ _))
    exact memLp_top_of_bound hK.aestronglyMeasurable M (Eventually.of_forall fun x => hM (t,x))
  · have hO : IsOpen (slabInterior T : Set SpaceTime) := (slabInterior T).isOpen
    have hg : Continuous (fun z : SpaceTime => g z.2) :=
      (conjugatingLogGradient_contDiff a hR).continuous.comp continuous_snd
    have hA := velocityJacobian_continuousOn_of_contDiffOne hO hvI
    let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
    have hS : ContinuousOn (velocitySkew v) (slabInterior T) :=
      hA.sub (adj.continuous.comp_continuousOn hA)
    have hW : ContinuousOn (acousticWeightFeedback a R c v) (slabInterior T) := by
      have hInner := hvI.continuousOn.inner (𝕜 := ℝ) hg.continuousOn
      exact (hInner.smul continuousOn_const).add
        (N.continuous.comp_continuousOn (hcI.continuousOn.smul hg.continuousOn))
    have hK : ContinuousOn (weightedSymmetricAcousticFeedback a R c v) (slabInterior T) := by
      apply (hW.add (pressureSkewMap.continuous.comp_continuousOn hS)).congr
      intro z _
      exact (rawSymmetricAcousticFeedback_eq_weighted a R c v z (hC₀ z)).symm
    exact memLp_top_of_bound (hK.aestronglyMeasurable hO.measurableSet) M
      (Eventually.of_forall hM)

theorem weightedSymmetricAcousticFeedback_memLp
    {T a R C V D : ℝ} (hR : 0 < R) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : ℝ, ContDiff ℝ 1 (fun x : Space => c (t,x)))
    (hv : ∀ t : ℝ, ContDiff ℝ 1 (fun x : Space => v (t,x)))
    (hcI : ContDiffOn ℝ ∞ c (slabInterior T))
    (hvI : ContDiffOn ℝ ∞ v (slabInterior T))
    (hC₀ : ∀ z, c z ≠ 0) (hC : ∀ z, |c z| ≤ C)
    (hV : ∀ z, ‖v z‖ ≤ V) (hD : ∀ z, ‖velocityJacobian v z‖ ≤ D) :
    (∀ t, MemLp (fun x => weightedSymmetricAcousticFeedback a R c v (t,x)) ∞ (volume : Measure Space)) ∧
      MemLp (weightedSymmetricAcousticFeedback a R c v) ∞ (slabVolume T) :=
  weightedSymmetricAcousticFeedback_memLp_of_contDiffOne hR hc hv
    (hcI.of_le (by simp)) (hvI.of_le (by simp)) hC₀ hC hV hD

end ChaplyginBlowup.Acoustic
