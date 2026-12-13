import ChaplyginBlowup.TransverseFrameCoefficientWeight
import ChaplyginBlowup.TransverseLabelAngleDerivativeNorm
import ChaplyginBlowup.OrderedWordClmProductWeight

/-! Evaluate the actual Gram generator and projected physical force on the
manuscript's label ball and angle period using the original ordered jets. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open Variational DerivativeWeight

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 16000000 in
theorem transversePhysical_projection_inputWeight
    {ℓ w Rw : ℝ} (hℓ : 0 < ℓ) {O : Set (Space × ℝ)} (hO : IsOpen O)
    (hCover : transverseLabelAngleRegion ℓ ⊆ O)
    (Q Q₁ : Space × ℝ → E →L[ℝ] F) (f : Space × ℝ → F) (q : ℝ)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O) (hf : ContDiffOn ℝ ∞ f O)
    {A r rf C C₁ H : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hrf : 0 ≤ rf)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hH : 0 ≤ H) {Kf : ℝ} (hKf : 0 < Kf)
    (hFiber : ∀ x ∈ O, ∀ y, ‖y‖ ≤ Kf*‖Q x y‖)
    (hJ : ∀ (z : transverseLabelAngleRegion ℓ) m,
      ‖orderedWordJet transverseLabelAngleAxis Q (z:Space × ℝ) m‖ ≤ C*weight m A r ∧
      ‖orderedWordJet transverseLabelAngleAxis Q₁ (z:Space × ℝ) m‖ ≤ C₁*weight m A r) :
    let P (z : Space × ℝ) := (Ring.inverse (gramOperator (Q z))).comp (Q z).adjoint
    let B (z : Space × ℝ) := -(2:ℝ) • (P z).comp (Q₁ z)
    let g (z : Space × ℝ) := P z (f z)
    let ν₂ := transverseWeightedLabelAngleMeasure ℓ w Rw
    let νTop := transverseLabelAngleMeasure ℓ
    let src (m : ℕ) (z : transverseLabelAngleRegion ℓ) := q • orderedWordJet transverseLabelAngleAxis f (z:Space × ℝ) m
    let proj (m : ℕ) (z : transverseLabelAngleRegion ℓ) := q • orderedWordJet transverseLabelAngleAxis g (z:Space × ℝ) m
    (∀ m, MemLp (src m) 2 ν₂ ∧ MemLp (src m) ∞ νTop ∧
      lpNorm (src m) 2 ν₂+lpNorm (src m) ∞ νTop ≤ H*weight m A rf) →
    let R := 16*r*(1+3*Kf^2*C^2)
    let Cproj := 6*Kf^2*C
    (∀ (z : transverseLabelAngleRegion ℓ) m,
      ‖orderedWordJet transverseLabelAngleAxis B (z:Space × ℝ) m‖ ≤ (6*Cproj*C₁)*weight m A R) ∧
    ∀ m, MemLp (proj m) 2 ν₂ ∧ MemLp (proj m) ∞ νTop ∧
      lpNorm (proj m) 2 ν₂+lpNorm (proj m) ∞ νTop ≤ (6*Cproj*H)*weight m A (max R rf) := by
  intro P B g ν₂ νTop src proj hSrc R Cproj
  let Rf := 2*(4*r)*(1+3*Kf^2*C^2)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hCproj : 0 ≤ Cproj := by dsimp only [Cproj]; positivity
  have h4r : 0 < 4*r := by positivity
  have hPoint (z : transverseLabelAngleRegion ℓ) :=
    transverseFrame_projection_generator_iteratedFDerivWithin_le_weight hO (hCover z.property)
      Q Q₁ hQ hQ₁ hKf hA h4r hC hC₁ hFiber
      (fun m => norm_iteratedFDerivWithin_transverseLabelAngle_le_weight hO (hCover z.property) Q hQ m (hJ z m).1)
      (fun m => norm_iteratedFDerivWithin_transverseLabelAngle_le_weight hO (hCover z.property) Q₁ hQ₁ m (hJ z m).2)
  let z₀ : transverseLabelAngleRegion ℓ := ⟨(0,0),Metric.mem_closedBall_self (by positivity),le_rfl,by positivity⟩
  have hP : ContDiffOn ℝ ∞ P O := (hPoint z₀).1
  have hB : ContDiffOn ℝ ∞ B O := (hPoint z₀).2.1
  have hRad : 2*Rf = R := by dsimp only [Rf,R]; ring
  have hP₀ (z : transverseLabelAngleRegion ℓ) : ‖P z‖ ≤ Cproj := by
    have h := (hPoint z).2.2 0 |>.1
    simpa [P,Cproj,weight] using h
  have hPJet (j : ℕ) (_ : 0 < j) (z : transverseLabelAngleRegion ℓ) :
      ‖orderedWordJet transverseLabelAngleAxis P (z:Space × ℝ) j‖ ≤ Cproj*weight j A R := by
    have h := norm_transverseLabelAngle_orderedWordJet_le_weight hO (hCover z.property) P hP j ((hPoint z).2.2 j).1
    change _ ≤ Cproj*weight j A (2*Rf) at h
    rwa [hRad] at h
  refine ⟨fun z m => ?_,fun m => ?_⟩
  · have h := norm_transverseLabelAngle_orderedWordJet_le_weight hO (hCover z.property) B hB m ((hPoint z).2.2 m).2
    change _ ≤ (6*Cproj*C₁)*weight m A (2*Rf) at h
    rwa [hRad] at h
  · have hCont : Continuous (proj m) := by
      let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → Fin 4 => E)).symm
      have hj : ContinuousOn (fun x => orderedWordJet transverseLabelAngleAxis g x m) O := by
        refine L.continuous.comp_continuousOn (continuousOn_pi.mpr fun j => ?_)
        exact (orderedDerivative_contDiffOn hO (List.ofFn (transverseLabelAngleAxis ∘ j))
          (hP.clm_apply hf)).continuousOn
      exact (hj.comp_continuous continuous_subtype_val (fun z => hCover z.property)).const_smul q
    have hSrc₂ (k : ℕ) : MemLp (src k) 2 ν₂ ∧ lpNorm (src k) 2 ν₂ ≤ H*weight k A rf :=
      ⟨(hSrc k).1, (le_add_of_nonneg_right lpNorm_nonneg).trans (hSrc k).2.2⟩
    have hSrcTop (k : ℕ) : MemLp (src k) ∞ νTop ∧ lpNorm (src k) ∞ νTop ≤ H*weight k A rf :=
      ⟨(hSrc k).2.1, (le_add_of_nonneg_left lpNorm_nonneg).trans (hSrc k).2.2⟩
    have h₂ := memLp_and_lpNorm_smul_orderedWordJet_clm_apply_le_weight
      (ν := ν₂) (p := 2) (by norm_num) hO Subtype.val (fun z => hCover z.property)
      transverseLabelAngleAxis P f q hP hf hA hCproj hH hR hrf hP₀ hPJet hSrc₂ m hCont.aestronglyMeasurable
    have hTop := memLp_and_lpNorm_smul_orderedWordJet_clm_apply_le_weight
      (ν := νTop) (p := ∞) le_top hO Subtype.val (fun z => hCover z.property)
      transverseLabelAngleAxis P f q hP hf hA hCproj hH hR hrf hP₀ hPJet hSrcTop m hCont.aestronglyMeasurable
    refine ⟨h₂.1,hTop.1,(add_le_add h₂.2 hTop.2).trans_eq ?_⟩
    ring

end ChaplyginBlowup.Ray
