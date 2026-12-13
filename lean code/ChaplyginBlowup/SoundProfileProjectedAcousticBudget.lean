import ChaplyginBlowup.SoundProfileAcousticProjectionWordBudget
import ChaplyginBlowup.LongitudinalMultiplierCylinderWords

/-! Transfer both cylinder estimates to the actual projected remainder.
Only words of the phase coefficient on the common support are charged. -/

noncomputable section

open Set Finset MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

theorem closedProfileAngleWord_congr_slab {T : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SpaceTime × ℝ → E} (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ)
    (hEq : EqOn F G ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    closedProfileAngleWord t l j F = closedProfileAngleWord t l j G := by
  funext y
  apply orderedDerivativeWithin_congr_eqOn _ l (show ((t:ℝ),y.1) ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩)
  exact fun z hz => orderedDerivativeWithin_congr_eqOn hEq _ ⟨hz,mem_univ _⟩

set_option maxHeartbeats 11000000 in
theorem acousticRemainder_projected_closedWord_bounds {T A r s M δ amp B₂ B₀ : ℝ} (hT : 0 < T)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s) (hM : 0 ≤ M) (hδ : 0 < δ) (hamp : 0 ≤ amp)
    (h₂ : 0 ≤ B₂) (h₀ : 0 ≤ B₀) {K : Set Space} (hK : IsClosed K)
    (Y b : SpaceTime → Space) (F R' : SoundProfile) (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ)
    (w : Space → ℝ) (hw : Continuous w) (ν : Measure (Space × ℝ)) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Cnorm := 3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*M*M
    let Q := 3*‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*Cnorm
    let r' := (1+3*δ⁻¹*Q)*r
    let D := 3*‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*δ⁻¹*M
    let cost := 3*(1+3*D*M)
    ContinuousOn Y S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Y z ∈ K → δ ≤ ‖b z‖^2) →
    (∀ z ∈ Ω, Y z.1 ∉ K → F z = 0) →
    EqOn R' (fun z => profileAcousticPhaseProjection (b z.1) (F z)) Ω →
    (∀ x, Y (t,x) ∈ K → ∀ v : List SpaceTime, v.Sublist l →
      ‖orderedDerivativeWithin S v b (t,x)‖ ≤ M*weight v.length A r) →
    (∀ v : List SpaceTime, v.Sublist l → let J := closedProfileAngleWord t v j F
      (∀ y, ‖J y‖ ≤ amp*(B₀*weight (v.length+j) A s)) ∧
      eLpNorm (fun y : Space × ℝ => w y.1 • J y) 2 ν ≤ ENNReal.ofReal (amp*(B₂*weight (v.length+j) A s))) →
    (∀ y, ‖closedProfileAngleWord t l j R' y‖ ≤ amp*((cost*B₀)*weight (l.length+j) A (max r' s))) ∧
    eLpNorm (fun y : Space × ℝ => w y.1 • closedProfileAngleWord t l j R' y) 2 ν ≤
      ENNReal.ofReal (amp*((cost*B₂)*weight (l.length+j) A (max r' s))) := by
  intro S Ω Cnorm Q r' D cost hY hb hF hSize hOff hEq hNormal hIn
  obtain ⟨J,hJ,hNear,hRead⟩ := exists_closedProfile_acousticProjection_on_labels hδ Y b F R' hb hSize hOff hEq
  let P := derivativePartitions l
  let coeff (v : List SpaceTime) := (1+3*D*M)*weight v.length A r'
  let input (B : ℝ) (v : List SpaceTime) := amp*(B*weight (v.length+j) A s)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hr' : 0 ≤ r' := by dsimp only [r',Q,Cnorm]; positivity
  have hW (j : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ weight j A R := by unfold weight; positivity
  have hCoeffNonneg (v : List SpaceTime) : 0 ≤ coeff v :=
    mul_nonneg (by positivity) (hW _ hr')
  have hInputNonneg (B : ℝ) (hB : 0 ≤ B) (v : List SpaceTime) : 0 ≤ input B v :=
    mul_nonneg hamp (mul_nonneg hB (hW _ hs))
  have hCoeffs (i : Fin P.length) : 0 ≤ coeff (P.get i).1 ∧ ∀ x, Y (t,x) ∈ K →
      ‖orderedDerivativeWithin S (P.get i).1 J (t,x)‖ ≤ coeff (P.get i).1 := by
    refine ⟨hCoeffNonneg _,fun x hy => ?_⟩
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have hSub := (subwords_of_derivative_partition (List.get_mem P i)).1
    exact acousticProjection_closed_word_bound hT hA hr hM hδ b J (P.get i).1 hb (t,x) hz
      (hSize _ hz hy) (hNear _ hz hy) (fun v hv => hNormal x hy v (hv.trans hSub))
  have hBounds := closedProfileAngleWord_multiplier_on_labels hT hK Y J F t l j w hw ν coeff (input B₀) (input B₂)
    hY hJ hF hOff hCoeffs (fun i => hIn _ (subwords_of_derivative_partition (List.get_mem P i)).2)
  have hSum (B : ℝ) (hB : 0 ≤ B) :
      (∑ i : Fin P.length, coeff (P.get i).1*input B (P.get i).2) ≤
        amp*((cost*B)*weight (l.length+j) A (max r' s)) := by
    have hParts := ordered_partition_angle_weight_sum l j hA hr' hs
    have hPos : 0 ≤ amp*((1+3*D*M)*B) := by positivity
    calc
      _ = (amp*((1+3*D*M)*B))*(∑ i : Fin P.length, weight (P.get i).1.length A r'*
          weight ((P.get i).2.length+j) A s) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [coeff,input]
        ring
      _ ≤ (amp*((1+3*D*M)*B))*(3*weight (l.length+j) A (max r' s)) :=
        mul_le_mul_of_nonneg_left hParts hPos
      _ = _ := by dsimp only [cost]; ring
  rw [closedProfileAngleWord_congr_slab t l j hRead]
  refine ⟨fun y => (hBounds.1 y).trans (hSum B₀ h₀),hBounds.2.trans ?_⟩
  calc
    _ = ∑ i : Fin P.length, ENNReal.ofReal (coeff (P.get i).1*input B₂ (P.get i).2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.ofReal_mul (hCoeffNonneg _)]
    _ = ENNReal.ofReal (∑ i : Fin P.length, coeff (P.get i).1*input B₂ (P.get i).2) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hCoeffNonneg _) (hInputNonneg B₂ h₂ _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hSum B₂ h₂)

end ChaplyginBlowup.Acoustic
