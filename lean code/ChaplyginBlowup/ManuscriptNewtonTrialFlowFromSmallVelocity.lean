import ChaplyginBlowup.ManuscriptNewtonRelativeVelocityTraces
import ChaplyginBlowup.ManuscriptNewtonTrialParticleFlow

/-! The actual velocity correction gives the trial's initialized
particle flow under the manuscript's small first-derivative condition. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

theorem norm_fderiv_inverseFlowJacobian_le {X : SpaceTime → Space} {t : ℝ} {y : Space}
    (hJ : DifferentiableAt ℝ (fun x => velocityJacobian X (t,x)) y)
    (hUnit : IsUnit (velocityJacobian X (t,y))) :
    ‖fderiv ℝ (fun x => inverseFlowJacobian X (t,x)) y‖ ≤
      ‖inverseFlowJacobian X (t,y)‖^2*‖fderiv ℝ (fun x => velocityJacobian X (t,x)) y‖ := by
  let J (x : Space) := velocityJacobian X (t,x)
  let G := inverseFlowJacobian X (t,y)
  obtain ⟨u,hu⟩ := hUnit
  have hInverse := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hInverse
  have hF := (hInverse.comp y hJ.hasFDerivAt).fderiv
  have hG : (↑u⁻¹ : Space →L[ℝ] Space) = G := by
    change _ = Ring.inverse (velocityJacobian X (t,y))
    rw [← hu,Ring.inverse_unit]
  change fderiv ℝ (fun x => Ring.inverse (J x)) y = _ at hF
  change ‖fderiv ℝ (fun x => Ring.inverse (J x)) y‖ ≤ ‖G‖^2*‖fderiv ℝ J y‖
  rw [hF]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro dx
  change ‖-((↑u⁻¹ : Space →L[ℝ] Space) * fderiv ℝ J y dx * ↑u⁻¹)‖ ≤ _
  rw [norm_neg,hG]
  calc
    _ ≤ (‖G‖*‖fderiv ℝ J y dx‖)*‖G‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖G‖*(‖fderiv ℝ J y‖*‖dx‖))*‖G‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

theorem exists_initializedNewtonTrialParticleFlow_of_small_velocity
    {T K A δ : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hSmall : T*((A+K^2)*δ) ≤ 1)
    (Φ₀ : ℝ → Space ≃ₜ Space) (v w : SpaceTime → Space) :
    let X (z : SpaceTime) := Φ₀ z.1 z.2
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ClosedSlabFlowRegularity T X v → (∀ a, X (0,a) = a) → ContinuousOn v S →
    (∀ t : I, ContDiff ℝ ∞ (Φ₀ t : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ ((Φ₀ t).symm : Space → Space)) →
    (∀ t : I, eLpNorm (fderiv ℝ (Φ₀ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K) →
    (∀ t : I, eLpNorm (fderiv ℝ ((Φ₀ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K) →
    (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2) S) →
    (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => X (t,x)-x)) →
    ContDiffOn ℝ 1 w S → (∀ t : I, ContDiff ℝ ∞ (fun x => w (t,x))) →
    (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => w (t,x))) →
    (∀ (t : I) x, ‖w (t,x)‖ ≤ δ ∧ ‖velocityJacobian w (t,x)‖ ≤ δ) →
    (∀ (t : I) y, ‖fderiv ℝ (fun x => inverseFlowJacobian X (t,x)) y‖ ≤ A) →
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let Z (z : SpaceTime) := Φ z.1 z.2
      (∀ x, Z (0,x) = x) ∧
      (∀ (t : I) x, HasDerivWithinAt (fun s => Z (s,x)) ((v+w) (t,Z (t,x))) I (t:ℝ)) ∧
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space)) ∧
      (∀ t : I, ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) ∧
      ∀ t : I,
        eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal (K*Real.exp 1) ∧
        eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal (K*Real.exp 1) := by
  intro X I S hFlow hStart hv hX hY hXF hYF hXJet hDisp hw hW hWTrace hWCaps hInvDeriv
  let b := newtonRelativeVelocity X w
  let L := (A+K^2)*δ
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hPoint := flowJacobian_bounds_of_forward_inverse_essSup hK Φ₀ hX hY hXF hYF
  have hInv (t : I) x : ‖inverseFlowJacobian X (t,x)‖ ≤ K :=
    (hPoint (t,x) ⟨t.property,mem_univ _⟩).2
  have hB := newtonRelativeVelocity_closedSpatialTraces hK hFlow hXJet hw hX hW hDisp hWTrace hInv
  have hJac (t : ℝ) (ht : t ∈ I) y : ‖velocityJacobian b (t,y)‖ ≤ L := by
    let s : I := ⟨t,ht⟩
    have hXd := (hX s).differentiable (by simp) y
    have hWd := (hW s).differentiable (by simp) (X (t,y))
    have hJSmooth : ContDiff ℝ ∞ (fun x => velocityJacobian X (t,x)) :=
      (hX s).fderiv_right (by simp)
    have hJd := hJSmooth.differentiable (by simp) y
    have hGd : DifferentiableAt ℝ (fun x => inverseFlowJacobian X (t,x)) y :=
      (differentiableAt_inverse (𝕜 := ℝ) (hFlow.jacobian_isUnit s y)).comp y hJd
    have h := norm_velocityJacobian_newtonRelativeVelocity_le hXd hWd hGd
    have hKf := (hPoint (t,y) ⟨ht,mem_univ _⟩).1
    have hV := hWCaps s (X (t,y))
    have hCoeff : ‖fderiv ℝ (fun x => inverseFlowJacobian X (t,x)) y‖+
        ‖inverseFlowJacobian X (t,y)‖*‖velocityJacobian X (t,y)‖ ≤ A+K^2 := by
      rw [pow_two]
      exact add_le_add (hInvDeriv s y) (mul_le_mul (hInv s y) hKf (norm_nonneg _) hK)
    exact h.trans (mul_le_mul hCoeff (max_le hV.1 hV.2) (by positivity) (by positivity))
  exact exists_initializedNewtonTrialParticleFlow hT hK hL hSmall Φ₀ v w hFlow hStart hv
    hX hY hXF hYF hB.1 hB.2.1 hB.2.2 hJac

end ChaplyginBlowup.Acoustic
