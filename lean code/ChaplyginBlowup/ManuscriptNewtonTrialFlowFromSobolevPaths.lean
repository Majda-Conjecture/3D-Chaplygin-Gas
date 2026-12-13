import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.ManuscriptNewtonTrialFlowFromSmallVelocity

/-! Construct the initialized trial flow from the actual two velocities.
The bound for the derivative of the old inverse Jacobian uses only two
spatial derivatives of the old particle map. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

theorem exists_initializedNewtonTrialParticleFlow_of_background_paths
    {T K B δ : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hSmall : T*(K^2*(B+1)*δ) ≤ 1)
    (Φ₀ : ℝ → Space ≃ₜ Space) (v₀ v₁ : SpaceTime → Space)
    (P₀ : ClosedBackgroundSobolevPath hT v₀ 0)
    (P₁ : ClosedBackgroundSobolevPath hT v₁ 0)
    {U : Set SpaceTime} (hU : IsOpen U)
    (hv₀ : ContDiffOn ℝ 2 v₀ U) (hv₁ : ContDiffOn ℝ 2 v₁ U) :
    let X (z : SpaceTime) := Φ₀ z.1 z.2
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    S ⊆ U →
    ClosedSlabFlowRegularity T X v₀ → (∀ a, X (0,a) = a) →
    (∀ t : I, ContDiff ℝ ∞ (Φ₀ t : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ ((Φ₀ t).symm : Space → Space)) →
    (∀ t : I, eLpNorm (fderiv ℝ (Φ₀ t : Space → Space)) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal K) →
    (∀ t : I, eLpNorm (fderiv ℝ ((Φ₀ t).symm : Space → Space)) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal K) →
    (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime =>
      iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2) S) →
    (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => X (t,x)-x)) →
    (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (fun y => X (t,y)) x‖ ≤ B) →
    (∀ (t : I) x, ‖v₁ (t,x)-v₀ (t,x)‖ ≤ δ ∧
      ‖velocityJacobian v₁ (t,x)-velocityJacobian v₀ (t,x)‖ ≤ δ) →
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let Z (z : SpaceTime) := Φ z.1 z.2
      (∀ x, Z (0,x) = x) ∧
      (∀ (t : I) x, HasDerivWithinAt (fun s => Z (s,x)) (v₁ (t,Z (t,x))) I (t:ℝ)) ∧
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space)) ∧
      (∀ t : I, ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) ∧
      ∀ t : I,
        eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal (K*Real.exp 1) ∧
        eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤
          (volume : Measure Space) ≤ ENNReal.ofReal (K*Real.exp 1) := by
  intro X I S hSU hFlow hStart hX hY hXF hYF hXJet hDisp hX₂ hCaps
  obtain ⟨hV₀,_,_,hV₀Trace,_,_⟩ := P₀.physical_coefficients hU hv₀ hSU
  obtain ⟨hV₁,_,_,hV₁Trace,_,_⟩ := P₁.physical_coefficients hU hv₁ hSU
  let w : SpaceTime → Space := v₁-v₀
  have hw : ContDiffOn ℝ 1 w S :=
    ((hv₁.sub hv₀).of_le (by norm_num)).mono hSU
  have hW (t : I) : ContDiff ℝ ∞ (fun x => w (t,x)) := (hV₁ t).sub (hV₀ t)
  have hWTrace (n : ℕ) :
      HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => w (t,x)) :=
    (hV₁Trace n).sub (hV₀Trace n) hV₁ hV₀
  have hWCaps (t : I) x : ‖w (t,x)‖ ≤ δ ∧ ‖velocityJacobian w (t,x)‖ ≤ δ := by
    refine ⟨(hCaps t x).1,?_⟩
    change ‖fderiv ℝ ((fun y => v₁ (t,y)) - (fun y => v₀ (t,y))) x‖ ≤ δ
    rw [fderiv_sub ((hV₁ t).differentiable (by simp) x) ((hV₀ t).differentiable (by simp) x)]
    exact (hCaps t x).2
  have hPoint := flowJacobian_bounds_of_forward_inverse_essSup hK Φ₀ hX hY hXF hYF
  have hInvDeriv (t : I) y : ‖fderiv ℝ (fun x => inverseFlowJacobian X (t,x)) y‖ ≤ K^2*B := by
    have hJsm : ContDiff ℝ ∞ (fun x => velocityJacobian X (t,x)) :=
      (hX t).fderiv_right (by simp)
    have hJd := hJsm.differentiable (by simp) y
    refine (norm_fderiv_inverseFlowJacobian_le hJd (hFlow.jacobian_isUnit t y)).trans ?_
    have hJ₂ : ‖fderiv ℝ (fun x => velocityJacobian X (t,x)) y‖ ≤ B := by
      change ‖fderiv ℝ (fderiv ℝ (fun x => X (t,x))) y‖ ≤ B
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
      exact hX₂ t y
    exact mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (hPoint (t,y) ⟨t.property,mem_univ _⟩).2 2)
      hJ₂ (norm_nonneg (fderiv ℝ (fun x => velocityJacobian X (t,x)) y)) (sq_nonneg K)
  have hSmall' : T*((K^2*B+K^2)*δ) ≤ 1 := by
    rw [show K^2*B+K^2 = K^2*(B+1) by ring]
    exact hSmall
  obtain ⟨Φ,hΦStart,hΦRate,hΦ,hΦInv,hΦCaps⟩ :=
    exists_initializedNewtonTrialParticleFlow_of_small_velocity hT hK
      (mul_nonneg (sq_nonneg K) hB) hδ hSmall' Φ₀ v₀ w hFlow hStart
      (hv₀.continuousOn.mono hSU) hX hY hXF hYF hXJet hDisp hw hW hWTrace hWCaps hInvDeriv
  have he : v₀+w = v₁ := by
    ext z
    simp only [w,Pi.add_apply,Pi.sub_apply,add_sub_cancel]
  rw [he] at hΦRate
  exact ⟨Φ,hΦStart,hΦRate,hΦ,hΦInv,hΦCaps⟩

end ChaplyginBlowup.Acoustic
