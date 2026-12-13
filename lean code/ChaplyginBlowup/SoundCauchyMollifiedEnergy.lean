import ChaplyginBlowup.SoundCauchyRegularisation
import ChaplyginBlowup.SpatialMollifierAdjoint
import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.SpatialWeakCommutator

/-! The symmetric principal part gives the physical L² energy estimate
for the regularised nonlinear Cauchy equation. Its factor uses the
actual gradient of the smoothed state. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

private theorem soundMollifiedCoefficientField_fderiv (n : ℕ) (i : Fin 3) (u : H) (x : Space) :
    fderiv ℝ (soundMollifiedCoefficientField n i u) x =
      (soundPrincipal (axis i)).comp (fderiv ℝ (spatialMollifierJetField n [] u) x) := by
  have h := (spatialMollifierJetField_smooth n [] u).differentiable (by simp) x
  have hRest := (hasFDerivAt_const (𝕜 := ℝ) soundRest x).add h.hasFDerivAt
  change fderiv ℝ (fun y : Space => soundPrincipal (axis i)
    (soundRest+spatialMollifierJetField n [] u y)) x = _
  simpa only [zero_add,Function.comp_def,Pi.add_apply] using
    ((soundPrincipal (axis i)).hasFDerivAt.comp x hRest).fderiv

set_option maxHeartbeats 6500000 in
theorem soundMollifiedPrincipal_l2_energy_le (n : ℕ) (u v : H) {M : ℝ} (hM : 0 ≤ M)
    (hGrad : ∀ x, ‖fderiv ℝ (spatialMollifierJetField n [] u) x‖ ≤ M) :
    2*⟪v,spatialMollifier n (∑ i : Fin 3,
      soundMollifiedCoefficient n i u (spatialMollifierJet n [axis i] v))⟫ ≤
      (∑ i : Fin 3, ‖soundPrincipal (axis i)‖)*M*‖v‖^2 := by
  let J := spatialMollifier n (K := AcousticFibre)
  let A (i : Fin 3) := soundMollifiedCoefficientField n i u
  have hSmooth (i : Fin 3) : ContDiff ℝ 1 (A i) :=
    (soundMollifiedCoefficientField_contDiff n i u).of_le (by simp)
  have hBound (i : Fin 3) (x : Space) :
      ‖fderiv ℝ (A i) x‖ ≤ ‖soundPrincipal (axis i)‖*M := by
    rw [show A i = soundMollifiedCoefficientField n i u from rfl,soundMollifiedCoefficientField_fderiv]
    exact ((soundPrincipal (axis i)).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (hGrad x) (norm_nonneg _))
  have hSym (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space), ∀ p q : AcousticFibre,
      ⟪p,A i x q⟫ = ⟪A i x p,q⟫ := by
    filter_upwards with x p q
    simp only [A,soundMollifiedCoefficientField,soundPrincipal_apply]
    exact acousticPrincipal_inner _ _ _ p q
  have hJ : ‖J v‖ ≤ ‖v‖ := spatialMollifier_norm_apply_le n _
  have hEnergy (i : Fin 3) :
      2*⟪J v,soundMollifiedCoefficient n i u (spatialMollifierJet n [axis i] v)⟫ ≤
        (‖soundPrincipal (axis i)‖*M)*‖v‖^2 := by
    have hWeak : IsSpatialWeakDerivative (axis i) (J v) (spatialMollifierJet n [axis i] v) := by
      simpa only [spatialMollifierJet_nil] using spatialMollifierJet_weakDerivative n [] (axis i) v
    have h := spatialCoefficient_principal_inner_le (soundMollifiedCoefficientField_memLp n i u)
      (hSmooth i) (mul_nonneg (norm_nonneg (soundPrincipal (axis i))) hM) (hBound i) (hSym i) hWeak
    rw [show ‖axis i‖ = 1 from by simp [axis,PiLp.norm_single],mul_one] at h
    have h' := mul_le_mul_of_nonneg_left h zero_le_two
    change 2*⟪J v,soundMollifiedCoefficient n i u (spatialMollifierJet n [axis i] v)⟫ ≤
      2*(‖soundPrincipal (axis i)‖*M/2*‖J v‖^2) at h'
    calc
      _ ≤ (‖soundPrincipal (axis i)‖*M)*‖J v‖^2 := h'.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hJ 2)
        (mul_nonneg (norm_nonneg (soundPrincipal (axis i))) hM)
  rw [spatialMollifier_inner,inner_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ i : Fin 3,(‖soundPrincipal (axis i)‖*M)*‖v‖^2 :=
      Finset.sum_le_sum fun i _ => hEnergy i
    _ = _ := by simp only [← Finset.sum_mul]

theorem soundMollifiedRhs_l2_energy_le (n : ℕ) (u : H) {M : ℝ} (hM : 0 ≤ M)
    (hGrad : ∀ x, ‖fderiv ℝ (spatialMollifierJetField n [] u) x‖ ≤ M) :
    2*⟪u,soundMollifiedRhs n u⟫ ≤
      (∑ i : Fin 3, ‖soundPrincipal (axis i)‖)*M*‖u‖^2 :=
  soundMollifiedPrincipal_l2_energy_le n u u hM hGrad

theorem soundMollifiedL2Energy_time_derivative {n : ℕ} {Y : ℝ → H} {I : Set ℝ}
    {t M : ℝ} (hY : HasDerivWithinAt Y (soundMollifiedRhs n (Y t)) I t)
    (hM : 0 ≤ M)
    (hGrad : ∀ x, ‖fderiv ℝ (spatialMollifierJetField n [] (Y t)) x‖ ≤ M) :
    let d := 2*⟪Y t,soundMollifiedRhs n (Y t)⟫
    HasDerivWithinAt (fun s => ‖Y s‖^2) d I t ∧
      d ≤ (∑ i : Fin 3, ‖soundPrincipal (axis i)‖)*M*‖Y t‖^2 :=
  ⟨hY.norm_sq,soundMollifiedRhs_l2_energy_le n (Y t) hM hGrad⟩

theorem exists_soundMollifiedRhs_l2_energy_le_of_spatial_words :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : List Space → H),
      HasSpatialWeakDerivativesTo 3 u →
      ∀ {L : ℝ}, 0 ≤ L → (∀ j ≤ 3, spatialWordMaximum u j ≤ L) →
      2*⟪u [],soundMollifiedRhs n (u [])⟫ ≤ C*L*‖u []‖^2 := by
  obtain ⟨D,hD,hGrad⟩ := exists_uniform_mollifiedGradient_bound (K := AcousticFibre)
  let A := ∑ i : Fin 3, ‖soundPrincipal (axis i)‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => norm_nonneg (soundPrincipal (axis i))
  refine ⟨1+A*D,by positivity,?_⟩
  intro n u hu L hL hLow
  have h := soundMollifiedRhs_l2_energy_le n (u []) (mul_nonneg hD.le hL)
    (hGrad n u 3 le_rfl hu hL hLow)
  change 2*⟪u [],soundMollifiedRhs n (u [])⟫ ≤ A*(D*L)*‖u []‖^2 at h
  rw [← mul_assoc A D L] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hL) (sq_nonneg _))

end ChaplyginBlowup.Acoustic
