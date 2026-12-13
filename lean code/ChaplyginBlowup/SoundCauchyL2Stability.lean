import ChaplyginBlowup.SoundCauchyMollifiedEnergy

/-! Same-scale stability for the actual regularised nonlinear equation.
Its L² rate uses the gradients of the two states and has no inverse
power of the smoothing radius. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 7000000 in
private theorem soundMollifiedCoefficient_difference_le (n : ℕ) (i : Fin 3) (u v : H)
    {M : ℝ} (hM : 0 ≤ M)
    (hV : ∀ x, ‖fderiv ℝ (spatialMollifierJetField n [] v) x‖ ≤ M) :
    ‖(soundMollifiedCoefficient n i u-soundMollifiedCoefficient n i v)
      (spatialMollifierJet n [axis i] v)‖ ≤ (‖soundPrincipal (axis i)‖*M)*‖u-v‖ := by
  let A := soundMollifiedCoefficient n i
  let P := soundPrincipal (axis i)
  let d := u-v
  let J := spatialMollifier n (K := AcousticFibre)
  let D := spatialMollifierJet n [axis i] v
  let w := (A u-A v) D
  have hJu : (J u : Space → AcousticFibre) =ᵐ[volume] spatialMollifierJetField n [] u :=
    spatialMollifierJetField_ae n [] u
  have hJv : (J v : Space → AcousticFibre) =ᵐ[volume] spatialMollifierJetField n [] v :=
    spatialMollifierJetField_ae n [] v
  have hJd : ∀ᵐ x ∂(volume : Measure Space), J d x = J u x-J v x := by
    dsimp only [d]
    rw [map_sub]
    exact Lp.coeFn_sub (J u) (J v)
  have hD : ∀ᵐ x ∂(volume : Measure Space), ‖D x‖ ≤ M := by
    filter_upwards [spatialMollifierJetField_ae n [axis i] v] with x hx
    change ‖(spatialMollifierJet n [axis i] v : H) x‖ ≤ M
    rw [hx,← spatialMollifierJetField_fderiv n [] (axis i) v,
      ← mul_one M,← show ‖axis i‖ = 1 from by simp [axis,PiLp.norm_single]]
    exact (fderiv ℝ (spatialMollifierJetField n [] v) x).le_of_opNorm_le (hV x) (axis i)
  have hPoint : ∀ᵐ x ∂(volume : Measure Space), w x = P (J d x) (D x) := by
    have hA (y : H) : ∀ᵐ x ∂(volume : Measure Space),
        A y D x = soundMollifiedCoefficientField n i y x (D x) :=
      spatialCoefficientL2_ae (soundMollifiedCoefficientField_memLp n i y) D
    have hw : w = A u D-A v D := sub_apply _ _ _
    filter_upwards [hA u,hA v,hJu,hJv,hJd,Lp.coeFn_sub (A u D) (A v D)]
      with x hu hv hU hV' hd hsub
    rw [hw,hsub]
    change A u D x-A v D x = P (J d x) (D x)
    rw [hu,hv,hd,soundMollifiedCoefficientField,soundMollifiedCoefficientField]
    change P (soundRest+spatialMollifierJetField n [] u x) (D x)-
        P (soundRest+spatialMollifierJetField n [] v x) (D x) = _
    rw [hU.symm,hV'.symm,← sub_apply,← map_sub,add_sub_add_left_eq_sub]
  have h : ‖w‖ ≤ (‖P‖*M)*‖J d‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hPoint,hD] with x hx hDx
    rw [hx]
    calc
      _ ≤ (‖P‖*‖J d x‖)*‖D x‖ := ((P (J d x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (P.le_opNorm _) (norm_nonneg _))
      _ ≤ (‖P‖*‖J d x‖)*M := mul_le_mul_of_nonneg_left hDx (by positivity)
      _ = (‖P‖*M)*‖J d x‖ := by ring
  exact h.trans (mul_le_mul_of_nonneg_left (spatialMollifier_norm_apply_le n d)
    (mul_nonneg (norm_nonneg P) hM))

set_option maxHeartbeats 6900000 in
theorem soundMollifiedRhs_difference_l2_energy_le (n : ℕ) (u v : H) {Mu Mv : ℝ}
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv)
    (hu : ∀ x, ‖fderiv ℝ (spatialMollifierJetField n [] u) x‖ ≤ Mu)
    (hv : ∀ x, ‖fderiv ℝ (spatialMollifierJetField n [] v) x‖ ≤ Mv) :
    2*⟪u-v,soundMollifiedRhs n u-soundMollifiedRhs n v⟫ ≤
      (∑ i : Fin 3, ‖soundPrincipal (axis i)‖)*(Mu+2*Mv)*‖u-v‖^2 := by
  let d := u-v
  let A := ∑ i : Fin 3, ‖soundPrincipal (axis i)‖
  let B (i : Fin 3) := soundMollifiedCoefficient n i
  let D (i : Fin 3) := spatialMollifierJet n [axis i] (E := AcousticFibre)
  let F := ∑ i : Fin 3,B i u (D i d)
  let G := ∑ i : Fin 3,(B i u-B i v) (D i v)
  have he : soundMollifiedRhs n u-soundMollifiedRhs n v = spatialMollifier n (F+G) := by
    simp only [soundMollifiedRhs,soundMollifiedFlux,← map_sub,← Finset.sum_sub_distrib]
    congr 1
    rw [show F+G = ∑ i : Fin 3,(B i u (D i d)+(B i u-B i v) (D i v)) from
      (Finset.sum_add_distrib ..).symm]
    apply Finset.sum_congr rfl
    intro i _
    rw [show d = u-v from rfl,map_sub,map_sub,sub_apply]
    abel
  have hG : ‖G‖ ≤ A*Mv*‖d‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      soundMollifiedCoefficient_difference_le n i u v hMv hv).trans_eq ?_)
    simp only [← Finset.sum_mul,A,d]
  have hPrincipal : 2*⟪d,spatialMollifier n F⟫ ≤ A*Mu*‖d‖^2 :=
    soundMollifiedPrincipal_l2_energy_le n u d hMu hu
  have hError : ⟪d,spatialMollifier n G⟫ ≤ ‖d‖*(A*Mv*‖d‖) :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((spatialMollifier_norm_apply_le n G).trans hG) (norm_nonneg _)))
  rw [he,map_add,inner_add_right,mul_add]
  exact (add_le_add hPrincipal (mul_le_mul_of_nonneg_left hError zero_le_two)).trans_eq (by
    change _ = A*(Mu+2*Mv)*‖d‖^2
    ring)

end ChaplyginBlowup.Acoustic
