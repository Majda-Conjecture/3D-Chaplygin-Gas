import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.SpatialMollifierJetFields
import ChaplyginBlowup.SpatialCoefficientTimeContinuity
import ChaplyginBlowup.SpatialSymmetricEnergy
import ChaplyginBlowup.ProjectedSpatialMollifier

/-! Spatial regularisation of the actual symmetric Cauchy equation in
the proof of the supplement's local existence lemma. The mollifier
acts on both sides of the principal spatial derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

private def mollifierKernelNorm (n : ℕ) : ℝ :=
  lpNorm (spatialMollifierJetKernel n []) 2 (volume : Measure Space)

private theorem mollifierKernelNorm_nonneg (n : ℕ) : 0 ≤ mollifierKernelNorm n :=
  lpNorm_nonneg

private theorem spatialMollifierJetField_sub (n : ℕ) (l : List Space) (u v : H) :
    spatialMollifierJetField n l (u-v) = spatialMollifierJetField n l u-spatialMollifierJetField n l v := by
  apply (Continuous.ae_eq_iff_eq (volume : Measure Space)
    (spatialMollifierJetField_smooth n l (u-v)).continuous
      ((spatialMollifierJetField_smooth n l u).continuous.sub
        (spatialMollifierJetField_smooth n l v).continuous)).mp
  filter_upwards [spatialMollifierJetField_ae n l (u-v),spatialMollifierJetField_ae n l u,
    spatialMollifierJetField_ae n l v,Lp.coeFn_sub (spatialMollifierJet n l u)
      (spatialMollifierJet n l v)] with x hSub hu hv hLp
  change spatialMollifierJetField n l (u-v) x =
    spatialMollifierJetField n l u x-spatialMollifierJetField n l v x
  rw [← hSub,← hu,← hv,map_sub]
  exact hLp

def soundMollifiedCoefficientField (n : ℕ) (i : Fin 3) (u : H) (x : Space) :
    AcousticFibre →L[ℝ] AcousticFibre :=
  soundPrincipal (axis i) (soundRest+spatialMollifierJetField n [] u x)

theorem soundMollifiedCoefficientField_contDiff (n : ℕ) (i : Fin 3) (u : H) :
    ContDiff ℝ ∞ (soundMollifiedCoefficientField n i u) :=
  (soundPrincipal (axis i)).contDiff.comp
    (contDiff_const.add (spatialMollifierJetField_smooth n [] u))

theorem soundMollifiedCoefficientField_norm_le (n : ℕ) (i : Fin 3) (u : H) (x : Space) :
    ‖soundMollifiedCoefficientField n i u x‖ ≤
      ‖soundPrincipal (axis i)‖*(‖soundRest‖+mollifierKernelNorm n*‖u‖) := by
  refine ((soundPrincipal (axis i)).le_opNorm _).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (le_refl _) (spatialMollifierJetField_norm_le n [] u x)))
    (norm_nonneg _)

theorem soundMollifiedCoefficientField_memLp (n : ℕ) (i : Fin 3) (u : H) :
    MemLp (soundMollifiedCoefficientField n i u) ∞ (volume : Measure Space) := by
  have h := (soundMollifiedCoefficientField_contDiff n i u).continuous
  exact memLp_top_of_bound h.aestronglyMeasurable _ (Eventually.of_forall
    (soundMollifiedCoefficientField_norm_le n i u))

def soundMollifiedCoefficient (n : ℕ) (i : Fin 3) (u : H) : H →L[ℝ] H :=
  spatialCoefficientL2 (soundMollifiedCoefficientField_memLp n i u)

theorem soundMollifiedCoefficient_symmetric (n : ℕ) (i : Fin 3) (u w v : H) :
    ⟪w,soundMollifiedCoefficient n i u v⟫ = ⟪soundMollifiedCoefficient n i u w,v⟫ := by
  apply spatialCoefficientL2_symmetric
  filter_upwards with x p q
  rw [soundMollifiedCoefficientField,soundPrincipal_apply]
  exact acousticPrincipal_inner _ _ _ p q

private theorem soundMollifiedCoefficient_norm_le (n : ℕ) (i : Fin 3) (u : H) :
    ‖soundMollifiedCoefficient n i u‖ ≤
      ‖soundPrincipal (axis i)‖*(‖soundRest‖+mollifierKernelNorm n*‖u‖) :=
  spatialCoefficientL2_norm_le _ (by positivity [mollifierKernelNorm_nonneg n])
    (Eventually.of_forall (soundMollifiedCoefficientField_norm_le n i u))

private theorem soundMollifiedCoefficient_sub_le (n : ℕ) (i : Fin 3) (u v : H) :
    ‖soundMollifiedCoefficient n i u-soundMollifiedCoefficient n i v‖ ≤
      (‖soundPrincipal (axis i)‖*mollifierKernelNorm n)*‖u-v‖ := by
  rw [soundMollifiedCoefficient,soundMollifiedCoefficient,← spatialCoefficientL2_sub]
  apply spatialCoefficientL2_norm_le _ (by positivity [mollifierKernelNorm_nonneg n])
  filter_upwards with x
  change ‖soundMollifiedCoefficientField n i u x-soundMollifiedCoefficientField n i v x‖ ≤ _
  rw [soundMollifiedCoefficientField,soundMollifiedCoefficientField,← map_sub,
    add_sub_add_left_eq_sub,← Pi.sub_apply,← spatialMollifierJetField_sub]
  exact ((soundPrincipal (axis i)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (spatialMollifierJetField_norm_le n [] (u-v) x) (norm_nonneg _)).trans_eq
      (mul_assoc ..).symm)

def soundMollifiedFlux (n : ℕ) (u : H) : H :=
  ∑ i : Fin 3, soundMollifiedCoefficient n i u (spatialMollifierJet n [axis i] u)

def soundMollifiedRhs (n : ℕ) (u : H) : H :=
  spatialMollifier n (soundMollifiedFlux n u)

private theorem soundMollifiedRhs_term_sub_le (n : ℕ) (i : Fin 3) {R : ℝ}
    {u v : H} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    let A := soundMollifiedCoefficient n i
    let D := spatialMollifierJet n [axis i] (E := AcousticFibre)
    ‖A u (D u)-A v (D v)‖ ≤
      (‖soundPrincipal (axis i)‖*(‖soundRest‖+2*mollifierKernelNorm n*R)*‖D‖)*‖u-v‖ := by
  intro A D
  let a := ‖soundPrincipal (axis i)‖
  let k := mollifierKernelNorm n
  have hk : 0 ≤ k := mollifierKernelNorm_nonneg n
  have ha : 0 ≤ a := norm_nonneg (soundPrincipal (axis i))
  have hR : 0 ≤ R := (norm_nonneg v).trans hv
  have hA : ‖A u‖ ≤ a*(‖soundRest‖+k*R) :=
    (soundMollifiedCoefficient_norm_le n i u).trans (by gcongr)
  have hSub : ‖A u-A v‖ ≤ (a*k)*‖u-v‖ := soundMollifiedCoefficient_sub_le n i u v
  have hD : ‖D v‖ ≤ ‖D‖*R :=
    (D.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  rw [show A u (D u)-A v (D v) = A u (D (u-v))+(A u-A v) (D v) by
    rw [map_sub,map_sub,sub_apply]; abel]
  calc
    _ ≤ ‖A u (D (u-v))‖ + ‖(A u-A v) (D v)‖ := norm_add_le _ _
    _ ≤ (a*(‖soundRest‖+k*R))*(‖D‖*‖u-v‖)+((a*k)*‖u-v‖)*(‖D‖*R) := by
      apply add_le_add
      · exact ((A u).le_opNorm _).trans
          (mul_le_mul hA (D.le_opNorm _) (norm_nonneg _)
            (mul_nonneg ha (add_nonneg (norm_nonneg _) (mul_nonneg hk hR))))
      · exact ((A u-A v).le_opNorm _).trans
          (mul_le_mul hSub hD (norm_nonneg _) (mul_nonneg (mul_nonneg ha hk) (norm_nonneg _)))
    _ = _ := by change _ = (a*(‖soundRest‖+2*k*R)*‖D‖)*‖u-v‖; ring

set_option maxHeartbeats 6500000 in
theorem exists_soundMollifiedFlux_lipschitzOn (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzOnWith L (soundMollifiedFlux n) (Metric.closedBall (0:H) R) := by
  let B (i : Fin 3) := ‖soundPrincipal (axis i)‖*(‖soundRest‖+2*mollifierKernelNorm n*R)*
    ‖spatialMollifierJet n [axis i] (E := AcousticFibre)‖
  have hB (i : Fin 3) : 0 ≤ B i := by dsimp only [B]; positivity [mollifierKernelNorm_nonneg n]
  refine ⟨⟨∑ i : Fin 3,B i, Finset.sum_nonneg fun i _ => hB i⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hu' : ‖u‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
  have hv' : ‖v‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  rw [dist_eq_norm,dist_eq_norm]
  change ‖soundMollifiedFlux n u-soundMollifiedFlux n v‖ ≤
    (∑ i : Fin 3,B i)*‖u-v‖
  simp only [soundMollifiedFlux,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => soundMollifiedRhs_term_sub_le n i hu' hv'

end ChaplyginBlowup.Acoustic
