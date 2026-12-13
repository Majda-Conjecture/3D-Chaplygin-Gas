import ChaplyginBlowup.Statement
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! An infinite limsup of the vorticity magnitude at the origin implies blowup of the essential supremum of the velocity gradient. -/
noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

theorem curl_le_jacobian (v : Space → Space) (x : Space) :
    ‖curl v x‖ ≤ Real.sqrt 2 * jacobianSize v x := by
  let A (i j : Fin 3) : ℝ := fderiv ℝ v x (axis i) j
  have hj : (jacobianSize v x)^2 = ∑ i : Fin 3, ∑ j : Fin 3, (A i j)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hc : ‖curl v x‖^2 =
      (A 1 2 - A 2 1)^2 + (A 2 0 - A 0 2)^2 + (A 0 1 - A 1 0)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rfl
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsq : ‖curl v x‖^2 ≤ (Real.sqrt 2 * jacobianSize v x)^2 := by
    rw [hc, mul_pow, h2, hj]
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (A 1 2 + A 2 1), sq_nonneg (A 2 0 + A 0 2),
      sq_nonneg (A 0 1 + A 1 0), sq_nonneg (A 0 0), sq_nonneg (A 1 1), sq_nonneg (A 2 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq

theorem SolvesOn.smoothV_slice {u : Flow} {T t : ℝ} (hu : SolvesOn u T) (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (u.v t) :=
  ContDiffOn.comp_contDiff hu.smoothV (f := fun x : Space => (t,x))
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)

theorem continuous_jacobianSize {v : Space → Space} (hv : ContDiff ℝ ∞ v) :
    Continuous (jacobianSize v) := by
  have hA (i j : Fin 3) : Continuous (fun x => fderiv ℝ v x (axis i) j) :=
    (PiLp.continuous_apply _ _ j).comp <|
      (hv.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (hA i j).pow 2)

theorem jacobian_le_eLpNorm {v : Space → Space} (hv : ContDiff ℝ ∞ v) (x : Space) :
    ENNReal.ofReal (jacobianSize v x) ≤ eLpNorm (jacobianSize v) ⊤ volume := by
  have hf := continuous_jacobianSize hv
  let S : Set Space := {y | ‖jacobianSize v y‖ₑ ≤ eLpNorm (jacobianSize v) ⊤ volume}
  have hc : IsClosed S := isClosed_le hf.enorm continuous_const
  have hd : Dense S := Measure.dense_of_ae (μ := volume) ae_le_eLpNormEssSup
  have hx : x ∈ S := hc.closure_eq ▸ hd x
  change ‖jacobianSize v x‖ₑ ≤ _ at hx
  have hpos : 0 ≤ jacobianSize v x := Real.sqrt_nonneg _
  rwa [Real.enorm_eq_ofReal hpos] at hx

theorem gradientBlowup_of_origin {u : Flow} {T : ℝ}
    (hu : SolvesOn u T) (ho : OriginBlowup u T) : GradientBlowup u T := by
  intro K hK a ha
  have htwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨t, ht, hω⟩ := ho (Real.sqrt 2 * K) (mul_pos htwo hK) a ha
  have hj := lt_of_lt_of_le hω (curl_le_jacobian (u.v t) 0)
  have hKj := lt_of_mul_lt_mul_left hj htwo.le
  have ht' : t ∈ Ico 0 T := ⟨ha.1.trans ht.1.le, ht.2⟩
  refine ⟨t, ht, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hK.le).2 hKj |>.trans_le ?_⟩
  exact jacobian_le_eLpNorm (hu.smoothV_slice ht') 0

end ChaplyginBlowup
