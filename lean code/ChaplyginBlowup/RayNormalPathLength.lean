import ChaplyginBlowup.Equation
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.ODE.Gronwall

/-! The upper bound for the phase covector uses the inverse-transpose
evolution on the very same closed particle path. -/

noncomputable section

open Set Filter ContinuousLinearMap

namespace ChaplyginBlowup.Ray

open TimeSobolev

set_option maxHeartbeats 1700000 in
theorem norm_closedParticle_normal_le {T B : ℝ} (hT : 0 ≤ T)
    (N : Trace T Space) (M : Trace T (Space →L[ℝ] Space))
    (hM : ∀ t : Icc (0:ℝ) T, ‖M t‖ ≤ B)
    (hD : ∀ (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT N)
      (-((M t).adjoint (N t))) (Icc 0 T) (t:ℝ)) :
    ∀ t : Icc (0:ℝ) T, ‖N t‖ ≤ ‖N (leftEndpoint hT)‖*Real.exp (B*(t:ℝ)) := by
  let I := Icc (0:ℝ) T
  let n : ℝ → Space := traceExtension hT N
  let W (s : ℝ) : Space :=
    -((M (projIcc 0 T hT s)).adjoint (N (projIcc 0 T hT s)))
  have he (t : I) : n (t:ℝ) = N t := by
    simp only [n,traceExtension,projIcc_of_mem hT t.property,Subtype.coe_eta]
  have hW (t : I) : W (t:ℝ) = -((M t).adjoint (N t)) := by
    simp only [W,projIcc_of_mem hT t.property,Subtype.coe_eta]
  have h₀ : ‖n 0‖ ≤ ‖N (leftEndpoint hT)‖ := by
    change ‖n ((leftEndpoint hT : I) : ℝ)‖ ≤ _
    rw [he]
  have hOn : ContinuousOn n (Icc 0 T) :=
    (N.continuous.comp continuous_projIcc).continuousOn
  have hRight (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt n (W s) (Ici s) s := by
    let t : I := ⟨s,Ico_subset_Icc_self hs⟩
    rw [show W s = -((M t).adjoint (N t)) from hW t]
    exact (hD t).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  have hRate (s : ℝ) (hs : s ∈ Ico 0 T) : ‖W s‖ ≤ B*‖n s‖+0 := by
    let t : I := ⟨s,Ico_subset_Icc_self hs⟩
    rw [show W s = -((M t).adjoint (N t)) from hW t, norm_neg,add_zero,
      show n s = N t from he t]
    let J : Space →L[ℝ] Space := (M t).adjoint
    have hJ : ‖J‖ = ‖M t‖ :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).norm_map (M t)
    exact (J.le_opNorm (N t)).trans (mul_le_mul_of_nonneg_right (hJ.trans_le (hM t)) (norm_nonneg _))
  intro t
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := n) (f' := W) (K := B) (ε := 0)
    hOn hRight h₀ hRate (t:ℝ) t.property
  simpa only [gronwallBound_ε0,sub_zero,he] using h

end ChaplyginBlowup.Ray
