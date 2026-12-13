import ChaplyginBlowup.ProfileClosedSlabTimeSlices
import ChaplyginBlowup.TransverseLabelAngleDerivativeNorm

/-! Turning the actual label velocity into evaluation on a profile
differential preserves the pointwise ordered-jet budget. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 13700000 in
theorem norm_transportEvaluation_timeJet_le {T : ℝ} (hT : 0 < T)
    {O : Set (Space × ℝ)} (hO : IsOpen O) {A : ℝ × (Space × ℝ) → Space × ℝ}
    (hA : ContDiffOn ℝ ∞ A (Icc (0:ℝ) T ×ˢ O)) (t : Icc (0:ℝ) T) (j m : ℕ)
    (x : Space × ℝ) (hx : x ∈ O) :
    let I := Icc (0:ℝ) T
    let P (z : ℝ × (Space × ℝ)) := (ContinuousLinearMap.apply ℝ E) (A z)
    let bJ (y : Space × ℝ) := iteratedDerivWithin j (fun r => P (r,y)) I t
    let aJ (y : Space × ℝ) := iteratedDerivWithin j (fun r => A (r,y)) I t
    ‖orderedWordJet transverseLabelAngleAxis bJ x m‖ ≤ ‖orderedWordJet transverseLabelAngleAxis aJ x m‖ := by
  intro I P bJ aJ
  let ev : (Space × ℝ) →L[ℝ] (((Space × ℝ) →L[ℝ] E) →L[ℝ] E) := ContinuousLinearMap.apply ℝ E
  have hEv (z : Space × ℝ) : ‖ev z‖ ≤ ‖z‖ := by
    apply (ev z).opNorm_le_bound (norm_nonneg z)
    intro a
    exact (a.le_opNorm z).trans_eq (mul_comm _ _)
  have hEq : EqOn bJ (ev ∘ aJ) O := by
    intro y hy
    have hSlice : ContDiffOn ℝ ∞ (fun r => A (r,y)) I :=
      hA.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => ⟨hr,hy⟩)
    have hj : (j:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl j
    have he := ContinuousLinearMap.iteratedFDerivWithin_comp_left (𝕜 := ℝ) (E := ℝ)
      (F := Space × ℝ) (G := ((Space × ℝ) →L[ℝ] E) →L[ℝ] E)
      (f := fun r => A (r,y)) ev (hSlice t t.property) (uniqueDiffOn_Icc hT) t.property hj
    exact congrArg (fun B => B (fun _ : Fin j => (1:ℝ))) he
  have haJ : ContDiffOn ℝ ∞ aJ O :=
    (profile_timeJet_contDiffOn_closedSlab hT hO hA j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hy => ⟨t.property,hy⟩)
  rw [PiLp.norm_eq_of_L2 (orderedWordJet transverseLabelAngleAxis bJ x m),
    PiLp.norm_eq_of_L2 (orderedWordJet transverseLabelAngleAxis aJ x m)]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro w _
  let ds := List.ofFn (transverseLabelAngleAxis ∘ w)
  change ‖orderedDerivative ds bJ x‖^2 ≤ ‖orderedDerivative ds aJ x‖^2
  rw [orderedDerivative_congr hO ds hEq hx,
    orderedDerivative_map (X := Space × ℝ) (E := Space × ℝ) (F := ((Space × ℝ) →L[ℝ] E) →L[ℝ] E)
      hO ds ev haJ hx]
  change ‖ev (orderedDerivative ds aJ x)‖^2 ≤ ‖orderedDerivative ds aJ x‖^2
  gcongr
  exact hEv (orderedDerivative ds aJ x)

end ChaplyginBlowup.Ray
