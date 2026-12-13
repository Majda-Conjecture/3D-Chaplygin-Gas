import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.PiolaKineticTimeBounds

/-! Read the actual acoustic coefficient words from the spatial tensors of
the finite-time physical background. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 5700000 in
/-- The spatial tensor hypothesis for velocity recovery gives the
ordered words used by the acoustic energy estimate, with the same
order and on the same physical space-time field. -/
theorem contDiffOn_one_spatialWords_of_tensor {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {m : ℕ} {a : SpaceTime → E}
    (hSlice : ∀ t ∈ I, ContDiff ℝ ∞ (fun x => a (t,x)))
    (hTensor : ∀ k ≤ m, ContDiffOn ℝ 1
      (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => a (z.1,x)) z.2) (Prod.fst ⁻¹' I)) :
    ∀ l : List Space, l.length ≤ m → ContDiffOn ℝ 1
      (orderedDerivative (spacetimeSpatialWord l) a) (Prod.fst ⁻¹' I) := by
  let O := (Prod.fst : SpaceTime → ℝ) ⁻¹' I
  have hO : IsOpen O := hI.preimage continuous_fst
  let A (l : List Space) (z : SpaceTime) := orderedDerivative l (fun x => a (z.1,x)) z.2
  have hA (l : List Space) (hl : l.length ≤ m) : ContDiffOn ℝ 1 (A l) O := by
    let w (i : Fin l.length) := l.get i
    let L : (Space [×l.length]→L[ℝ] E) →ₗ[ℝ] E :=
      ⟨⟨fun F => F w,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    let D : (Space [×l.length]→L[ℝ] E) →L[ℝ] E :=
      L.mkContinuous (∏ i, ‖w i‖) fun F => (F.le_opNorm w).trans_eq (mul_comm _ _)
    refine (D.contDiff.comp_contDiffOn (hTensor l.length hl)).congr ?_
    intro z hz
    change orderedDerivative l (fun x => a (z.1,x)) z.2 =
      iteratedFDeriv ℝ l.length (fun x => a (z.1,x)) z.2 w
    simpa only [w,List.ofFn_get] using
      (iteratedFDeriv_apply_directionWord l.length w (hSlice z.1 hz) z.2).symm
  have hEq (l : List Space) (hl : l.length ≤ m) :
      EqOn (orderedDerivative (spacetimeSpatialWord l) a) (A l) O := by
    induction l with
    | nil => intro z _; rfl
    | cons e l ih =>
      rintro ⟨t,x⟩ hz
      have hl' : l.length ≤ m := by simp only [List.length_cons] at hl; omega
      have hD := ((hA l hl').contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
      change directional (0,e) (orderedDerivative (spacetimeSpatialWord l) a) (t,x) =
        directional e (fun y => A l (t,y)) x
      rw [directional_congr hO (0,e) (ih hl') hz]
      exact congrArg (fun Q : Space →L[ℝ] E => Q e)
        (hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv.symm
  intro l hl
  exact (hA l hl).congr (hEq l hl)

end ChaplyginBlowup.Acoustic
