import ChaplyginBlowup.SobolevTaylorSegmentDerivatives
import ChaplyginBlowup.SobolevTaylorOrderedProduct
import ChaplyginBlowup.SobolevTaylorIntegerEstimate

/-! Each actual nonlinear Taylor increment has a zeroth-order Fourier
bound and a bound at the higher integer order with the expected scale. -/

noncomputable section

open MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Sobolev

theorem exists_taylorIncrement_fourier_budget (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G)
    {u v : Space → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (m : ℕ) {C E r : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hr : 1 ≤ r)
    (outer : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fderiv ℝ G) x‖ ≤ C)
    (inner : ∀ x i, 1 ≤ i → i ≤ m →
      ‖iteratedFDeriv ℝ i u x‖ ≤ r^i ∧ ‖iteratedFDeriv ℝ i v x‖ ≤ r^i)
    (delta : ∀ w : List Space, w.length ≤ m → (∀ e ∈ w, ‖e‖ ≤ 1) →
      MemLp (orderedDerivative w (v-u)) 2 volume ∧ lpNorm (orderedDerivative w (v-u)) 2 volume ≤ E*r^w.length) :
    let A := (m.factorial:ℝ)*C*E
    ∃ U F : SpatialL2, (U : Space → ℂ) =ᵐ[volume] (fun x => ((G (v x)-G (u x) : ℝ) : ℂ)) ∧
      IsWeightedTransform m U F ∧ ‖U‖ ≤ A ∧ ‖F‖ ≤ A*(12*r)^m := by
  intro A
  let a (x : Space) := taylorSegmentAverage G (u x) (v x-u x)
  have coeff (i : ℕ) (hi : i ≤ m) (x : Space) :
      ContDiff ℝ ∞ a ∧ ‖iteratedFDeriv ℝ i a x‖ ≤ (i.factorial:ℝ)*C*r^i :=
    taylorSegmentAverage_smooth_and_iteratedFDeriv_le G hG u v hu hv i x
      (fun t _ j hj => outer j (hj.trans hi) (u x+t • (v x-u x)))
      (fun k hk hki => inner x k hk (hki.trans hi))
  have ha := (coeff m le_rfl 0).1
  let L := (m.factorial:ℝ)*C
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hC
  have hCoef (w : List Space) (hw : w.length ≤ m) (hUnit : ∀ e ∈ w, ‖e‖ ≤ 1) (x : Space) :
      ‖orderedDerivative w a x‖ ≤ L*r^w.length := by
    have hRead := iteratedFDeriv_apply_directionWord w.length w.get ha x
    rw [List.ofFn_get] at hRead
    rw [← hRead]
    have hProd : (∏ i : Fin w.length, ‖w.get i‖) ≤ 1 :=
      prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hUnit _ (List.get_mem w i))
    calc
      _ ≤ ‖iteratedFDeriv ℝ w.length a x‖*(∏ i : Fin w.length, ‖w.get i‖) :=
        (iteratedFDeriv ℝ w.length a x).le_opNorm w.get
      _ ≤ ‖iteratedFDeriv ℝ w.length a x‖ := mul_le_of_le_one_right (norm_nonneg _) hProd
      _ ≤ ((w.length.factorial:ℝ)*C)*r^w.length := (coeff w.length hw x).2
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.factorial_le hw)) hC) (pow_nonneg (zero_le_one.trans hr) _)
  let h (x : Space) := G (v x)-G (u x)
  have he : h = fun x => a x ((v-u) x) := by
    funext x
    have diff := taylorSegmentAverage_apply G (hG.of_le (by simp)) (u x) (v x-u x)
    rw [show u x+(v x-u x) = v x by abel] at diff
    exact diff.symm
  have smooth : ContDiff ℝ ∞ h := (hG.comp hv).sub (hG.comp hu)
  have hScale : 1 ≤ 2*r := by linarith only [hr]
  have hA : 0 ≤ A := mul_nonneg hL hE
  have hHigh (w : List Space) (hw : w.length ≤ m) (hUnit : ∀ e ∈ w, ‖e‖ ≤ 1) :
      MemLp (orderedDerivative w h) 2 volume ∧ lpNorm (orderedDerivative w h) 2 volume ≤ A*(2*r)^w.length := by
    rw [he]
    have est := memLp_orderedDerivative_taylorProduct ha (hv.sub hu) w hUnit
      (zero_le_one.trans hr) hL hE (fun l hl => hCoef l (hl.trans hw))
      (fun l hl => delta l (hl.trans hw))
    refine ⟨est.1,est.2.trans_eq ?_⟩
    change (2:ℝ)^w.length*(A*r^w.length) = _
    rw [mul_pow]
    ring
  obtain ⟨U,F,hRep,hF,hU,hCap⟩ := exists_taylor_fourier_budget_of_ordered_derivatives smooth m hA hScale hHigh
  exact ⟨U,F,hRep,hF,hU,hCap.trans_eq (by rw [show 6*(2*r) = 12*r by ring])⟩

end ChaplyginBlowup.Sobolev
