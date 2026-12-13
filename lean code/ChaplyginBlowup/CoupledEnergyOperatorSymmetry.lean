import ChaplyginBlowup.CoupledOperatorFormula

/-! Reflection of the original acoustic and Jacobi component maps
identifies the same coupled fixed point by uniqueness. -/

noncomputable section

open ContinuousLinearMap
namespace ChaplyginBlowup

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 6500000 in
theorem coupledEnergyOperator_commutes_of_fixedPoint
    (F : Y →L[ℝ] X) (J : X →L[ℝ] E) (B : X →L[ℝ] Y) (P : E →L[ℝ] X) (A : Y →L[ℝ] E)
    (hSmall : ‖P.comp (A.comp B)‖ ≤ 1/2)
    (Q : Y →L[ℝ] X) (G : Y →L[ℝ] E)
    (hFixed : ∀ f : Y, Q f = F f+P (A (f+B (Q f))) ∧ G f = J (Q f)+A (f+B (Q f)))
    (RX : X →L[ℝ] X) (RY : Y →L[ℝ] Y) (RE : E →L[ℝ] E)
    (hF : ∀ f, RX (F f) = F (RY f)) (hJ : ∀ x, RE (J x) = J (RX x))
    (hB : ∀ x, RY (B x) = B (RX x)) (hP : ∀ e, RX (P e) = P (RE e))
    (hA : ∀ f, RE (A f) = A (RY f)) :
    ∀ f, RX (Q f) = Q (RY f) ∧ RE (G f) = G (RY f) := by
  let R := P.comp (A.comp B)
  have hUnique (f : Y) (q : X) (hQ : q = F f+P (A (f+B q))) : q = Q f := by
    have hd : q-Q f = R (q-Q f) := by
      calc
        _ = (F f+P (A (f+B q)))-(F f+P (A (f+B (Q f)))) :=
          congrArg₂ Sub.sub hQ (hFixed f).1
        _ = _ := by simp only [R,comp_apply,map_sub,map_add]; abel
    have hBound : ‖q-Q f‖ ≤ (1/2:ℝ)*‖q-Q f‖ :=
      (congrArg norm hd).le.trans (R.le_of_opNorm_le hSmall _)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hBound]))
  intro f
  have hQ : RX (Q f) = Q (RY f) := hUnique (RY f) (RX (Q f)) (by
    calc
      _ = RX (F f+P (A (f+B (Q f)))) := congrArg RX (hFixed f).1
      _ = _ := by rw [map_add,hF,hP,hA,map_add,hB])
  refine ⟨hQ,?_⟩
  calc
    _ = RE (J (Q f)+A (f+B (Q f))) := congrArg RE (hFixed f).2
    _ = J (Q (RY f))+A (RY f+B (Q (RY f))) := by rw [map_add,hJ,hA,map_add,hB,hQ]
    _ = G (RY f) := (hFixed (RY f)).2.symm

end ChaplyginBlowup
