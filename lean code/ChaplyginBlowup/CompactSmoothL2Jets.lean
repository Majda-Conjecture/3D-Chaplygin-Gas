import ChaplyginBlowup.SpatialTestDerivative
import ChaplyginBlowup.OrderedDerivatives

/-! Compact smooth data supply actual L² representatives for all their
ordered derivatives, including their exact integral norms. -/

noncomputable section

open MeasureTheory
open scoped ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spatialTestJet (f : SpatialTest E) : List Space → SpatialTest E
  | [] => f
  | e :: l => TestFunction.lineDerivCLM ℝ e (spatialTestJet f l)

theorem spatialTestJet_coe (f : SpatialTest E) (l : List Space) :
    (spatialTestJet f l : Space → E) = orderedDerivative l (f : Space → E) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    funext x
    change (TestFunction.lineDerivCLM ℝ e (spatialTestJet f l) : SpatialTest E) x =
      fderiv ℝ (orderedDerivative l (f : Space → E)) x e
    have h := (spatialTestJet f l).contDiff.differentiable (by simp) x
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),h.lineDeriv_eq_fderiv,ih]

theorem spatialTestJet_hasWeakDerivative (f : SpatialTest E) (l : List Space) (e : Space) :
    IsSpatialWeakDerivative e (spatialTestL2 (spatialTestJet f l)) (spatialTestL2 (spatialTestJet f (e :: l))) :=
  spatialTestL2_hasWeakDerivative e (spatialTestJet f l)

theorem spatialTestJet_norm_sq (f : SpatialTest E) (l : List Space) :
    ‖spatialTestL2 (spatialTestJet f l)‖^2 = ∫ x, ‖orderedDerivative l (f : Space → E) x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialTestL2_ae (spatialTestJet f l)] with x hx
  rw [hx,real_inner_self_eq_norm_sq]
  exact congrArg (fun F : Space → E => ‖F x‖^2) (spatialTestJet_coe f l)

end ChaplyginBlowup
