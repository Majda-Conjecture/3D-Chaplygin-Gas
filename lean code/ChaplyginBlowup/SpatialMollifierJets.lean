import ChaplyginBlowup.SpatialAverageWeakDerivative

/-! The actual mollifier has spatial weak derivatives of each order,
obtained by differentiating its compact smooth kernel. -/

noncomputable section

open ContinuousLinearMap
open scoped Distributions

namespace ChaplyginBlowup

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def spatialMollifierJetTest (n : ℕ) : List Space → SpatialTest ℝ
  | [] => spatialSmoothingTest n
  | e :: l => -TestFunction.lineDerivCLM (k := ⊤) ℝ e (spatialMollifierJetTest n l)

def spatialMollifierJet (n : ℕ) (l : List Space) : HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E :=
  let φ := spatialMollifierJetTest n l
  spatialTranslationAverage φ φ.contDiff.continuous φ.hasCompactSupport

theorem spatialMollifierJet_nil (n : ℕ) :
    spatialMollifierJet (E := E) n [] = spatialMollifier n := rfl

theorem spatialMollifierJet_weakDerivative (n : ℕ) (l : List Space) (e : Space)
    (u : HilbertSpatialL2 E) :
    IsSpatialWeakDerivative e (spatialMollifierJet n l u) (spatialMollifierJet n (e :: l) u) :=
  spatialTranslationAverage_hasWeakDerivative (spatialMollifierJetTest n l) e u

theorem spatialMollifierJet_cons_eq (n : ℕ) (l : List Space) (e : Space)
    {u du : HilbertSpatialL2 E} (h : IsSpatialWeakDerivative e u du) :
    spatialMollifierJet n (e :: l) u = spatialMollifierJet n l du := by
  apply (spatialMollifierJet_weakDerivative n l e u).unique
  let φ := spatialMollifierJetTest n l
  exact h.spatialTranslationAverage φ φ.contDiff.continuous φ.hasCompactSupport

theorem spatialMollifierJet_eq_of_weakDerivatives (n : ℕ) (u : List Space → HilbertSpatialL2 E)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l))) (l : List Space) :
    spatialMollifierJet n l (u []) = spatialMollifier n (u l) := by
  induction l with
  | nil => rw [spatialMollifierJet_nil]
  | cons e l ih =>
    have h := spatialMollifierJet_weakDerivative n l e (u [])
    rw [ih] at h
    exact h.unique ((hu l e).spatialTranslationAverage _ _ _)

end ChaplyginBlowup
