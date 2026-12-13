import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! The material needed to differentiate the closed-slab weak spatial
relations in time is already in the actual Hilbert traces. -/

noncomputable section

open Set Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem spatialWeakDerivative_of_timeTraces {T : ℝ} (hT : 0 < T) (e : Space)
    (u v du dv : Trace T (HilbertSpatialL2 E))
    (hWeak : ∀ t : Icc (0:ℝ) T, IsSpatialWeakDerivative e (u t) (v t))
    (hu : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le u) (du t) (Icc 0 T) t)
    (hv : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le v) (dv t) (Icc 0 T) t)
    (t : Icc (0:ℝ) T) : IsSpatialWeakDerivative e (du t) (dv t) := by
  intro φ
  let P := (innerSL ℝ (E := HilbertSpatialL2 E)).flip (spatialTestL2 φ)
  let Q := (innerSL ℝ (E := HilbertSpatialL2 E)).flip
    (spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ))
  let F (s : ℝ) := P (traceExtension hT.le v s)
  let G (s : ℝ) := -Q (traceExtension hT.le u s)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : F s = G s := by
    change P (v (projIcc 0 T hT.le s)) = -Q (u (projIcc 0 T hT.le s))
    rw [projIcc_of_mem hT.le hs]
    exact hWeak ⟨s,hs⟩ φ
  have hF : HasDerivWithinAt F (P (dv t)) (Icc 0 T) t :=
    P.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (hv t)
  have hG : HasDerivWithinAt G (-Q (du t)) (Icc 0 T) t :=
    (Q.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (hu t)).neg
  have hUniq := uniqueDiffOn_Icc hT (t : ℝ) t.property
  have hG' : HasDerivWithinAt F (-Q (du t)) (Icc 0 T) (t : ℝ) :=
    hG.congr he (he t t.property)
  exact (hF.derivWithin hUniq).symm.trans (hG'.derivWithin hUniq)

end ChaplyginBlowup.TimeSobolev
