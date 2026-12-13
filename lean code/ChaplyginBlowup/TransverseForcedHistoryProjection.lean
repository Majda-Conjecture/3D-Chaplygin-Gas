import ChaplyginBlowup.FixedProjectionVariational
import ChaplyginBlowup.TimeBackwardIntegral

/-! The forced transverse history uses the original zero-average carrier.
The projected equation recovers the constant of integration with the
actual Gram, skew and exterior forcing terms. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The ambient operator in the projected historical amplitude equation. -/
def transverseHistoryOperator {T : ℝ} (hT : 0 ≤ T)
    (gram skew : TimeL2 T E →L[ℝ] TimeL2 T E) : TimeL2 T E →L[ℝ] TimeL2 T E :=
  gram-(timeBackwardIntegral hT).comp skew

set_option maxHeartbeats 6000000 in
theorem exists_transverseForcedHistory_of_projectedCoercivity
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (gram skew : TimeL2 T E →L[ℝ] TimeL2 T E)
    (F : TimeL2 T E) (w₀ : E)
    (hCo : ∀ u : TimeL2 T E, totalTimeIntegral hT.le u = 0 →
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le gram skew u,u⟫) :
    let A := transverseHistoryOperator hT.le gram skew
    let I := timeBackwardIntegral (E := E) hT.le
    let c := timeConstant T w₀
    let P := timeMeanZeroProjection (E := E) hT.le
    ∃ (w : TimeL2 T E) (C : E),
      totalTimeIntegral hT.le w = T • w₀ ∧ A w+I F = timeConstant T C ∧
      κ*‖w-c‖ ≤ ‖P (I F+A c)‖ ∧
      ∀ (v : TimeL2 T E) (C' : E), totalTimeIntegral hT.le v = T • w₀ →
        A v+I F = timeConstant T C' → v = w := by
  intro A I c P
  let J := totalTimeIntegral (E := E) hT.le
  let W := J.ker
  let F' := -(I F+A c)
  have hP : P = W.starProjection := timeMeanZeroProjection_eq_starProjection hT
  have hCo' (y : TimeL2 T E) (hy : y ∈ W) : κ*‖y‖^2 ≤ ⟪A y,y⟫ :=
    hCo y (LinearMap.mem_ker.mp hy)
  obtain ⟨y,hy,hyNorm,hU⟩ := exists_fixedProjection_solution W A hκ hCo' F'
  let w := (y : TimeL2 T E)+c
  have hc : J c = T • w₀ := totalTimeIntegral_timeConstant hT.le w₀
  have hyJ : J y = 0 := LinearMap.mem_ker.mp y.property
  have hw : J w = T • w₀ := by simp only [w,map_add,hyJ,hc,zero_add]
  have hy' : P (A y) = -(P (I F+A c)) := by
    rw [hP,hy,show F' = -(I F+A c) from rfl,map_neg]
  have hproj : P (A w+I F) = 0 := by
    simp only [w,map_add,hy']
    abel
  let z := A w+I F
  let C := T⁻¹ • J z
  have hConst : z = timeConstant T C := by
    change z-timeConstant T C = 0 at hproj
    exact sub_eq_zero.mp hproj
  have hNorm : κ*‖w-c‖ ≤ ‖P (I F+A c)‖ := by
    simpa only [w,add_sub_cancel_right,hP,F',map_neg,norm_neg] using hyNorm
  refine ⟨w,C,hw,hConst,hNorm,?_⟩
  intro v C' hv hvEq
  have hCv : P (timeConstant T C') = 0 := by
    change timeConstant T C' - timeConstant T (T⁻¹ • J (timeConstant T C')) = 0
    rw [show J (timeConstant T C') = T • C' from totalTimeIntegral_timeConstant hT.le C',
      smul_smul,inv_mul_cancel₀ hT.ne',one_smul,sub_self]
  have hvP : P (A v)+P (I F) = 0 := by
    rw [← map_add,hvEq,hCv]
  have hvJ : J v = T • w₀ := hv
  let v' : W := ⟨v-c,by
    apply LinearMap.mem_ker.mpr
    change J (v-c) = 0
    rw [map_sub,hvJ,hc,sub_self]⟩
  have hv' : P (A v') = P F' := by
    change P (A (v-c)) = P (-(I F+A c))
    simp only [map_sub,map_neg,map_add]
    rw [add_eq_zero_iff_eq_neg.mp hvP]
    abel
  have hEq : v' = y := hU v' (hP ▸ hv')
  have hSub : v-c = (y : TimeL2 T E) := congrArg Subtype.val hEq
  calc
    v = (v-c)+c := (sub_add_cancel v c).symm
    _ = w := congrArg (fun s : TimeL2 T E => s+c) hSub

end ChaplyginBlowup.Ray
