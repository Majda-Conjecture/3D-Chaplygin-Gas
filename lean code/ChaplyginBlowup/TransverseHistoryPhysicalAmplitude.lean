import ChaplyginBlowup.TransverseForcedHistoryOfPhysicalCoefficients
import ChaplyginBlowup.GramProjectionOrthogonalNormal
import ChaplyginBlowup.Ray
import Mathlib.Tactic.Module

/-! Read the historical frame solution as an actual transverse
amplitude with the original forced ray equation. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 8500000 in
theorem transverseHistory_amplitude_hasDerivWithinAt
    {T : ℝ} (hT : 0 ≤ T)
    (Q Q₁ : ℝ → E →L[ℝ] Space) (A : ℝ → Space →L[ℝ] Space)
    (m : ℝ → Space) (f : Trace T Space) (W : Trace T E) (t : Icc (0:ℝ) T)
    (hQ : HasDerivAt Q (Q₁ t) t)
    (hQ₁ : Q₁ t = (A t).comp (Q t))
    (hm : m t ≠ 0)
    (hRange : Set.range (Q t) = {x : Space | ⟪m t,x⟫ = 0})
    (hf : ⟪m t,f t⟫ = 0)
    (hUnit : IsUnit (gramOperator (Q t)))
    (hW : let N := Ring.inverse (gramOperator (Q t))
      HasDerivWithinAt (traceExtension hT W)
        (N ((Q t).adjoint (f t))-(2:ℝ) • N ((Q t).adjoint (Q₁ t (W t)))) (Icc 0 T) t) :
    let k (s : ℝ) := Q s (traceExtension hT W s)
    ⟪m t,k t⟫ = 0 ∧
      HasDerivWithinAt k (amplitudeRhs (A t) (m t) (k t)+f t) (Icc 0 T) t := by
  intro k
  let u := Q t (W t)
  let M := A t
  let N := Ring.inverse (gramOperator (Q t))
  have ht : traceExtension hT W t = W t := by
    change W (projIcc 0 T hT t) = W t
    rw [projIcc_of_mem hT t.property]
  have hk : k t = u := by change Q t (traceExtension hT W t) = u; rw [ht]
  have hKu : ⟪m t,u⟫ = 0 := by
    have h := show u ∈ Set.range (Q t) from ⟨W t,rfl⟩
    rw [hRange] at h
    exact h
  refine ⟨by rw [hk]; exact hKu,?_⟩
  have hDeriv := hQ.hasDerivWithinAt.clm_apply hW
  change HasDerivWithinAt k
    (Q₁ t (traceExtension hT W t)+Q t (N ((Q t).adjoint (f t))-
      (2:ℝ) • N ((Q t).adjoint (Q₁ t (W t))))) (Icc 0 T) t at hDeriv
  simp only [ht,hQ₁,comp_apply] at hDeriv
  change HasDerivWithinAt k
    (M u+Q t (N ((Q t).adjoint (f t))-(2:ℝ) • N ((Q t).adjoint (M u)))) (Icc 0 T) t at hDeriv
  have hGram : Q t (N ((Q t).adjoint (f t))-(2:ℝ) • N ((Q t).adjoint (M u))) =
      gramProjection (Q t) (f t-(2:ℝ) • M u) := by
    simp only [gramProjection_apply,map_sub,map_smul,N]
  rw [hGram,gramProjection_eq_sub_normal (Q t) hUnit (m t) hm hRange] at hDeriv
  have hCoeff : ⟪m t,f t-(2:ℝ) • M u⟫/‖m t‖^2 =
      -(2*⟪m t,M u⟫/‖m t‖^2) := by
    rw [inner_sub_right,real_inner_smul_right,hf,zero_sub,neg_div]
  rw [hCoeff] at hDeriv
  rw [hk]
  apply hDeriv.congr_deriv
  dsimp only [amplitudeRhs,M]
  module

end ChaplyginBlowup.Ray
