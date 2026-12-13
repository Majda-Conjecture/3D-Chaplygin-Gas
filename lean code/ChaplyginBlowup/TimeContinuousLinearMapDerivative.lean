import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-! Postcomposition by a fixed continuous linear map preserves a real
time derivative, with the original topological vector space structures. -/

open Set Filter Asymptotics ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup.TimeSobolev

theorem hasDerivWithinAt_clm_postcomp {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F]
    (M : E →L[𝕜] F) {u : 𝕜 → E} {a : E} {S : Set 𝕜} {t : 𝕜}
    (h : HasDerivWithinAt u a S t) : HasDerivWithinAt (M ∘ u) (M a) S t := by
  let R (s : 𝕜) := u s-u t-(s-t) • a
  have hR : R =o[𝕜; 𝓝[S] t] (fun s => s-t) := by
    simpa only [R,toSpanSingleton_apply] using h.hasFDerivWithinAt.isLittleOTVS
  apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
  apply HasFDerivWithinAt.of_isLittleOTVS
  have he : (fun s => (M ∘ u) s-(M ∘ u) t-toSpanSingleton 𝕜 (M a) (s-t)) = M ∘ R := by
    funext s
    simp only [Function.comp_apply,toSpanSingleton_apply,R,map_sub,map_smul,sub_smul]
  rw [he]
  exact (M.isBigOTVS_comp (f := R)).trans_isLittleOTVS hR

theorem hasDerivWithinAt_const_add_tvs {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    {u : 𝕜 → E} {a : E} {S : Set 𝕜} {t : 𝕜} (h : HasDerivWithinAt u a S t) (b : E) :
    HasDerivWithinAt (fun s => b+u s) a S t := by
  apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
  apply HasFDerivWithinAt.of_isLittleOTVS
  exact h.hasFDerivWithinAt.isLittleOTVS.congr_left (fun _ => by rw [add_sub_add_left_eq_sub])

/-- A bounded linear postcomposition stated through its evaluation.
This also applies when the function was bundled through a different
topological module instance. -/
theorem hasDerivWithinAt_postcomp_of_linear_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E → F) (hSub : ∀ x y, M (x-y) = M x-M y)
    (hSmul : ∀ (c : ℝ) x, M (c • x) = c • M x)
    {K : ℝ} (hM : ∀ x, ‖M x‖ ≤ K*‖x‖)
    {u : ℝ → E} {a : E} {S : Set ℝ} {t : ℝ} (h : HasDerivWithinAt u a S t) :
    HasDerivWithinAt (fun s => M (u s)) (M a) S t := by
  let R (s : ℝ) := u s-u t-(s-t) • a
  have hR : R =o[𝓝[S] t] (fun s => s-t) := by
    simpa only [R,toSpanSingleton_apply] using h.hasFDerivWithinAt.isLittleO
  have hMR : (fun s => M (R s)) =O[𝓝[S] t] R :=
    IsBigO.of_bound K (Eventually.of_forall fun s => hM (R s))
  apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
  rw [hasFDerivWithinAt_iff_isLittleO]
  have he : (fun s => M (u s)-M (u t)-toSpanSingleton ℝ (M a) (s-t)) =
      (fun s => M (R s)) := by
    funext s
    simp only [R,hSub,hSmul,toSpanSingleton_apply]
  rw [he]
  exact hMR.trans_isLittleO hR

end ChaplyginBlowup.TimeSobolev
