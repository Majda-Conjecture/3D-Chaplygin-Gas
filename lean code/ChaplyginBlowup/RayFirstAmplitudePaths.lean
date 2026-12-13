import ChaplyginBlowup.RayAmplitudeCoefficientPaths
import ChaplyginBlowup.LinearPathParameters

/-! Construct the first homogeneous transverse amplitude along every
particle, with the exact prescribed value at time zero. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

set_option maxHeartbeats 10700000 in
theorem exists_firstAmplitude_paths {T : ℝ} (hT : 0 ≤ T)
    {M : Space → Trace T (Space →L[ℝ] Space)} {m : Space → Trace T Space}
    (hM : ContDiff ℝ ∞ M) (hm : ContDiff ℝ ∞ m)
    (hn : ∀ a t, m a t ≠ 0)
    (hmd : ∀ a (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (m a))
      (-((M a t).adjoint (m a t))) (Icc 0 T) t)
    {u₀ : Space → Space} (hu₀ : ContDiff ℝ ∞ u₀)
    (hOrth : ∀ a, ⟪m a (leftEndpoint hT),u₀ a⟫ = 0) :
    ∃ U : Space → Trace T Space,
      ContDiff ℝ ∞ U ∧
      (∀ a, U a (leftEndpoint hT) = u₀ a) ∧
      (∀ a, u₀ a = 0 → U a = 0) ∧
      ∀ a (t : Icc (0:ℝ) T), ⟪m a t,U a t⟫ = 0 ∧
        HasDerivWithinAt (traceExtension hT (U a)) (amplitudeRhs (M a t) (m a t) (U a t))
          (Icc 0 T) t := by
  obtain ⟨B,hB,hBrep⟩ := exists_amplitudeCoefficient_paths hM hm hn
  let U (a : Space) := linearPathSolution hT (B a) 0 (u₀ a)
  have hU : ContDiff ℝ ∞ U := contDiffOn_univ.mp
    (linearPathSolution_contDiffOn hT hB.contDiffOn contDiffOn_const hu₀.contDiffOn)
  have h₀ (a : Space) : U a (leftEndpoint hT) = u₀ a :=
    linearPathSolution_initial hT (B a) 0 (u₀ a)
  have hD (a : Space) (t : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT (U a))
      (amplitudeRhs (M a t) (m a t) (U a t)) (Icc 0 T) t := by
    have h := linearPathSolution_hasDerivWithinAt hT (B a) 0 (u₀ a) t
    change HasDerivWithinAt (traceExtension hT (U a)) (B a t (U a t)+0) (Icc 0 T) t at h
    simpa only [add_zero,hBrep a t] using h
  refine ⟨U,hU,h₀,?_,?_⟩
  · intro a ha
    unfold U linearPathSolution
    rw [ha,map_zero,map_zero,zero_add,map_zero]
  · intro a t
    refine ⟨?_,hD a t⟩
    have hn' (s : ℝ) (hs : s ∈ Icc 0 T) : traceExtension hT (m a) s ≠ 0 := by
      simpa only [traceExtension,projIcc_of_mem hT hs] using hn a ⟨s,hs⟩
    let me := traceExtension hT (m a)
    let Be (s : ℝ) := traceExtension hT (M a) s
    let ue := traceExtension hT (U a)
    have hm' (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivWithinAt me (-((Be s).adjoint (me s))) (Icc 0 T) s := by
      simpa only [me,Be,traceExtension,projIcc_of_mem hT hs] using hmd a ⟨s,hs⟩
    have hu' (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivWithinAt ue (amplitudeRhs (Be s) (me s) (ue s)) (Icc 0 T) s := by
      simpa only [me,Be,ue,traceExtension,projIcc_of_mem hT hs] using hD a ⟨s,hs⟩
    have he := inner_constant Be me ue hn' hm' hu' t.property
    have hzero : projIcc 0 T hT (0:ℝ) = leftEndpoint hT := projIcc_of_mem hT ⟨le_rfl,hT⟩
    simpa only [me,ue,traceExtension,projIcc_of_mem hT t.property,Subtype.coe_eta,
      hzero,h₀ a,hOrth a] using he

end ChaplyginBlowup.Ray
