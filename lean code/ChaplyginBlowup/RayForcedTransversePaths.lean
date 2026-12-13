import ChaplyginBlowup.RayAmplitudeCoefficientPaths
import ChaplyginBlowup.LinearPathParameters
import ChaplyginBlowup.SoundProfileMean

/-! The transverse part of a higher profile is the zero-data solution
along the same ray. Its angle periodicity, zero mean and orthogonality
hold in the full continuous time path. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev EulerContinuousTimeIntegral Angle

set_option maxHeartbeats 11700000 in
theorem exists_forcedTransverse_paths {T p : ℝ} (hT : 0 ≤ T)
    {M : Space → Trace T (Space →L[ℝ] Space)} {m : Space → Trace T Space}
    (hM : ContDiff ℝ ∞ M) (hm : ContDiff ℝ ∞ m)
    (hn : ∀ a t, m a t ≠ 0)
    (hmd : ∀ a (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (m a))
      (-((M a t).adjoint (m a t))) (Icc 0 T) t)
    (F : Space × ℝ → Trace T Space) (hF : ContDiff ℝ ∞ F)
    (hPeriod : ∀ a, Function.Periodic (fun θ => F (a,θ)) p)
    (hMean : ∀ a, averageOf p (fun θ => F (a,θ)) = 0)
    (hOrth : ∀ a θ (t : Icc (0:ℝ) T), ⟪m a t,F (a,θ) t⟫_ℝ = 0) :
    ∃ U : Space × ℝ → Trace T Space, ContDiff ℝ ∞ U ∧
      (∀ a, Function.Periodic (fun θ => U (a,θ)) p) ∧
      (∀ a, averageOf p (fun θ => U (a,θ)) = 0) ∧
      (∀ z, U z (leftEndpoint hT) = 0) ∧ (∀ z, F z = 0 → U z = 0) ∧
      ∀ a θ (t : Icc (0:ℝ) T), ⟪m a t,U (a,θ) t⟫_ℝ = 0 ∧
        HasDerivWithinAt (traceExtension hT (U (a,θ)))
          (amplitudeRhs (M a t) (m a t) (U (a,θ) t)+F (a,θ) t) (Icc 0 T) t := by
  obtain ⟨B,hB,hBrep⟩ := exists_amplitudeCoefficient_paths hM hm hn
  let L (a : Space) := (pathVolterra hT (B a)).inverse.comp (integral T hT)
  let U (q : Space × ℝ) := linearPathSolution hT (B q.1) (F q) 0
  have hU : ContDiff ℝ ∞ U :=
    contDiffOn_univ.mp (linearPathSolution_contDiffOn hT
      (hB.comp contDiff_fst).contDiffOn hF.contDiffOn contDiffOn_const)
  have hEq (a : Space) (θ : ℝ) : U (a,θ) = L a (F (a,θ)) := by
    change (pathVolterra hT (B a)).inverse
      ((const ℝ (Icc (0:ℝ) T)) (0:Space)+integral T hT (F (a,θ))) = _
    rw [map_zero,zero_add]
    rfl
  have h₀ (q : Space × ℝ) : U q (leftEndpoint hT) = 0 :=
    linearPathSolution_initial hT (B q.1) (F q) 0
  have hDer (a : Space) (θ : ℝ) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT (U (a,θ)))
        (amplitudeRhs (M a t) (m a t) (U (a,θ) t)+F (a,θ) t) (Icc 0 T) t := by
    have h := linearPathSolution_hasDerivWithinAt hT (B a) (F (a,θ)) 0 t
    change HasDerivWithinAt (traceExtension hT (U (a,θ)))
      (B a t (U (a,θ) t)+F (a,θ) t) (Icc 0 T) t at h
    simpa only [hBrep] using h
  refine ⟨U,hU,?_,?_,h₀,?_,?_⟩
  · intro a θ
    change U (a,θ+p) = U (a,θ)
    exact (hEq a (θ+p)).trans ((congrArg (L a) (hPeriod a θ)).trans (hEq a θ).symm)
  · intro a
    simp_rw [hEq]
    have hC : Continuous (fun θ => F (a,θ)) :=
      hF.continuous.comp (continuous_const.prodMk continuous_id)
    have hMap : averageOf p (fun θ => L a (F (a,θ))) = L a (averageOf p (fun θ => F (a,θ))) := by
      unfold averageOf
      rw [(L a).intervalIntegral_comp_comm (hC.intervalIntegrable 0 p),map_smul]
    rw [hMap,hMean,map_zero]
  · rintro ⟨a,θ⟩ h
    rw [hEq,h,map_zero]
  · intro a θ t
    refine ⟨?_,hDer a θ t⟩
    let I := Icc (0:ℝ) T
    let b (s : ℝ) := ⟪traceExtension hT (m a) s,traceExtension hT (U (a,θ)) s⟫_ℝ
    have hD (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt b 0 I s := by
      let tₛ : I := ⟨s,hs⟩
      have hh := (hmd a tₛ).inner ℝ (hDer a θ tₛ)
      refine hh.congr_deriv ?_
      have htₛ : projIcc 0 T hT (tₛ : ℝ) = tₛ := projIcc_of_mem hT hs
      simp only [traceExtension,htₛ,inner_add_right,hOrth,add_zero]
      exact inner_rate _ _ _ (hn a tₛ)
    have h := constant_of_has_deriv_right_zero (fun s hs => (hD s hs).continuousWithinAt)
      (fun s hs => (hD s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) _ t.property
    have hE : projIcc 0 T hT (0:ℝ) = leftEndpoint hT := projIcc_of_mem hT ⟨le_rfl,hT⟩
    simpa only [b,traceExtension,projIcc_of_mem hT t.property,Subtype.coe_eta,hE,h₀,inner_zero_right] using h

end ChaplyginBlowup.Ray
