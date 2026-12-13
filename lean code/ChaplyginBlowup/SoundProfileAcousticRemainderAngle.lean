import ChaplyginBlowup.SoundLongitudinalProfile
import ChaplyginBlowup.SoundProfileExpansion
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The actual longitudinal equation retains the periodic zero-average
remainder, and the same exterior vanishing, on the closed cylinder. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

theorem closedAcousticRemainder_angle_and_support_of_equation {T p : ℝ}
    (c : SpaceTime → ℝ) (m Y : SpaceTime → Space) (K : Set Space) (P R : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ P Ω → (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p) →
    (∀ w ∈ Ω, Y w.1 ∉ K → P w = 0) →
    (∀ z ∈ S, ∀ θ, (-c z) • soundExchange (m z) (deriv (fun β => P (z,β)) θ)+R (z,θ) = 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) ∧
    ∀ w ∈ Ω, Y w.1 ∉ K → R w = 0 := by
  intro S Ω hP hPeriodic hOff hEq
  have hRead (z : SpaceTime) (hz : z ∈ S) (θ : ℝ) :
      R (z,θ) = c z • soundExchange (m z) (deriv (fun β => P (z,β)) θ) := by
    have h := congrArg (fun w : SoundState => c z • soundExchange (m z) (deriv (fun β => P (z,β)) θ)+w)
      (hEq z hz θ)
    simpa only [← add_assoc,neg_smul,add_neg_cancel,zero_add,add_zero] using h
  refine ⟨?_,?_⟩
  · intro z hz
    let f (θ : ℝ) := P (z,θ)
    have hSmooth : ContDiff ℝ ∞ f := contDiffOn_univ.mp (hP.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun θ _ => ⟨hz,mem_univ θ⟩))
    let L : SoundState →L[ℝ] SoundState := c z •
      (((toSpanSingleton ℝ (m z)).comp (snd ℝ Space ℝ)).prod ((innerSL ℝ (m z)).comp (fst ℝ Space ℝ)))
    have hR : (fun θ => R (z,θ)) = L ∘ deriv f := funext (hRead z hz)
    have hShift : (fun θ => f (θ+p)) = f := funext (hPeriodic z hz)
    have hDerivPeriod : Function.Periodic (deriv f) p := by
      intro θ
      rw [← deriv_comp_add_const, hShift]
    have hInt : (∫ s in (0:ℝ)..p, deriv f s) = 0 := by
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hSmooth.differentiable (by simp) x)
        ((hSmooth.continuous_deriv (by simp)).intervalIntegrable _ _)]
      have he : f p = f 0 := by simpa only [zero_add] using hPeriodic z hz 0
      rw [he,sub_self]
    rw [hR]
    refine ⟨hDerivPeriod.comp L,?_⟩
    unfold averageOf
    rw [show (∫ s in (0:ℝ)..p, (L ∘ deriv f) s) = L (∫ s in (0:ℝ)..p, deriv f s) from
      L.intervalIntegral_comp_comm ((hSmooth.continuous_deriv (by simp)).intervalIntegrable _ _),hInt,map_zero,smul_zero]
  · rintro ⟨z,θ⟩ hz hy
    have he : (fun β => P (z,β)) = fun _ => 0 :=
      funext fun β => hOff (z,β) ⟨hz.1,mem_univ _⟩ hy
    rw [hRead z hz.1 θ,he,deriv_const]
    simp [soundExchange]

end ChaplyginBlowup.Acoustic
