import ChaplyginBlowup.AcousticWeakTensorTesting
import ChaplyginBlowup.SchwartzSpatialTests
import ChaplyginBlowup.SpatialGradientAssembly
import ChaplyginBlowup.TimeWeakCauchyTrace

/-! The weak time identity may use a full Schwartz spatial test before
the Bessel operator is moved from the unknown to that test. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal Distributions SchwartzMap LineDeriv RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

def schwartzGradientL2 (ψ : 𝓢(Space,ℝ)) : HilbertSpatialL2 Space :=
  ∑ i : Fin 3, spatialAxisInsert i ((∂_{axis i} ψ).toLp 2 volume)

set_option maxHeartbeats 8200000 in
theorem WeakBalanceOn.integrated_schwartz_test {T : ℝ}
    {u b : SpaceTime → ℝ} {V : SpaceTime → Space} (h : WeakBalanceOn (Ioo 0 T) u V b)
    (U B : TimeL2 T ScalarL2) (A : TimeL2 T (HilbertSpatialL2 Space))
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] U t)
    (hV : ∀ᵐ t ∂timeMeasure T, (fun x => V (t,x)) =ᵐ[volume] A t)
    (hB : ∀ᵐ t ∂timeMeasure T, (fun x => b (t,x)) =ᵐ[volume] B t)
    (χ : 𝓓(timeInterior T, ℝ)) (ψ : 𝓢(Space,ℝ)) :
    let τ := timeMeasure T
    let F := (∫ t, deriv (χ : ℝ → ℝ) t • U t ∂τ)+(∫ t, χ t • B t ∂τ)
    let W := ∫ t, χ t • A t ∂τ
    ⟪F,ψ.toLp 2 volume⟫-⟪W,schwartzGradientL2 ψ⟫ = 0 := by
  intro τ F W
  have hApprox := exists_compact_spatialTests_tendsto_schwartz ψ
  rcases hApprox with ⟨φ,hY,hDeriv⟩
  have hd : ContinuousOn (deriv (χ : ℝ → ℝ)) (Icc 0 T) :=
    ((χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one).continuousOn
  have hc : ContinuousOn (χ : ℝ → ℝ) (Icc 0 T) := χ.contDiff.continuous.continuousOn
  have hG : Tendsto (fun n => testGradient volume (φ n)) atTop (𝓝 (schwartzGradientL2 ψ)) := by
    have hEach (i : Fin 3) :
        Tendsto (fun n => spatialAxisInsert i (spatialTestL2 (coordinateTest (φ n) i))) atTop
          (𝓝 (spatialAxisInsert i ((∂_{axis i} ψ).toLp 2 volume))) := by
      have hd := (spatialAxisInsert i).continuous.tendsto ((∂_{axis i} ψ).toLp 2 volume)
      simpa only [Function.comp_def,spatialTest_lineDeriv_axis_eq] using hd.comp (hDeriv (axis i))
    simp only [testGradient_eq_sum_spatialAxis]
    exact tendsto_finsetSum Finset.univ fun i _ => hEach i
  have hL (n : ℕ) : ⟪F,spatialTestL2 (φ n)⟫-⟪W,testGradient volume (φ n)⟫ = 0 := by
    have he := h.tensor_test U B A hU hV hB χ (φ n)
    have hInt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (w : TimeL2 T E) (p : E) {a : ℝ → ℝ} (ha : Continuous a) (hK : HasCompactSupport a) :
        Integrable (fun t => a t*⟪w t,p⟫) τ := by
      let _ : IsFiniteMeasure τ := ⟨by simp [τ,timeMeasure,Real.volume_Ioc]⟩
      let l : E →L[ℝ] ℝ := (innerSL ℝ (E := E)).flip p
      have hw : Integrable (w : ℝ → E) τ := (Lp.memLp w).integrable (by norm_num)
      have hI : Integrable (fun t => a t • w t) τ :=
        hw.smul_of_top_right (ha.memLp_of_hasCompactSupport hK)
      refine (l.integrable_comp hI).congr ?_
      filter_upwards with t
      change l (a t • w t) = a t * ⟪w t,p⟫
      rw [map_smul]
      rfl
    have iU := hInt U (spatialTestL2 (φ n))
      (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one χ.hasCompactSupport.deriv
    have iB := hInt B (spatialTestL2 (φ n)) χ.contDiff.continuous χ.hasCompactSupport
    have iA := hInt A (testGradient volume (φ n)) χ.contDiff.continuous χ.hasCompactSupport
    let a (t : ℝ) : ℝ := deriv (χ : ℝ → ℝ) t*⟪U t,spatialTestL2 (φ n)⟫
    let b (t : ℝ) : ℝ := χ t*⟪A t,testGradient volume (φ n)⟫
    let c (t : ℝ) : ℝ := χ t*⟪B t,spatialTestL2 (φ n)⟫
    have hSplit : (∫ t, a t-b t+c t ∂τ) =
        (∫ t, a t ∂τ)-(∫ t, b t ∂τ)+(∫ t, c t ∂τ) :=
      (integral_add (iU.sub iA) iB).trans
        (congrArg (fun r : ℝ => r+(∫ t, c t ∂τ)) (integral_sub iU iA))
    change (∫ t, a t-b t+c t ∂τ) = 0 at he
    rw [hSplit] at he
    dsimp only [F,W]
    rw [inner_add_left,timeIntegral_smul_inner U hd,timeIntegral_smul_inner B hc,timeIntegral_smul_inner A hc]
    change (∫ t, a t ∂τ)+(∫ t, c t ∂τ)-(∫ t, b t ∂τ) = 0
    linarith only [he]
  have hLim : Tendsto (fun n => ⟪F,spatialTestL2 (φ n)⟫-⟪W,testGradient volume (φ n)⟫) atTop
      (𝓝 (⟪F,ψ.toLp 2 volume⟫-⟪W,schwartzGradientL2 ψ⟫)) :=
    (tendsto_const_nhds.inner hY).sub (tendsto_const_nhds.inner hG)
  have hZero : Tendsto (fun n => ⟪F,spatialTestL2 (φ n)⟫-⟪W,testGradient volume (φ n)⟫) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hL n).symm)
  exact tendsto_nhds_unique hLim hZero

end ChaplyginBlowup.Acoustic
