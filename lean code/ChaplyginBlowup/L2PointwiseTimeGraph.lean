import ChaplyginBlowup.TimeBochnerWeakDerivative
import ChaplyginBlowup.LagrangianPiolaWeakForm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth-in-time representatives give their actual iterated time graph. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions Interval ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

open ChaplyginBlowup.Acoustic (SpaceTime integrable_inner_of_memLp)

private theorem memLp_timeTensor {T : ℝ} {b : ℝ → ℝ} (hb : MemLp b 2 (timeMeasure T)) (e : SpatialL2) :
    MemLp (fun z : SpaceTime => b z.1 • e z.2) 2 ((timeMeasure T).prod (volume : Measure Space)) := by
  let m := timeMeasure T
  let ν : Measure Space := volume
  have he := Lp.memLp e
  have hS : AEStronglyMeasurable (fun z : SpaceTime => b z.1 • e z.2) (m.prod ν) :=
    hb.1.comp_fst.smul he.1.comp_snd
  apply (memLp_two_iff_integrable_sq_norm hS).mpr
  let u (t : ℝ) := ‖b t‖ ^ 2
  let v (a : Space) := ‖e a‖ ^ 2
  have hIu : Integrable u m := (memLp_two_iff_integrable_sq_norm hb.1).mp hb
  have hIv : Integrable v ν := (memLp_two_iff_integrable_sq_norm he.1).mp he
  have hEq : (fun z : SpaceTime => ‖b z.1 • e z.2‖ ^ 2) =
      fun z => u z.1 * v z.2 := by funext z; simp only [norm_smul, mul_pow, u, v]
  rw [hEq]
  refine (integrable_prod_iff (hIu.1.comp_fst.mul hIv.1.comp_snd)).mpr ⟨?_,?_⟩
  · exact Eventually.of_forall fun t => hIv.const_mul (u t)
  · apply (hIu.mul_const (∫ a, v a ∂ν)).congr
    filter_upwards with t
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    exact (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm

set_option maxHeartbeats 2650000 in
/-- Pointwise time derivatives in the true (L²) slab induce the corresponding
derivative of its Bochner time slices. -/
theorem exists_l2Slice_H1_of_pointwise_time_derivative {T : ℝ} (hT : 0 < T) {g G : SpaceTime → Space}
    (hg : MemLp g 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hG : MemLp G 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hgc : ∀ a : Space, ContinuousOn (fun t => g (t,a)) (Icc 0 T))
    (hGc : ∀ a : Space, ContinuousOn (fun t => G (t,a)) (Icc 0 T))
    (hDer : ∀ a : Space, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => g (s,a)) (G (t,a)) t) :
    ∃ w : H1 (E := SpatialL2) T,
      ((w : Graph T SpatialL2).fst : ℝ → SpatialL2) =ᵐ[timeMeasure T] l2Slice volume g ∧
      ((w : Graph T SpatialL2).snd : ℝ → SpatialL2) =ᵐ[timeMeasure T] l2Slice volume G := by
  have hh := l2Slice_mem_H1_of_tensor_test hT hg hG (by
    intro φ e _
    let φ' := deriv (φ : ℝ → ℝ)
    let m := timeMeasure T
    let ν : Measure Space := volume
    have hCont := (φ.contDiff.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).continuous_deriv_one
    have hp : MemLp (φ : ℝ → ℝ) 2 m := φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have hp' : MemLp φ' 2 m := hCont.memLp_of_hasCompactSupport φ.hasCompactSupport.deriv
    let F₁ (z : SpaceTime) := φ' z.1 * ⟪g z, e z.2⟫
    let F₂ (z : SpaceTime) := φ z.1 * ⟪G z, e z.2⟫
    have h₁ : Integrable F₁ (m.prod ν) :=
      (integrable_inner_of_memLp hg (memLp_timeTensor hp' e)).congr
        (Eventually.of_forall fun z => real_inner_smul_right _ _ _)
    have h₂ : Integrable F₂ (m.prod ν) :=
      (integrable_inner_of_memLp hG (memLp_timeTensor hp e)).congr
        (Eventually.of_forall fun z => real_inner_smul_right _ _ _)
    refine ⟨h₁, h₂, ?_⟩
    change (∫ z, F₁ z ∂m.prod ν) + (∫ z, F₂ z ∂m.prod ν) = 0
    rw [← integral_add h₁ h₂, integral_prod_symm (fun z => F₁ z + F₂ z) (h₁.add h₂)]
    have hInt (a : Space) : (∫ t, F₁ (t,a) + F₂ (t,a) ∂m) = 0 := by
      let k (t : ℝ) := φ t * ⟪g (t,a), e a⟫
      have hIg : ContinuousOn (fun t => ⟪g (t,a), e a⟫) (Icc 0 T) :=
        (hgc a).inner continuousOn_const
      have hIG : ContinuousOn (fun t => ⟪G (t,a), e a⟫) (Icc 0 T) :=
        (hGc a).inner continuousOn_const
      have hk : ContinuousOn k (Icc 0 T) :=
        φ.contDiff.continuous.continuousOn.mul hIg
      have hkp : ContinuousOn (fun t => F₁ (t,a) + F₂ (t,a)) (Icc 0 T) :=
        (hCont.continuousOn.mul hIg).add (φ.contDiff.continuous.continuousOn.mul hIG)
      have hk' (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt k (F₁ (t,a) + F₂ (t,a)) t := by
        have he : HasDerivAt (fun s => ⟪g (s,a), e a⟫) ⟪G (t,a), e a⟫ t := by
          simpa only [inner_zero_right, zero_add] using
            HasDerivAt.inner ℝ (hDer a t ht) (hasDerivAt_const t (e a))
        exact ((φ.contDiff.differentiable (by simp)) t).hasDerivAt.mul he
      change (∫ t in Ioc 0 T, F₁ (t,a) + F₂ (t,a)) = 0
      rw [← intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hk hk'
          (hkp.intervalIntegrable_of_Icc hT.le)]
      obtain ⟨a₀,b₀,ha,_,hb,hZero⟩ := testPath_interior_support hT φ
      simp only [k, hZero 0 (Or.inl ha.le), hZero T (Or.inr hb.le), zero_mul, sub_self]
    rw [integral_congr_ae (Eventually.of_forall hInt), integral_zero])
  obtain ⟨u,v,hu,hv,hh⟩ := hh
  exact ⟨⟨WithLp.toLp 2 (u,v), hh⟩, hu, hv⟩

end ChaplyginBlowup.TimeSobolev
