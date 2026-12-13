import ChaplyginBlowup.TimeWeakEvolutionLimit

/-! The weak Cauchy identity along a prescribed common filter, with a
source that converges weakly in time L². -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 2600000 in
theorem regularisedEvolution_test_identity_timeL2 {T : ℝ} (hT : 0 ≤ T)
    {u g : ℝ → H} {R : ℝ → H →L[ℝ] H}
    (huC : ContinuousOn u (Icc 0 T)) (hR : ContinuousOn R (Icc 0 T))
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (R t (u t) + g t) t)
    (f : TimeL2 T H) (hf : (f : ℝ → H) =ᵐ[timeMeasure T] g)
    {φ φ' : ℝ → H} (hφ : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Icc 0 T)) (hφT : φ T = 0) :
    ⟪continuousTimeL2 huC,continuousTimeL2 hφ'⟫ +
    ⟪continuousTimeL2 huC,continuousTimeL2 (continuousOn_adjoint_path hR
      (fun t ht => (hφ t ht).continuousAt.continuousWithinAt))⟫ +
    ⟪f,continuousTimeL2 (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)⟫ + ⟪u 0,φ 0⟫ = 0 := by
  let a (t : ℝ) := ⟪u t,φ' t⟫
  let b (t : ℝ) := ⟪u t,(R t).adjoint (φ t)⟫
  let c (t : ℝ) := ⟪g t,φ t⟫
  have hφC : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hAdj := continuousOn_adjoint_path hR hφC
  have hs : uIcc 0 T ⊆ Icc 0 T := by rw [uIcc_of_le hT]
  have hInt (v : ℝ → ℝ) (hv : ContinuousOn v (Icc 0 T)) : Integrable v (timeMeasure T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hv.mono hs).intervalIntegrable
  have ha : Integrable a (timeMeasure T) := hInt a (huC.inner hφ')
  have hb : Integrable b (timeMeasure T) := hInt b (huC.inner hAdj)
  have hRep : (fun t => ⟪f t,continuousTimeL2 hφC t⟫) =ᵐ[timeMeasure T] c := by
    filter_upwards [hf,continuousTimeL2_ae hφC] with t hg hφ
    simp only [c,hg,hφ]
  have hc : Integrable c (timeMeasure T) := (L2.integrable_inner (𝕜 := ℝ) f _).congr hRep
  have hD (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun t => ⟪u t,φ t⟫) (a t+b t+c t) t := by
    simpa only [a,b,c,inner_add_left,adjoint_inner_right,add_assoc] using
      (hu t (hs ht)).inner ℝ (hφ t (hs ht))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((ha.add hb).add hc))
  rw [hφT,inner_zero_right,zero_sub,intervalIntegral.integral_of_le hT] at h
  change (∫ t, (a+b) t+c t ∂timeMeasure T) = _ at h
  rw [integral_add (ha.add hb) hc] at h
  change (∫ t, a t+b t ∂timeMeasure T) + (∫ t, c t ∂timeMeasure T) = _ at h
  rw [integral_add ha hb] at h
  rw [continuousTimeL2_inner huC hφ',continuousTimeL2_inner huC hAdj,L2.inner_def,integral_congr_ae hRep]
  change (∫ t, a t ∂timeMeasure T) + (∫ t, b t ∂timeMeasure T) +
    (∫ t, c t ∂timeMeasure T) + ⟪u 0,φ 0⟫ = 0
  linarith only [h]

/-- Pass the tested equation along the very filter on which the field and
the differentiated source converge. The initial value converges in norm. -/
theorem regularisedEvolution_test_limit_of_weakSource {T : ℝ} (hT : 0 ≤ T)
    {u g : ℕ → ℝ → H} {R : ℕ → ℝ → H →L[ℝ] H}
    (huC : ∀ n, ContinuousOn (u n) (Icc 0 T)) (hR : ∀ n, ContinuousOn (R n) (Icc 0 T))
    (hu : ∀ n t, t ∈ Icc 0 T → HasDerivAt (u n) (R n t (u n t) + g n t) t)
    (F : ℕ → TimeL2 T H) (hF : ∀ n, (F n : ℝ → H) =ᵐ[timeMeasure T] g n)
    {l : Filter ℕ} [l.NeBot] (hle : l ≤ atTop) {y f : TimeL2 T H} {C : ℝ}
    (hB : ∀ n, ‖continuousTimeL2 (huC n)‖ ≤ C)
    (hU : ∀ z : TimeL2 T H, Tendsto (fun n => ⟪continuousTimeL2 (huC n),z⟫) l (𝓝 ⟪y,z⟫))
    (hFW : ∀ z : TimeL2 T H, Tendsto (fun n => ⟪F n,z⟫) l (𝓝 ⟪f,z⟫))
    {x : H} (hx : Tendsto (fun n => u n 0) atTop (𝓝 x))
    {φ φ' : ℝ → H} (hφ : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Icc 0 T)) (hφT : φ T = 0) {a : TimeL2 T H}
    (hAdj : Tendsto (fun n => continuousTimeL2 (continuousOn_adjoint_path (hR n)
      (fun t ht => (hφ t ht).continuousAt.continuousWithinAt))) atTop (𝓝 a)) :
    ⟪y,continuousTimeL2 hφ'⟫ + ⟪y,a⟫ +
      ⟪f,continuousTimeL2 (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)⟫ + ⟪x,φ 0⟫ = 0 := by
  let φ₀ := continuousTimeL2 (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)
  have hA := tendsto_inner_of_weak_strong hB hU (hAdj.mono_left hle)
  have hX : Tendsto (fun n => ⟪u n 0,φ 0⟫) l (𝓝 ⟪x,φ 0⟫) :=
    ((continuous_id.inner continuous_const).tendsto x).comp (hx.mono_left hle)
  have hLim := (((hU (continuousTimeL2 hφ')).add hA).add (hFW φ₀)).add hX
  have hZero (n : ℕ) := regularisedEvolution_test_identity_timeL2 hT (huC n) (hR n) (hu n)
    (F n) (hF n) hφ hφ' hφT
  exact tendsto_nhds_unique hLim
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' (Eventually.of_forall fun n => (hZero n).symm))

end ChaplyginBlowup.TimeSobolev
