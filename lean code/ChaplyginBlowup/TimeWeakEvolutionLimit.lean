import ChaplyginBlowup.TimeHilbertContinuous
import ChaplyginBlowup.HilbertWeakCluster
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The bounded approximations give a weak Cauchy equation with the original initial term. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem continuousOn_adjoint_path {T : ℝ} {R : ℝ → H →L[ℝ] H} {φ : ℝ → H}
    (hR : ContinuousOn R (Icc 0 T)) (hφ : ContinuousOn φ (Icc 0 T)) :
    ContinuousOn (fun t => (R t).adjoint (φ t)) (Icc 0 T) :=
  ((adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous.comp_continuousOn hR).clm_apply hφ

set_option maxHeartbeats 1800000 in
theorem regularisedEvolution_test_identity {T : ℝ} (hT : 0 ≤ T)
    {u F : ℝ → H} {R : ℝ → H →L[ℝ] H}
    (hR : ContinuousOn R (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (R t (u t) + F t) t)
    {φ φ' : ℝ → H} (hφ : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Icc 0 T)) (hφT : φ T = 0) :
    (∫ t, ⟪u t,φ' t⟫ ∂timeMeasure T) +
    (∫ t, ⟪u t,(R t).adjoint (φ t)⟫ ∂timeMeasure T) +
    (∫ t, ⟪F t,φ t⟫ ∂timeMeasure T) + ⟪u 0,φ 0⟫ = 0 := by
  let a (t : ℝ) := ⟪u t,φ' t⟫
  let b (t : ℝ) := ⟪u t,(R t).adjoint (φ t)⟫
  let c (t : ℝ) := ⟪F t,φ t⟫
  have huC : ContinuousOn u (Icc 0 T) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hφC : ContinuousOn φ (Icc 0 T) :=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have ha : ContinuousOn a (Icc 0 T) := huC.inner hφ'
  have hb : ContinuousOn b (Icc 0 T) := huC.inner (continuousOn_adjoint_path hR hφC)
  have hc : ContinuousOn c (Icc 0 T) := hF.inner hφC
  have hD (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun t => ⟪u t,φ t⟫) (a t + b t + c t) t := by
    rw [uIcc_of_le hT] at ht
    simpa only [a,b,c,inner_add_left,adjoint_inner_right,add_assoc] using
      (hu t ht).inner ℝ (hφ t ht)
  have hs : uIcc 0 T ⊆ Icc 0 T := by rw [uIcc_of_le hT]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((((ha.add hb).add hc).mono hs).intervalIntegrable)
  rw [hφT,inner_zero_right,zero_sub,intervalIntegral.integral_of_le hT] at hI
  have integrable (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 T)) :
      Integrable g (timeMeasure T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hg.mono hs).intervalIntegrable
  have hSplit :
      (∫ t, a t + b t + c t ∂timeMeasure T) =
        (∫ t, a t ∂timeMeasure T) + (∫ t, b t ∂timeMeasure T) + (∫ t, c t ∂timeMeasure T) := by
    calc
      _ = (∫ t, (a+b) t ∂timeMeasure T) + ∫ t, c t ∂timeMeasure T :=
        integral_add ((integrable a ha).add (integrable b hb)) (integrable c hc)
      _ = _ := congrArg (· + ∫ t, c t ∂timeMeasure T)
        (integral_add (integrable a ha) (integrable b hb))
  change (∫ t, (a t + b t) + c t ∂timeMeasure T) = _ at hI
  rw [hSplit] at hI
  change (∫ t, a t ∂timeMeasure T) + (∫ t, b t ∂timeMeasure T) +
    (∫ t, c t ∂timeMeasure T) + ⟪u 0,φ 0⟫ = 0
  linarith only [hI]

set_option maxHeartbeats 2400000 in
/-- A single Hilbert-space weak limit obeys the approximate equations for
all spatial tests whose adjoints converge strongly in time L². -/
theorem exists_timeWeakEvolutionLimit {T : ℝ} (hT : 0 ≤ T)
    {u F : ℕ → ℝ → H} {R : ℕ → ℝ → H →L[ℝ] H}
    (hR : ∀ n, ContinuousOn (R n) (Icc 0 T)) (hF : ∀ n, ContinuousOn (F n) (Icc 0 T))
    (hu : ∀ n t, t ∈ Icc 0 T → HasDerivAt (u n) (R n t (u n t) + F n t) t)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ n t, t ∈ Icc 0 T → ‖u n t‖ ≤ C)
    {x : H} (h₀ : Tendsto (fun n => u n 0) atTop (𝓝 x))
    (f : TimeL2 T H) (hSource : Tendsto (fun n => continuousTimeL2 (hF n)) atTop (𝓝 f)) :
    ∃ (y : TimeL2 T H) (l : Filter ℕ), l.NeBot ∧ l ≤ atTop ∧
      ‖y‖ ≤ (measureUnivNNReal (timeMeasure T) : ℝ) ^ (1 / 2 : ℝ) * C ∧
      (∀ a : TimeL2 T H, Tendsto
        (fun n => ⟪continuousTimeL2 (f := u n)
          (fun t ht => (hu n t ht).continuousAt.continuousWithinAt),a⟫) l (𝓝 ⟪y,a⟫)) ∧
      ∀ (φ φ' : ℝ → H) (hφ : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t)
        (hφ' : ContinuousOn φ' (Icc 0 T)), φ T = 0 →
        ∀ a : TimeL2 T H,
          (Tendsto (fun n => continuousTimeL2 (f := fun t => (R n t).adjoint (φ t))
            (continuousOn_adjoint_path (hR n) (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)))
            atTop (𝓝 a)) →
          ⟪y,continuousTimeL2 hφ'⟫ + ⟪y,a⟫ +
          ⟪f,continuousTimeL2 (f := φ) (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)⟫ +
          ⟪x,φ 0⟫ = 0 := by
  have huc (n : ℕ) : ContinuousOn (u n) (Icc 0 T) :=
    fun t ht => (hu n t ht).continuousAt.continuousWithinAt
  let v (n : ℕ) := continuousTimeL2 (huc n)
  have hNorm (n : ℕ) : ‖v n‖ ≤ (measureUnivNNReal (timeMeasure T) : ℝ) ^ (1 / 2 : ℝ) * C :=
    continuousTimeL2_norm_le (huc n) hC (hBound n)
  obtain ⟨l,y,hl,hle,hy,hw⟩ := exists_hilbertWeakCluster v hNorm
  let _ := hl
  refine ⟨y,l,hl,hle,hy,hw,?_⟩
  intro φ φ' hφ hφ' hφT a hAdj
  have hφC : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  let φ₀ := continuousTimeL2 hφC
  let φ₁ := continuousTimeL2 hφ'
  let b (n : ℕ) := continuousTimeL2 (continuousOn_adjoint_path (hR n) hφC)
  let Fₙ (n : ℕ) := continuousTimeL2 (hF n)
  have hA := tendsto_inner_of_weak_strong hNorm hw (hAdj.mono_left hle)
  have hS := ((continuous_id.inner continuous_const).tendsto f |>.comp (hSource.mono_left hle)
    : Tendsto (fun n => ⟪Fₙ n,φ₀⟫) l (𝓝 ⟪f,φ₀⟫))
  have hX : Tendsto (fun n => ⟪u n 0,φ 0⟫) l (𝓝 ⟪x,φ 0⟫) :=
    ((continuous_id.inner continuous_const).tendsto x).comp (h₀.mono_left hle)
  have hLim : Tendsto (fun n => ⟪v n,φ₁⟫ + ⟪v n,b n⟫ + ⟪Fₙ n,φ₀⟫ + ⟪u n 0,φ 0⟫)
      l (𝓝 (⟪y,φ₁⟫ + ⟪y,a⟫ + ⟪f,φ₀⟫ + ⟪x,φ 0⟫)) :=
    (((hw φ₁).add hA).add hS).add hX
  have hZero (n : ℕ) : ⟪v n,φ₁⟫ + ⟪v n,b n⟫ + ⟪Fₙ n,φ₀⟫ + ⟪u n 0,φ 0⟫ = 0 := by
    simpa only [v,φ₁,b,Fₙ,φ₀,continuousTimeL2_inner] using
      regularisedEvolution_test_identity hT (hR n) (hF n) (hu n) hφ hφ' hφT
  exact tendsto_nhds_unique hLim
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' (Eventually.of_forall fun n => (hZero n).symm))

end ChaplyginBlowup.TimeSobolev
