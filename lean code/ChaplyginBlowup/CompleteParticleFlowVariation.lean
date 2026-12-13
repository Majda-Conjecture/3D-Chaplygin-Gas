import ChaplyginBlowup.SmoothParticleFlowJets
import ChaplyginBlowup.FlowVariationalPartition
import ChaplyginBlowup.MomentumTime

/-! The derivative equation follows the same particle paths, relabeled
through the inverse flow at the starting time. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 9600000 in
theorem completeParticleFlow_variationEquation {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    {V : Space → Space} (hV : ContDiff ℝ ∞ V) {n : ℕ} (hn : 0 < n) :
    let Y (t : ℝ) (x : Space) := traceExtension hT (P (V x)) t
    let v (t : ℝ) : Space → Space := A.field (projIcc 0 T hT t)
    let J (t : ℝ) (x : Space) := iteratedFDeriv ℝ n (Y t) x
    let H (t : ℝ) (x : Space) :=
      ∑ c : OrderedFinpartition n with 2 ≤ c.length,
        c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length (v t) (Y t x))
          (fun i => iteratedFDeriv ℝ (c.partSize i) (Y t) x)
    ∀ t ∈ Icc 0 T, ∀ x : Space,
      HasDerivWithinAt (fun s => J s x)
        ((fderiv ℝ (v t) (Y t x)).compContinuousMultilinearMap (J t x)+H t x)
        (Icc 0 T) t := by
  intro Y v J H
  let Q := P ∘ V
  have hQ : ContDiff ℝ ∞ Q := hP.comp hV
  have hQeq (x : Space) : Q x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) (V x) +
      integral T hT (A.superposition (Q x)) := hEq (V x)
  have hJet := (particlePathSpatialJets_hasDerivWithinAt hT A hQ hV hQeq n).2.2
  intro t ht x
  let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)
  have hYt : ContDiff ℝ ∞ (Y t) := by
    change ContDiff ℝ ∞ (eval ∘ Q)
    exact eval.contDiff.comp hQ
  have hvt : ContDiff ℝ ∞ (v t) := A.smooth (projIcc 0 T hT t)
  have hDiff := hJet t ht x
  change HasDerivWithinAt (fun s => J s x)
    (iteratedFDeriv ℝ n (v t ∘ Y t) x) (Icc 0 T) t at hDiff
  rw [iteratedFDeriv_comp_eq_linear_add_rest hn ((contDiff_infty.mp hYt n).contDiffAt)
    ((contDiff_infty.mp hvt n).contDiffAt)] at hDiff
  exact hDiff

theorem iteratedFDeriv_spaceId_eq_zero {n : ℕ} (hn : 2 ≤ n) (x : Space) :
    iteratedFDeriv ℝ n (id : Space → Space) x = 0 := by
  have hD : fderiv ℝ (id : Space → Space) = fun _ => ContinuousLinearMap.id ℝ Space :=
    funext fun _ => fderiv_id
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = (k+1)+1 := ⟨n-2,by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right,hD,iteratedFDeriv_succ_const]
  simp

theorem completeParticleFlow_highJet_initial {T : ℝ} (hT : 0 ≤ T)
    (s : Icc (0:ℝ) T) {P : Space → Trace T Space} {V : Space → Space}
    (hInv : ∀ x, P (V x) s = x) {n : ℕ} (hn : 2 ≤ n) (x : Space) :
    iteratedFDeriv ℝ n (fun y => traceExtension hT (P (V y)) s) x = 0 := by
  have hY : (fun y => traceExtension hT (P (V y)) s) = id := by
    funext y
    rw [traceExtension,projIcc_of_mem hT s.property]
    exact hInv y
  rw [hY]
  exact iteratedFDeriv_spaceId_eq_zero hn x

set_option maxHeartbeats 8700000 in
/-- Integrate the genuine derivative of the displacement over any two
times. The path representation is the one used in OpenAI's
BaseEulerFlowL2.lean, with the initial label changed to the given time. -/
theorem completeParticleFlow_displacementJet_integral {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (s t : Icc (0:ℝ) T) (hInv : ∀ x, P (V x) s = x) (n : ℕ) :
    let Y (r : ℝ) (x : Space) := traceExtension hT (P (V x)) r
    let b (r : ℝ) := A.field (projIcc 0 T hT r)
    let F (z : SpaceTime) := iteratedFDeriv ℝ n (b z.1 ∘ Y z.1) z.2
    Continuous F ∧ ∀ x,
      iteratedFDeriv ℝ n (fun y => Y t y-y) x =
        ∫ r in (s:ℝ)..(t:ℝ), F (r,x) := by
  intro Y b F
  let Q := P ∘ V
  let I := Icc (0:ℝ) T
  let J (z : SpaceTime) := iteratedFDeriv ℝ n (Y z.1) z.2
  have hQ : ContDiff ℝ ∞ Q := hP.comp hV
  have hQeq (x : Space) : Q x = (ContinuousLinearMap.const ℝ I) (V x) +
      integral T hT (A.superposition (Q x)) := hEq (V x)
  obtain ⟨hJ,hF,hD⟩ := particlePathSpatialJets_hasDerivWithinAt hT A hQ hV hQeq n
  refine ⟨hF,fun x => ?_⟩
  have hI (r : ℝ) (hr : r ∈ Ioo (min (s:ℝ) t) (max (s:ℝ) t)) :
      HasDerivWithinAt (fun u => J (u,x)) (F (r,x)) (Ioi r) r := by
    have hlo := (le_min s.property.1 t.property.1).trans_lt hr.1
    have hhi := hr.2.trans_le (max_le s.property.2 t.property.2)
    change HasDerivWithinAt (fun u => J (u,x)) (F (r,x)) (Ioi r) r
    have h := hD r ⟨hlo.le,hhi.le⟩ x
    exact (h.hasDerivAt (Icc_mem_nhds hlo hhi)).hasDerivWithinAt
  have hJc : Continuous (fun r => J (r,x)) := hJ.comp (continuous_id.prodMk continuous_const)
  have hFc : Continuous (fun r => F (r,x)) := hF.comp (continuous_id.prodMk continuous_const)
  have hFTC := (intervalIntegral.integral_eq_sub_of_hasDeriv_right hJc.continuousOn hI
    (hFc.intervalIntegrable s t)).symm
  have hY : Y s = id := by
    funext y
    change traceExtension hT (P (V y)) (s:ℝ) = y
    rw [traceExtension,projIcc_of_mem hT s.property]
    exact hInv y
  let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)
  have hYt : ContDiff ℝ ∞ (Y t) := by
    change ContDiff ℝ ∞ (eval ∘ Q)
    exact eval.contDiff.comp hQ
  change iteratedFDeriv ℝ n (Y t-id) x = _
  rw [iteratedFDeriv_sub (contDiff_infty.mp hYt n) (contDiff_id : ContDiff ℝ n (id : Space → Space))]
  change J (t,x)-iteratedFDeriv ℝ n id x = _
  simpa only [J,hY] using hFTC

set_option maxHeartbeats 7000000 in
theorem completeParticleFlow_displacement_le_integral_speed {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (s t : Icc (0:ℝ) T) (hInv : ∀ x, P (V x) s = x) (x : Space) :
    ‖traceExtension hT (P (V x)) t-x‖ ≤
      ∫ r in Icc (0:ℝ) T, ‖A.field (projIcc 0 T hT r)‖ := by
  let Y (r : ℝ) (y : Space) := traceExtension hT (P (V y)) r
  let b (r : ℝ) := A.field (projIcc 0 T hT r)
  let F (z : SpaceTime) := iteratedFDeriv ℝ 0 (b z.1 ∘ Y z.1) z.2
  let g (r : ℝ) := ‖b r‖
  obtain ⟨hF,hInt⟩ := completeParticleFlow_displacementJet_integral hT A hP hEq hV s t hInv 0
  have hFc : Continuous (fun r => ‖F (r,x)‖) :=
    (hF.comp (continuous_id.prodMk continuous_const)).norm
  have hg : Continuous g := (A.field.continuous.comp continuous_projIcc).norm
  have hSub : uIoc (s:ℝ) (t:ℝ) ⊆ Icc 0 T :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc s.property t.property)
  calc
    _ = ‖iteratedFDeriv ℝ 0 (fun y => Y t y-y) x‖ := norm_iteratedFDeriv_zero.symm
    _ = ‖∫ r in (s:ℝ)..(t:ℝ), F (r,x)‖ := congrArg norm (hInt x)
    _ ≤ ∫ r in uIoc (s:ℝ) (t:ℝ), ‖F (r,x)‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ r in uIoc (s:ℝ) (t:ℝ), g r := by
      apply setIntegral_mono_on (hFc.integrableOn_uIcc.mono_set uIoc_subset_uIcc)
        (hg.integrableOn_Icc.mono_set hSub) measurableSet_uIoc
      intro r _
      change ‖iteratedFDeriv ℝ 0 (b r ∘ Y r) x‖ ≤ ‖b r‖
      rw [norm_iteratedFDeriv_zero]
      exact (b r).norm_coe_le_norm (Y r x)
    _ ≤ _ := setIntegral_mono_set hg.integrableOn_Icc
      (Eventually.of_forall fun r => norm_nonneg (b r)) (Eventually.of_forall hSub)

end ChaplyginBlowup.Acoustic
