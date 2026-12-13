import ChaplyginBlowup.ClosedSlabFlowVariation
import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths
import ChaplyginBlowup.FiniteFlowDisplacementDuhamel

/-! The physical L² bounds for the original displacement use the actual
closed-slab flow and the same bounded two-time propagator. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 18000000 in
theorem completeFlow_firstDisplacement_L2_of_closedPath {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (A.superposition (P x)))
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (s t : Icc (0:ℝ) T) {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (hXV : ∀ x, X (s,V x) = x) (μ : Measure Space) [SFinite μ] [IsSeparable μ]
    {C B : ℝ} (hC : 0 ≤ C) :
    let I := Icc (0:ℝ) T
    let Y (r : ℝ) (x : Space) := X (r,V x)
    let J (z : SpaceTime) := iteratedFDeriv ℝ 1 (fun x => Y z.1 x-x) z.2
    (∀ r ∈ I, μ.map (Y r) ≤ ENNReal.ofReal C • μ) →
    (∀ r : I, MemLp (iteratedFDeriv ℝ 1 (fun x => v (r,x))) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ 1 (fun x => v (r,x))) 2 μ ≤ B) →
    MemLp (fun x => J (t,x)) 2 μ ∧
      lpNorm (fun x => J (t,x)) 2 μ ≤ K^2*C^(1/2:ℝ)*
        ∫ r in I, lpNorm (iteratedFDeriv ℝ 1 (fun x => v (r,x))) 2 μ := by
  intro I Y J hMeasure hb
  let S := I ×ˢ (univ : Set Space)
  let W := uIcc (s:ℝ) (t:ℝ)
  let ν := (volume : Measure ℝ).restrict W
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_ne_top
  let H (z : SpaceTime) := iteratedFDeriv ℝ 1 (fun y => v (z.1,y)) (Y z.1 z.2)
  let F (r : ℝ) := lpNorm (iteratedFDeriv ℝ 1 (fun x => v (r,x))) 2 μ
  let J₀ := C^(1/2:ℝ)
  have hJ₀ : 0 ≤ J₀ := Real.rpow_nonneg hC _
  have variation := completeFlow_firstDisplacement_variation_of_closedPath hT.le hFlow A hP hAX hPX hEq s hV hXV
  obtain ⟨hH,hD,hZero⟩ := variation
  have hSub : W ⊆ I := uIcc_subset_Icc s.property t.property
  have hSlice (r : ℝ) (hr : r ∈ I) : MemLp (fun x => H (r,x)) 2 μ ∧
      lpNorm (fun x => H (r,x)) 2 μ ≤ J₀*F r := by
    let u : I := ⟨r,hr⟩
    have hY : Continuous (Y r) := continuousOn_univ.mp
      (hFlow.continuous_position.comp (continuous_const.prodMk hV.continuous).continuousOn
        (fun x _ => ⟨hr,mem_univ (V x)⟩))
    change MemLp (iteratedFDeriv ℝ 1 (fun x => v (r,x)) ∘ Y r) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ 1 (fun x => v (r,x)) ∘ Y r) 2 μ ≤ J₀*F r
    obtain ⟨he,hN⟩ := weighted_lpNorm_comp_of_map_le hY.measurable hC (hMeasure r hr) (hb u).1
    refine ⟨he,?_⟩
    simpa only [J₀,show (1/(2:ℝ≥0∞)).toReal = (1/2:ℝ) by rw [ENNReal.toReal_div]; norm_num]
      using hN
  have hH₂full := memLp_of_uniform_spatial_slices_on_slab μ hH
    (fun r => ⟨(hSlice r r.property).1,(hSlice r r.property).2.trans
      (mul_le_mul_of_nonneg_left (hb r).2 hJ₀)⟩)
  have hH₂ : MemLp H 2 (ν.prod μ) := hH₂full.mono_measure
    (Measure.prod_mono (Measure.restrict_mono hSub le_rfl) le_rfl)
  have hResult := flowJet_lpNorm_le_integral_source_of_closedRates hT.le hFlow
    (V := V) hV.continuous 1 hK hF hG s t (ν := μ) (J := J) (H := H) hH hH₂ hD hZero
  obtain ⟨hLp,hNorm⟩ := hResult
  have hV₁ : ContinuousOn (fun z : SpaceTime => iteratedFDeriv ℝ 1
      (fun x => v (z.1,x)) z.2) S :=
    continuousOn_spatialJets_of_timeField hT.le A hAX 1
  have hFint : IntegrableOn F I :=
    integrable_lpNorm_slice (memLp_of_uniform_spatial_slices_on_slab μ hV₁ hb)
  have hCompare : (∫ r in W, lpNorm (fun x => H (r,x)) 2 μ) ≤ J₀*∫ r in W, F r := by
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_lpNorm_slice hH₂) ((hFint.mono_set hSub).const_mul J₀)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with r hr
    exact (hSlice r (hSub hr)).2
  have hTime : (∫ r in W, F r) ≤ ∫ r in I, F r :=
    setIntegral_mono_set hFint (Eventually.of_forall fun _ => lpNorm_nonneg) (Eventually.of_forall hSub)
  refine ⟨hLp,hNorm.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hCompare.trans (mul_le_mul_of_nonneg_left hTime hJ₀))
    (sq_nonneg K)).trans_eq (by dsimp only [J₀,F]; ring)

set_option maxHeartbeats 16000000 in
/-- Duhamel for one genuine higher derivative, with each ordered
partition retaining its own time integral. -/
theorem completeFlow_highDisplacement_L2_of_closedPath {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (A.superposition (P x)))
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (s t : Icc (0:ℝ) T) {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (hXV : ∀ x, X (s,V x) = x) (μ : Measure Space) [SFinite μ] [IsSeparable μ]
    {n : ℕ} (hn : 2 ≤ n) :
    let W := uIcc (s:ℝ) (t:ℝ)
    let Y (z : SpaceTime) := X (z.1,V z.2)
    let C := {c : OrderedFinpartition n // 2 ≤ c.length}
    let F (c : C) (z : SpaceTime) := c.val.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.val.length (fun y => v (z.1,y)) (Y z))
      (fun i => iteratedFDeriv ℝ (c.val.partSize i) (fun x => Y (z.1,x)) z.2)
    let J := iteratedFDeriv ℝ n (fun x => Y (t,x)-x)
    (∀ c : C, MemLp (F c) 2 ((volume.restrict W).prod μ)) →
    MemLp J 2 μ ∧ lpNorm J 2 μ ≤ K^2*∑ c : C, ∫ r in W, lpNorm (fun x => F c (r,x)) 2 μ := by
  classical
  intro W Y C F J hTerms
  let ν := (volume : Measure ℝ).restrict W
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_ne_top
  let H := flowVariationSource v Y n
  have hHsum : H = fun z => ∑ c : C, F c z := by
    funext z
    let term (c : OrderedFinpartition n) := c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length (fun y => v (z.1,y)) (Y z))
      (fun i => iteratedFDeriv ℝ (c.partSize i) (fun x => Y (z.1,x)) z.2)
    change (∑ c : OrderedFinpartition n with 2 ≤ c.length, term c) = ∑ c : C, term c.val
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (OrderedFinpartition n)))
        (p := fun c => 2 ≤ c.length) term).symm
  have hHN : MemLp H 2 (ν.prod μ) := by
    rw [hHsum]
    exact memLp_finsetSum _ (fun c _ => hTerms c)
  have variation := completeFlow_variationData_of_closedPath hT.le A hP hAX hPX hEq s hV hXV n (by omega : 0 < n)
  obtain ⟨hH,hD,hZero⟩ := variation
  let flowJet (z : SpaceTime) := iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2
  have hRead := flowJet_lpNorm_le_integral_source_of_closedRates hT.le hFlow
    (V := V) hV.continuous n hK hF hG s t (ν := μ) (J := flowJet) (H := H) hH hHN hD (hZero hn)
  obtain ⟨hLp,hNorm⟩ := hRead
  have hYt : ContDiff ℝ ∞ (fun x => Y (t,x)) :=
    (closedFlow_spatialSlice_contDiff hP hPX t).comp hV
  have hJet : J = iteratedFDeriv ℝ n (fun x => Y (t,x)) := by
    change iteratedFDeriv ℝ n ((fun x => Y (t,x))-id) = _
    rw [iteratedFDeriv_sub (contDiff_infty.mp hYt n) (contDiff_id : ContDiff ℝ n (id : Space → Space))]
    funext x
    simp only [Pi.sub_apply,iteratedFDeriv_spaceId_eq_zero hn,sub_zero]
  have hInt : (∫ r in W, lpNorm (fun x => H (r,x)) 2 μ) ≤
      ∑ c : C, ∫ r in W, lpNorm (fun x => F c (r,x)) 2 μ := by
    rw [hHsum]
    exact integral_lpNorm_fintype_sum_le F hTerms
  rw [hJet]
  exact ⟨hLp,hNorm.trans (mul_le_mul_of_nonneg_left hInt (sq_nonneg K))⟩

end ChaplyginBlowup.Acoustic
