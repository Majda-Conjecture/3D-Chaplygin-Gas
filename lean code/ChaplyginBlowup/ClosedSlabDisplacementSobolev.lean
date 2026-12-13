import ChaplyginBlowup.ClosedSlabDisplacementDuhamel
import ChaplyginBlowup.FiniteFlowDisplacementSobolev
import Mathlib.Topology.ContinuousMap.Compact

/-! Qualitative spatial L² membership for the forward and reverse
two-time displacement on the same closed particle paths. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 14000000 in
theorem completeFlow_exists_uniform_displacement_L2_of_closedPath {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (Ftime : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, Ftime.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (Ftime.superposition (P x)))
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x)
    (μ : Measure Space) [SFinite μ] [IsSeparable μ] {C : ℝ} (hC : 0 ≤ C)
    (hChange : ∀ (s t : Icc (0:ℝ) T), μ.map (fun x => X (t,V s x)) ≤ ENNReal.ofReal C • μ)
    {n : ℕ} (hn : 1 ≤ n) (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hL2 : ∀ i ≤ n, ∀ t : Icc (0:ℝ) T, MemLp (iteratedFDeriv ℝ i (fun y => v (t,y))) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ i (fun y => v (t,y))) 2 μ ≤ B i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : Icc (0:ℝ) T,
      let Z := iteratedFDeriv ℝ n (fun x => X (t,V s x)-x)
      MemLp Z 2 μ ∧ lpNorm Z 2 μ ≤ M := by
  classical
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let J := C^(1/2:ℝ)
  have hJ : 0 ≤ J := Real.rpow_nonneg hC _
  by_cases hone : n = 1
  · subst n
    refine ⟨K^2*J*(T*B 1),mul_nonneg (mul_nonneg (sq_nonneg K) hJ)
      (mul_nonneg hT.le (hB 1)),fun s t => ?_⟩
    have hBound := completeFlow_firstDisplacement_L2_of_closedPath hT hFlow Ftime hP hAX hPX hEq hK hF hG s t (hV s) (hXV s) μ hC
      (fun r hr => hChange s ⟨r,hr⟩) (hL2 1 le_rfl)
    have hCt : ContinuousOn (fun z : SpaceTime => iteratedFDeriv ℝ 1
        (fun y => v (z.1,y)) z.2) S :=
      continuousOn_spatialJets_of_timeField hT.le Ftime hAX 1
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
    have hInt := integrable_lpNorm_slice (memLp_of_uniform_spatial_slices_on_slab μ hCt (hL2 1 le_rfl))
    have hIntegral : (∫ u in I, lpNorm (iteratedFDeriv ℝ 1 (fun y => v (u,y))) 2 μ) ≤ T*B 1 := by
      calc
        _ ≤ ∫ _ in I, B 1 := setIntegral_mono_on hInt
          (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc
          (fun u hu => (hL2 1 le_rfl ⟨u,hu⟩).2)
        _ = _ := by
          rw [setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hT.le),sub_zero]
    exact ⟨hBound.1,hBound.2.trans (mul_le_mul_of_nonneg_left hIntegral (by positivity))⟩
  have hn₂ : 2 ≤ n := by omega
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let d (k : ℕ) (t : I) : ℝ := dist (Ftime.jet k t) 0
  have hd (k : ℕ) : Continuous (d k) := (Ftime.jet k).continuous.dist continuous_const
  choose A hA using fun k : ℕ => (isCompact_range (hd k)).bddAbove
  have hAn (k : ℕ) (t : I) : ‖Ftime.jet k t‖ ≤ A k := by
    rw [BoundedContinuousFunction.norm_def]
    exact hA k (mem_range_self t)
  let capV (k : ℕ) := max 0 (A k)
  have hCapV (k : ℕ) (t : I) (x : Space) :
      ‖iteratedFDeriv ℝ k (fun y => v (t,y)) x‖ ≤ capV k := by
    rw [show (fun y => v (t,y)) = Ftime.field t from (funext (hAX t)).symm,← Ftime.jet_eq]
    exact ((Ftime.jet k t).norm_coe_le_norm x).trans
      ((hAn k t).trans (le_max_right 0 (A k)))
  have hLower := completeFlow_uniform_spatialJets_of_closedPath hT.le hFlow hK hF hG
    Ftime hP hAX hPX hEq V hV hXV capV (fun k => le_max_left 0 (A k)) hCapV
  choose D hD₀ hD using hLower
  let Part := {c : OrderedFinpartition n // 2 ≤ c.length}
  have hpos (c : Part) (i : Fin c.val.length) : 1 ≤ c.val.partSize i := c.val.partSize_pos i
  have hlt (c : Part) (i : Fin c.val.length) : c.val.partSize i ≤ n-1 :=
    Nat.le_sub_one_of_lt (flowPartition_size_lt c.val c.property i)
  let jets (c : Part) (i : Fin c.val.length) := D (c.val.partSize i) (hpos c i)
  let cap (c : Part) := (∏ i : Fin c.val.length, jets c i)*(J*B c.val.length)
  have hCap (c : Part) : 0 ≤ cap c := mul_nonneg
    (prod_nonneg fun i _ => hD₀ _ _) (mul_nonneg hJ (hB _))
  refine ⟨K^2*∑ c : Part, T*cap c,by
    exact mul_nonneg (sq_nonneg K) (sum_nonneg fun c _ => mul_nonneg hT.le (hCap c)),fun s t => ?_⟩
  let Y (z : SpaceTime) := X (z.1,V s z.2)
  let G (c : Part) (z : SpaceTime) := iteratedFDeriv ℝ c.val.length (fun y => v (z.1,y)) (Y z)
  let L (c : Part) (i : Fin c.val.length) (z : SpaceTime) :=
    iteratedFDeriv ℝ (c.val.partSize i) (fun x => Y (z.1,x)) z.2
  let F (c : Part) (z : SpaceTime) := c.val.compAlongOrderedFinpartition (G c z) (fun i => L c i z)
  let W := uIcc (s:ℝ) (t:ℝ)
  let ν := (volume : Measure ℝ).restrict W
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_ne_top
  have hW : W ⊆ I := uIcc_subset_Icc s.property t.property
  have hY : ContinuousOn Y S := hFlow.continuous_position.comp
    (continuous_fst.prodMk ((hV s).continuous.comp continuous_snd)).continuousOn
    (fun z hz => ⟨hz.1,mem_univ (V s z.2)⟩)
  have hYt (u : I) : ContDiff ℝ ∞ (fun x => Y (u,x)) :=
    (closedFlow_spatialSlice_contDiff hP hPX u).comp (hV s)
  have hVt (u : I) : ContDiff ℝ ∞ (fun x => v (u,x)) :=
    (funext (hAX u)) ▸ Ftime.smooth u
  have hVjets (c : Part) (u : I) :
      MemLp (fun x => G c (u,x)) 2 μ ∧ lpNorm (fun x => G c (u,x)) 2 μ ≤ J*B c.val.length := by
    have h := weighted_lpNorm_comp_of_map_le (hYt u).continuous.measurable hC
      (hChange s u) (hL2 _ c.val.length_le u).1
    refine ⟨h.1,?_⟩
    have hh : lpNorm (fun x => G c (u,x)) 2 μ ≤
        J*lpNorm (iteratedFDeriv ℝ c.val.length (fun y => v (u,y))) 2 μ := by
      simpa only [J,G,Function.comp_def,show (1/(2:ℝ≥0∞)).toReal = (1/2:ℝ) by rw [ENNReal.toReal_div]; norm_num]
        using h.2
    exact hh.trans (mul_le_mul_of_nonneg_left (hL2 _ c.val.length_le u).2 hJ)
  have hYjets (c : Part) (i : Fin c.val.length) (u : I) (x : Space) :
      ‖L c i (u,x)‖ ≤ jets c i := hD _ _ s u x
  have hSlices (c : Part) (u : I) : MemLp (fun x => F c (u,x)) 2 μ ∧
      lpNorm (fun x => F c (u,x)) 2 μ ≤ cap c := by
    have h := flowPartition_lpNorm_of_bounded_jets (hVt u) (hYt u) c.val μ (jets c)
      (fun i => hD₀ _ _) (hVjets c u).1 (fun i x => hYjets c i u x)
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (hVjets c u).2
      (prod_nonneg fun i _ => hD₀ _ _))⟩
  have hFc (c : Part) : ContinuousOn (F c) S := by
    have hGc : ContinuousOn (G c) S :=
      (continuousOn_spatialJets_of_timeField hT.le Ftime hAX c.val.length).comp
        (continuous_fst.continuousOn.prodMk hY) (fun z hz => ⟨hz.1,mem_univ (Y z)⟩)
    have hLc : ContinuousOn (fun z i => L c i z) S := continuousOn_pi.mpr fun i =>
      continuousOn_spatialJets_of_closedPaths hT.le Ftime hP hPX hEq (hV s) (c.val.partSize i)
    exact (c.val.compAlongOrderedFinpartitionL ℝ Space Space Space).continuous_uncurry_of_multilinear
      |>.comp_continuousOn (hGc.prodMk hLc)
  have hTerms (c : Part) : MemLp (F c) 2 (ν.prod μ) :=
    (memLp_of_uniform_spatial_slices_on_slab μ (hFc c) (hSlices c)).mono_measure
      (Measure.prod_mono (Measure.restrict_mono hW le_rfl) le_rfl)
  have hTime (c : Part) : (∫ r in W, lpNorm (fun x => F c (r,x)) 2 μ) ≤ T*cap c := by
    calc
      _ ≤ ∫ _ in W, cap c := setIntegral_mono_on (integrable_lpNorm_slice (hTerms c))
        (integrableOn_const isCompact_uIcc.measure_ne_top) measurableSet_Icc
        (fun r hr => (hSlices c ⟨r,hW hr⟩).2)
      _ = (max (s:ℝ) (t:ℝ)-min (s:ℝ) (t:ℝ))*cap c := by
        rw [setIntegral_const,smul_eq_mul,Measure.real_def]
        change (((volume : Measure ℝ) (Icc (min (s:ℝ) t) (max (s:ℝ) t))).toReal)*cap c = _
        rw [Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith only [max_le s.property.2 t.property.2,le_min s.property.1 t.property.1]) (hCap c)
  have hNorm := completeFlow_highDisplacement_L2_of_closedPath hT hFlow Ftime hP hAX hPX hEq hK hF hG s t (hV s) (hXV s) μ hn₂ hTerms
  exact ⟨hNorm.1,hNorm.2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hTime c) (sq_nonneg K))⟩

end ChaplyginBlowup.Acoustic
