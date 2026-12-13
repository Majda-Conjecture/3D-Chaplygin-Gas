import ChaplyginBlowup.FlowVelocitySobolevInput
import ChaplyginBlowup.CompleteFlowSpatialBound
import ChaplyginBlowup.WeightedFlowDisplacement
import ChaplyginBlowup.L2SliceIntegralNorm

/-! The boundedness needed to take the supremum of the weighted flow
norm follows from the actual particle paths and the field's own
finite-order weighted norms. -/

noncomputable section

open Set Filter Finset MeasureTheory Function ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 18000000 in
theorem completeFlow_firstWeightedDisplacement_bound {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    (s t : Icc (0:ℝ) T) {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (hXV : ∀ x, X (s,V x) = x) (μ : Measure Space) [SFinite μ] [IsSeparable μ]
    {C B : ℝ} (hC : 0 ≤ C) :
    let I := Icc (0:ℝ) T
    let Y (r : ℝ) (x : Space) := X (r,V x)
    let b (r : ℝ) := A.field (projIcc 0 T hT r)
    let J (z : SpaceTime) := iteratedFDeriv ℝ 1 (fun x => Y z.1 x-x) z.2
    (∀ r ∈ I, μ.map (Y r) ≤ ENNReal.ofReal C • μ) →
    (∀ r : I, MemLp (iteratedFDeriv ℝ 1 (A.field r : Space → Space)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ 1 (A.field r : Space → Space)) 2 μ ≤ B) →
    MemLp (fun x => J (t,x)) 2 μ ∧
      lpNorm (fun x => J (t,x)) 2 μ ≤ K^2*C^(1/2:ℝ)*
        ∫ r in I, lpNorm (iteratedFDeriv ℝ 1 (b r : Space → Space)) 2 μ := by
  intro I Y b J hMeasure hb
  let S := I ×ˢ (univ : Set Space)
  let W := uIcc (s:ℝ) (t:ℝ)
  let ν := (volume : Measure ℝ).restrict W
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_ne_top
  let H (z : SpaceTime) := iteratedFDeriv ℝ 1 (fun y => v (z.1,y)) (Y z.1 z.2)
  let F (r : ℝ) := lpNorm (iteratedFDeriv ℝ 1 (b r : Space → Space)) 2 μ
  let J₀ := C^(1/2:ℝ)
  have hJ₀ : 0 ≤ J₀ := Real.rpow_nonneg hC _
  obtain ⟨hH,hD,hZero⟩ := completeFlow_firstDisplacement_variation hT hU hv hX hMap hSlab
    A hP hAX hPX hEq s hV hXV
  have hSub : W ⊆ I := uIcc_subset_Icc s.property t.property
  have hHm : AEStronglyMeasurable H (ν.prod μ) := by
    have hW : ∀ᵐ r ∂ν, r ∈ W := ae_restrict_mem measurableSet_Icc
    have hOn : ∀ᵐ z ∂ν.prod μ, z ∈ S :=
      (Measure.quasiMeasurePreserving_fst.ae hW).mono fun z hz => ⟨hSub hz,mem_univ _⟩
    rw [← Measure.restrict_eq_self_of_ae_mem hOn]
    exact hH.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hSlice (r : ℝ) (hr : r ∈ I) : MemLp (fun x => H (r,x)) 2 μ ∧
      lpNorm (fun x => H (r,x)) 2 μ ≤ J₀*F r := by
    let u : I := ⟨r,hr⟩
    have hY : Continuous (Y r) := by
      rw [show Y r = fun x => P (V x) u from funext fun x => (hPX (V x) u).symm]
      let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ u
      change Continuous (eval ∘ (P ∘ V))
      exact eval.continuous.comp (hP.continuous.comp hV.continuous)
    have hEqual : (fun x => H (r,x)) = iteratedFDeriv ℝ 1 (A.field u : Space → Space) ∘ Y r := by
      change (fun x => iteratedFDeriv ℝ 1 (fun y => v (r,y)) (Y r x)) = _
      rw [show (fun y => v (r,y)) = A.field u from (funext (hAX u)).symm] <;> rfl
    rw [hEqual,show F r = lpNorm (iteratedFDeriv ℝ 1 (A.field u : Space → Space)) 2 μ by
      dsimp only [F,b]; rw [projIcc_of_mem hT hr]]
    obtain ⟨he,hN⟩ := weighted_lpNorm_comp_of_map_le hY.measurable hC (hMeasure r hr) (hb u).1
    refine ⟨he,?_⟩
    simpa only [J₀,show (1/(2:ℝ≥0∞)).toReal = (1/2:ℝ) by rw [ENNReal.toReal_div]; norm_num]
      using hN
  have hAE : ∀ᵐ r ∂ν, MemLp (fun x => H (r,x)) 2 μ ∧
      (eLpNorm (fun x => H (r,x)) 2 μ).toReal ≤ J₀*B := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with r hr
    obtain ⟨hLp,hN⟩ := hSlice r (hSub hr)
    refine ⟨hLp,?_⟩
    rw [toReal_eLpNorm hLp.1]
    have hBound : F r ≤ B := by
      dsimp only [F,b]
      rw [projIcc_of_mem hT (hSub hr)]
      exact (hb ⟨r,hSub hr⟩).2
    exact hN.trans (mul_le_mul_of_nonneg_left hBound hJ₀)
  have hH₂ : MemLp H 2 (ν.prod μ) := EulerLpParameterIntegral.memLp_two_prod_of_uniform_slices
    ν μ H hHm (J₀*B) hAE
  obtain ⟨hLp,hNorm⟩ := flowJet_lpNorm_le_integral_source hT hO hU hX hv hMap hFlow hInv hSlab
    (V := V) hV.continuous 1 hK hF hG s t (ν := μ) (J := J) (H := H) hH hH₂ hD hZero
  have hFint : IntegrableOn F I := integrable_weighted_velocityJet_norm hT A μ 1 hb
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
theorem completeFlow_highWeightedDisplacement_le_partition_integrals {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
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
  obtain ⟨hH,hD,hZero⟩ := completeFlow_variationData hT hU hv hX hMap hSlab A hP hAX hPX hEq
    s hV hXV n (by omega : 0 < n)
  let flowJet (z : SpaceTime) := iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2
  obtain ⟨hLp,hNorm⟩ := flowJet_lpNorm_le_integral_source hT hO hU hX hv hMap hFlow hInv hSlab
    (V := V) hV.continuous n hK hF hG s t (ν := μ) (J := flowJet) (H := H) hH hHN hD (hZero hn)
  have hYt : ContDiff ℝ ∞ (fun x => Y (t,x)) := by
    rw [show (fun x => Y (t,x)) = fun x => P (V x) t from funext fun x => (hPX (V x) t).symm]
    let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ t
    change ContDiff ℝ ∞ (eval ∘ (P ∘ V))
    exact eval.contDiff.comp (hP.comp hV)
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

set_option maxHeartbeats 12700000 in
/-- Weighted measure domination and the first derivative bound concern
the same complete flow between arbitrary starting and ending times. -/
theorem completeFlow_weightedGeometry {T : ℝ} (hT : 0 ≤ T)
    (X : SpaceTime → Space) {K : ℝ} (hK : 1 ≤ K)
    (hInv : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), IsUnit (velocityJacobian X z))
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P) (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) :
    let I := Icc (0:ℝ) T
    let X₀ (t : I) (x : Space) := X (t,x)
    let Y (s t : I) := X₀ t ∘ V s
    let δ := ∫ u in I, ‖A.field (projIcc 0 T hT u)‖
    let C := (1+δ/R)^(2*a)*(6*K^6)
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    0 ≤ C ∧ (∀ t, ContDiff ℝ ∞ (X₀ t)) ∧ (∀ s t, μ.map (Y s t) ≤ ENNReal.ofReal C • μ) ∧
      ∀ s t x, ‖fderiv ℝ (Y s t) x‖ ≤ K^2 := by
  intro I X₀ Y δ C μ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hδ : 0 ≤ δ := integral_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+δ/R) _) (by positivity)
  have hI (s : I) (x : Space) : P (V s x) s = x := (hPX _ s).trans (hXV s x)
  have hDisp (s t : I) (x : Space) : ‖Y s t x-x‖ ≤ δ := by
    have h := completeParticleFlow_displacement_le_integral_speed hT A hP hEq (hV s) s t (hI s) x
    simpa only [traceExtension,projIcc_of_mem hT t.property,hPX,Function.comp_apply,Y,X₀] using h
  have hX₀ (t : I) : ContDiff ℝ ∞ (X₀ t) := by
    let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ t
    rw [show X₀ t = eval ∘ P from funext fun x => (hPX x t).symm]
    exact eval.contDiff.comp hP
  have hKD (t : I) (x : Space) : ‖fderiv ℝ (V t) x‖ ≤ K := by
    have hz : ((t:ℝ),V t x) ∈ I ×ˢ (univ : Set Space) := ⟨t.property,mem_univ _⟩
    rw [fderiv_flowStartingInverse (X := X) (V := V t) (s := (t : ℝ))
      ((hX₀ t).differentiable (by simp)) ((hV t).differentiable (by simp))
      (hXV t) x (hInv _ hz)]
    exact hG _ hz
  have hKX (t : I) (x : Space) : ‖fderiv ℝ (X₀ t) x‖ ≤ K :=
    hF (t,x) ⟨t.property,mem_univ _⟩
  refine ⟨hC,hX₀,fun s t => ?_,fun s t x => ?_⟩
  · exact map_conjugatingWeight_le_completeFlow X₀ V
      (fun t => contDiff_infty.mp (hX₀ t) 1) (fun t => contDiff_infty.mp (hV t) 1) hXV hVX
      hK hKX hKD s t ha hR (hDisp t s)
  · change ‖fderiv ℝ (X₀ t ∘ V s) x‖ ≤ K^2
    rw [fderiv_comp x ((hX₀ t).differentiable (by simp) (V s x))
      ((hV s).differentiable (by simp) x),pow_two]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hKX t _) (hKD s x) (norm_nonneg _) hK₀)

set_option maxHeartbeats 22000000 in
theorem completeFlow_exists_uniform_weightedDisplacementJet_bound {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {K : ℝ} (hK : 1 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (n : ℕ) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j) :
    let I := Icc (0:ℝ) T
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    (∀ j ≤ n, ∀ t : I, MemLp (iteratedFDeriv ℝ j (A.field t : Space → Space)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ j (A.field t : Space → Space)) 2 μ ≤ M j) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s t : I),
      MemLp (iteratedFDeriv ℝ n (fun x => X (t,V s x)-x)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ n (fun x => X (t,V s x)-x)) 2 μ ≤ B := by
  classical
  intro I μ hVelocity
  let X₀ (t : I) (x : Space) := X (t,x)
  let δ := ∫ r in I, ‖A.field (projIcc 0 T hT r)‖
  let C := (1+δ/R)^(2*a)*(6*K^6)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hI (s : I) (x : Space) : P (V s x) s = x := (hPX _ s).trans (hXV s x)
  obtain ⟨hC,_,hChange,_⟩ := completeFlow_weightedGeometry hT X hK
    (fun z hz => hInv z (hSlab hz)) hF hG A hP hPX hEq V hV hXV hVX ha hR
  have hBound := completeFlow_uniform_spatialJets_of_paths hT hO hU hX hv hMap
    hFlow hInv hSlab hK₀ hF hG A hP hAX hPX hEq V hV hXV
  choose J hJ₀ hJ using hBound
  let b (j : ℕ) : ℝ := if hj : 1 ≤ j then J j hj else 0
  let D := 1+∑ j ∈ range (n+1), b j
  have hb (j : ℕ) : 0 ≤ b j := by
    unfold b
    split
    · exact hJ₀ _ _
    · exact le_rfl
  have hD : 1 ≤ D := le_add_of_nonneg_right (sum_nonneg fun j _ => hb j)
  have hJet (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (s t : I) (x : Space) :
      ‖iteratedFDeriv ℝ j (X₀ t ∘ V s) x‖ ≤ D^j := by
    have hJb : ‖iteratedFDeriv ℝ j (X₀ t ∘ V s) x‖ ≤ b j := by
      dsimp only [b]
      rw [dif_pos hj]
      exact hJ j hj s t x
    calc
      _ ≤ b j := hJb
      _ ≤ ∑ k ∈ range (n+1), b k :=
        single_le_sum (fun k _ => hb k) (mem_range.mpr (Nat.lt_succ_of_le hjn))
      _ ≤ D := by dsimp only [D]; linarith
      _ ≤ D^j := by simpa only [pow_one] using pow_le_pow_right₀ hD hj
  let L := ((n.factorial:ℝ)*D^n)*C^(1/2:ℝ)*∑ j : Fin (n+1), M j.val
  have hL : 0 ≤ L := by
    dsimp only [L]
    have hsum : 0 ≤ ∑ j : Fin (n+1), M j.val := sum_nonneg (fun j _ => hM j.val)
    positivity
  change ∃ B : ℝ, 0 ≤ B ∧ _
  refine ⟨T*L,mul_nonneg hT hL,fun s t => ?_⟩
  let Y (r : ℝ) (x : Space) := traceExtension hT (P (V s x)) r
  have hY (r : ℝ) (hr : r ∈ I) : Y r = X₀ ⟨r,hr⟩ ∘ V s := by
    funext x
    change P (V s x) (projIcc 0 T hT r) = X (r,V s x)
    rw [projIcc_of_mem hT hr]
    exact hPX (V s x) ⟨r,hr⟩
  haveI : SigmaFinite μ := by dsimp only [μ,densityMeasure]; infer_instance
  have h := completeParticleFlow_weightedDisplacementJet_memLp hT A hP hEq (hV s) s t
    (hI s) μ hC (zero_le_one.trans hD) n M hM
    (fun r hr => by change μ.map (Y r) ≤ _; rw [hY r hr]; exact hChange s ⟨r,hr⟩)
    (fun j hj hjn r hr x => by
      change ‖iteratedFDeriv ℝ j (Y r) x‖ ≤ D^j
      rw [hY r hr]
      exact hJet j hj hjn s ⟨r,hr⟩ x)
    (fun j hj r hr => by
      dsimp only
      rw [projIcc_of_mem hT hr]
      exact hVelocity j hj ⟨r,hr⟩)
  change MemLp (iteratedFDeriv ℝ n (fun x => Y t x-x)) 2 μ ∧
    lpNorm (iteratedFDeriv ℝ n (fun x => Y t x-x)) 2 μ ≤ |(t:ℝ)-(s:ℝ)| * L at h
  rw [hY t t.property] at h
  have hLen : |(t:ℝ)-(s:ℝ)| ≤ T := abs_le.mpr
    ⟨by linarith [t.property.1,s.property.2],by linarith [t.property.2,s.property.1]⟩
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right hLen hL)⟩

/-- A finite collection of derivative orders on the complete two-time
flow has a real supremum over both times. Each norm is the genuine
weighted norm of the displacement derivative. -/
theorem exists_completeFlow_displacementJetNorm_sup {I : Type*} [Nonempty I]
    (Y : I → I → Space → Space) (μ : Measure Space) {r : ℕ} (hr : 0 < r)
    (hFinite : ∀ j : Fin r, ∃ B : ℝ, 0 ≤ B ∧ ∀ s t,
      lpNorm (iteratedFDeriv ℝ (j.val+1) (fun x => Y s t x-x)) 2 μ ≤ B) :
    let W (j : Fin r) (s t : I) := lpNorm (iteratedFDeriv ℝ (j.val+1) (fun x => Y s t x-x)) 2 μ
    ∃ U : ℝ, 0 ≤ U ∧ (∀ j s t, W j s t ≤ U) ∧
      ∀ B : ℝ, (∀ j s t, W j s t ≤ B) → U ≤ B := by
  classical
  intro W
  choose B hB hW using hFinite
  let S := Set.range (fun z : Fin r × I × I => W z.1 z.2.1 z.2.2)
  have hS : BddAbove S := by
    refine ⟨∑ j : Fin r, B j,?_⟩
    rintro x ⟨⟨j,s,t⟩,rfl⟩
    exact (hW j s t).trans (single_le_sum (fun k _ => hB k) (mem_univ j))
  let s₀ := Classical.choice (inferInstance : Nonempty I)
  let j₀ : Fin r := ⟨0,hr⟩
  have hSe : S.Nonempty := ⟨W j₀ s₀ s₀,⟨(j₀,s₀,s₀),rfl⟩⟩
  have hU (j : Fin r) (s t : I) : W j s t ≤ sSup S := le_csSup hS ⟨(j,s,t),rfl⟩
  refine ⟨sSup S,lpNorm_nonneg.trans (hU j₀ s₀ s₀),hU,fun C hC => ?_⟩
  apply csSup_le hSe
  rintro x ⟨⟨j,s,t⟩,rfl⟩
  exact hC j s t

end ChaplyginBlowup.Acoustic
