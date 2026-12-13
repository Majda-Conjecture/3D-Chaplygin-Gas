import ChaplyginBlowup.ClosedSlabFlowDuhamel
import ChaplyginBlowup.FlowSpatialJetFromPathEquation

/-! The finite-time particle path equations yield the same first- and
higher-order displacement variations. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral EulerLinearDuhamel

theorem closedFlow_spatialSlice_contDiff {T : ℝ} {X : SpaceTime → Space}
    {P : Space → Trace T Space} (hP : ContDiff ℝ ∞ P)
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x)) (t : Icc (0:ℝ) T) :
    ContDiff ℝ ∞ (fun x => X (t,x)) := by
  let E : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ t
  have hRep : E ∘ P = fun x => X (t,x) := funext fun x => hPX x t
  rw [← hRep]
  exact E.contDiff.comp hP

set_option maxHeartbeats 14500000 in
theorem completeFlow_firstDisplacement_variation_of_closedPath {T : ℝ} (hT : 0 ≤ T)
    {v X : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    (s : Icc (0:ℝ) T) {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (hXV : ∀ x, X (s,V x) = x) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Y (r : ℝ) (x : Space) := X (r,V x)
    let J (z : SpaceTime) := iteratedFDeriv ℝ 1 (fun x => Y z.1 x-x) z.2
    let B (z : SpaceTime) := velocityJacobian v (flowLift X (z.1,V z.2))
    let H (z : SpaceTime) := iteratedFDeriv ℝ 1 (fun y => v (z.1,y)) (Y z.1 z.2)
    ContinuousOn H S ∧
      (∀ (t : I) x, HasDerivWithinAt (fun q => J (q,x))
        ((B (t,x)).compContinuousMultilinearMap (J (t,x))+H (t,x)) I t) ∧
      ∀ x, J (s,x) = 0 := by
  intro I S Y J B H
  let G (z : SpaceTime) := iteratedFDeriv ℝ 1 (Y z.1) z.2
  let I₁ := iteratedFDeriv ℝ 1 (id : Space → Space) 0
  have hH (z : SpaceTime) : H z = (B z).compContinuousMultilinearMap I₁ := by
    apply ContinuousMultilinearMap.ext
    intro x
    change iteratedFDeriv ℝ 1 (fun y => v (z.1,y)) (Y z.1 z.2) x = (B z) (I₁ x)
    simp only [I₁,iteratedFDeriv_one_apply,fderiv_id,id_apply]
    rfl
  have hBc : ContinuousOn B S := hFlow.continuous_gradient.comp
    (continuous_fst.prodMk (hV.continuous.comp continuous_snd)).continuousOn
    (fun z hz => ⟨hz.1,mem_univ (V z.2)⟩)
  have hId (x : Space) : iteratedFDeriv ℝ 1 (id : Space → Space) x = I₁ := by
    ext w
    simp only [I₁,iteratedFDeriv_one_apply,fderiv_id]
  have hJ (z : SpaceTime) (hz : z ∈ S) : J z = G z-I₁ := by
    have hY : ContDiff ℝ ∞ (Y z.1) := by
      have he : Y z.1 = fun x => P (V x) ⟨z.1,hz.1⟩ := funext fun x => (hPX (V x) ⟨z.1,hz.1⟩).symm
      rw [he]
      let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ ⟨z.1,hz.1⟩
      change ContDiff ℝ ∞ (eval ∘ (P ∘ V))
      exact eval.contDiff.comp (hP.comp hV)
    change iteratedFDeriv ℝ 1 (Y z.1-id) z.2 = _
    rw [iteratedFDeriv_sub (contDiff_infty.mp hY 1) (contDiff_id : ContDiff ℝ 1 (id : Space → Space))]
    change G z-iteratedFDeriv ℝ 1 id z.2 = _
    rw [hId]
  have hRem (z : SpaceTime) : flowVariationSource v
      (fun w => Y w.1 w.2) 1 z = 0 := by
    unfold flowVariationSource
    apply Finset.sum_eq_zero
    intro c hc
    have hLength := (Finset.mem_filter.mp hc).2
    have := c.length_le
    omega
  obtain ⟨_,hDer,_⟩ := completeFlow_variationData_of_closedPath hT A hP hAX hPX hEq
    s hV hXV 1 Nat.zero_lt_one
  refine ⟨(((jetPostcomposition (E := Space) 1).continuous.comp_continuousOn hBc).clm_apply
    (continuousOn_const : ContinuousOn (fun _ : SpaceTime => I₁) S)).congr (fun z _ => hH z),?_,?_⟩
  · intro t x
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have hd := (hDer t x).sub_const I₁
    rw [hRem (t,x),add_zero] at hd
    have hR : (B (t,x)).compContinuousMultilinearMap (G (t,x)) =
        (B (t,x)).compContinuousMultilinearMap (J (t,x))+H (t,x) := by
      rw [hJ _ hz,hH]
      let L := jetPostcomposition (E := Space) 1 (B (t,x))
      change L (G (t,x)) = L (G (t,x)-I₁)+L I₁
      rw [map_sub,sub_add_cancel]
    change HasDerivWithinAt (fun r => G (r,x)-I₁)
      ((B (t,x)).compContinuousMultilinearMap (G (t,x))) I t at hd
    rw [hR] at hd
    exact hd.congr_of_mem (fun r hr => hJ (r,x) ⟨hr,mem_univ _⟩) t.property
  · intro x
    have hZero : (fun y => Y s y-y) = (0 : Space → Space) :=
      funext fun y => sub_eq_zero.mpr (hXV y)
    change iteratedFDeriv ℝ 1 (fun y => Y s y-y) x = _
    simp only [hZero,iteratedFDeriv_zero,Pi.zero_apply]

set_option maxHeartbeats 9500000 in
theorem completeFlow_exists_uniform_spatialJet_bound_of_closedRates {T : ℝ} (hT : 0 ≤ T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : ℕ → ℝ)
    (hA : ∀ ℓ, 0 ≤ A ℓ)
    (hVelo : ∀ ℓ (t : Icc (0:ℝ) T) x,
      ‖iteratedFDeriv ℝ ℓ (fun y => v (t,y)) x‖ ≤ A ℓ)
    (V : Icc (0:ℝ) T → Space → Space)
    (hV : ∀ s, Continuous (V s)) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Y (s : I) (z : SpaceTime) := X (z.1,V s z.2)
    let J (s : I) (n : ℕ) (z : SpaceTime) :=
      iteratedFDeriv ℝ n (fun x => Y s (z.1,x)) z.2
    (∀ s (t : I) x, ‖J s 1 (t,x)‖ ≤ K^2) →
    (∀ s n, 2 ≤ n → ContinuousOn (flowVariationSource v (Y s) n) S) →
    (∀ s n, 2 ≤ n → ∀ (t : I) x, HasDerivWithinAt (fun q => J s n (q,x))
      ((velocityJacobian v (flowLift X (t,V s x))).compContinuousMultilinearMap (J s n (t,x))+
        flowVariationSource v (Y s) n (t,x)) I t) →
    (∀ s n, 2 ≤ n → ∀ x, J s n (s,x) = 0) →
    ∀ n, 1 ≤ n → ∃ B : ℝ, 0 ≤ B ∧ ∀ s (t : I) x, ‖J s n (t,x)‖ ≤ B := by
  classical
  intro I S Y J hFirst hC hD hZero n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hOne : n = 1
    · subst n
      exact ⟨K^2,sq_nonneg K,hFirst⟩
    have hn₂ : 2 ≤ n := by omega
    choose R hR₀ hR using ih
    let B (i : ℕ) : ℝ := if h : i < n ∧ 1 ≤ i then R i h.1 h.2 else 0
    let M := ∑ c : OrderedFinpartition n with 2 ≤ c.length, A c.length*∏ i, B (c.partSize i)
    have hB (i : ℕ) : 0 ≤ B i := by
      unfold B
      split
      · exact hR₀ _ _ _
      · exact le_rfl
    have hM : 0 ≤ M := sum_nonneg
      (fun c _ => mul_nonneg (hA _) (prod_nonneg fun i _ => hB (c.partSize i)))
    refine ⟨K^2*M*T,mul_nonneg (mul_nonneg (sq_nonneg K) hM) hT,fun s t x => ?_⟩
    apply flowJet_norm_le_uniform_source_of_closedRates hT hFlow (hV s) n
      hK hF hG s t (hC s n hn₂) (hD s n hn₂) (hZero s n hn₂) hM
    intro z hz
    let u : I := ⟨z.1,hz.1⟩
    change ‖flowVariationSource v (Y s) n (u,z.2)‖ ≤ M
    unfold flowVariationSource
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun c hc => ?_
    have hLength := (mem_filter.mp hc).2
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    apply mul_le_mul (hVelo c.length u (Y s (u,z.2))) _ (prod_nonneg fun _ _ => norm_nonneg _) (hA _)
    refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    have hl := flowPartition_size_lt c hLength i
    have hp := c.partSize_pos i
    change ‖J s (c.partSize i) (u,z.2)‖ ≤ B (c.partSize i)
    have hPart : c.partSize i < n ∧ 1 ≤ c.partSize i := ⟨hl,hp⟩
    simpa only [B,dif_pos hPart] using hR _ hl hp s u z.2

set_option maxHeartbeats 9000000 in
theorem completeFlow_uniform_spatialJets_of_closedPath {T : ℝ} (hT : 0 ≤ T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT (A.superposition (P x)))
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x)
    (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hB : ∀ i (t : Icc (0:ℝ) T) x, ‖iteratedFDeriv ℝ i (fun y => v (t,y)) x‖ ≤ C i) :
    ∀ n, 1 ≤ n → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (s t : Icc (0:ℝ) T) x,
        ‖iteratedFDeriv ℝ n (fun y => X (t,V s y)) x‖ ≤ B := by
  let I := Icc (0:ℝ) T
  have hXt (t : I) : Differentiable ℝ (fun y => X (t,y)) :=
    (closedFlow_spatialSlice_contDiff hP hPX t).differentiable (by simp)
  have hFirst (s t : I) (x : Space) :
      ‖iteratedFDeriv ℝ 1 (fun y => X (t,V s y)) x‖ ≤ K^2 := by
    have hDiffV := (hV s).differentiable (by simp)
    have hVx := fderiv_flowStartingInverse (X := X) (V := V s) (s := (s:ℝ))
      (hXt s) hDiffV (hXV s) x (hFlow.jacobian_isUnit s (V s x))
    rw [norm_iteratedFDeriv_one]
    change ‖fderiv ℝ ((fun y => X (t,y)) ∘ V s) x‖ ≤ _
    rw [fderiv_comp x (hXt t (V s x)) (hDiffV x),hVx,pow_two]
    let F := velocityJacobian X (t,V s x)
    let G := inverseFlowJacobian X (s,V s x)
    change ‖F.comp G‖ ≤ K*K
    exact (opNorm_comp_le F G).trans
      (mul_le_mul (hF _ ⟨t.property,mem_univ _⟩) (hG _ ⟨s.property,mem_univ _⟩) (norm_nonneg G) hK)
  have hD (s : I) (n : ℕ) (hn : 2 ≤ n) :=
    completeFlow_variationData_of_closedPath hT A hP hAX hPX hEq s (hV s) (hXV s) n (by omega)
  exact completeFlow_exists_uniform_spatialJet_bound_of_closedRates hT hFlow hK hF hG
    C hC hB V (fun s => (hV s).continuous) hFirst
    (fun s n hn => (hD s n hn).1) (fun s n hn => (hD s n hn).2.1) (fun s n hn => (hD s n hn).2.2 hn)

theorem continuousOn_spatialJets_of_closedPaths {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {X : SpaceTime → Space} {P : Space → Trace T Space} (hP : ContDiff ℝ ∞ P)
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT (A.superposition (P x))) {V : Space → Space} (hV : ContDiff ℝ ∞ V) (n : ℕ) :
    ContinuousOn (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => X (z.1,V x)) z.2)
      (Icc 0 T ×ˢ (univ : Set Space)) := by
  let Q : Space → Trace T Space := P ∘ V
  have hQ : ContDiff ℝ ∞ Q := hP.comp hV
  have hQeq (x : Space) : Q x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) (V x)+
      integral T hT (A.superposition (Q x)) := hEq (V x)
  have h := (particlePathSpatialJets_hasDerivWithinAt hT A hQ hV hQeq n).1
  apply h.continuousOn.congr
  intro z hz
  have ht : (fun x => traceExtension hT (Q x) z.1) = fun x => X (z.1,V x) := by
    funext x
    simpa only [Q,traceExtension,Function.comp_apply,projIcc_of_mem hT hz.1] using hPX (V x) ⟨z.1,hz.1⟩
  exact congrArg (fun f : Space → Space => iteratedFDeriv ℝ n f z.2) ht.symm

end ChaplyginBlowup.Acoustic
