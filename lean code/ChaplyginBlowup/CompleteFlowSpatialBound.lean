import ChaplyginBlowup.FlowJetDuhamelNorm
import ChaplyginBlowup.FlowVariationalPartition
import ChaplyginBlowup.CompleteParticleFlowVariation

/-! A finite-order pointwise bound on the same two-time flow. The
partition estimate follows the pointwise step in OpenAI's
GevreyJetCompositionLp.lean. Only strictly lower flow derivatives enter
the variation source, so each finite order has a uniform bound. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral EulerLinearDuhamel

/-- The terms with at least two outer derivatives in the flow variation. -/
def flowVariationSource (v Y : SpaceTime → Space) (n : ℕ) (z : SpaceTime) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) Space :=
  ∑ c : OrderedFinpartition n with 2 ≤ c.length,
    c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length (fun y => v (z.1,y)) (Y z))
      (fun i => iteratedFDeriv ℝ (c.partSize i) (fun x => Y (z.1,x)) z.2)

set_option maxHeartbeats 17000000 in
theorem completeFlow_variationData {T : ℝ} (hT : 0 ≤ T)
    {U O : Set SpaceTime} (hU : IsOpen U)
    {v X : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v U) (hX : ContDiffOn ℝ ∞ X O)
    (hMap : MapsTo (flowLift X) O U)
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    (s : Icc (0:ℝ) T) {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (hXV : ∀ x, X (s,V x) = x) (n : ℕ) (hn : 0 < n) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := X (z.1,V z.2)
    let J (z : SpaceTime) := iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2
    let H := flowVariationSource v Y n
    ContinuousOn H S ∧
      (∀ (t : I) x, HasDerivWithinAt (fun q => J (q,x))
        ((velocityJacobian v (flowLift X (t,V x))).compContinuousMultilinearMap (J (t,x))+
          H (t,x)) I t) ∧ (2 ≤ n → ∀ x, J (s,x) = 0) := by
  intro I S Y J H
  let Q := P ∘ V
  let b (t : ℝ) := A.field (projIcc 0 T hT t)
  let W (t : ℝ) (x : Space) := traceExtension hT (Q x) t
  let G (z : SpaceTime) := iteratedFDeriv ℝ n (b z.1 ∘ W z.1) z.2
  let J₀ (z : SpaceTime) := iteratedFDeriv ℝ n (W z.1) z.2
  have hQ : ContDiff ℝ ∞ Q := hP.comp hV
  have hQeq (x : Space) : Q x = (ContinuousLinearMap.const ℝ I) (V x) +
      integral T hT (A.superposition (Q x)) := hEq (V x)
  obtain ⟨hJ₀,hG,hDer⟩ := particlePathSpatialJets_hasDerivWithinAt hT A hQ hV hQeq n
  have hW (t : ℝ) (ht : t ∈ I) : W t = fun x => Y (t,x) := by
    funext x
    change P (V x) (projIcc 0 T hT t) = X (t,V x)
    simpa only [projIcc_of_mem hT ht] using hPX (V x) ⟨t,ht⟩
  have hb (t : ℝ) (ht : t ∈ I) : b t = fun y => v (t,y) := by
    funext x
    change A.field (projIcc 0 T hT t) x = v (t,x)
    rw [projIcc_of_mem hT ht]
    exact hAX ⟨t,ht⟩ x
  have hJ (z : SpaceTime) (hz : z ∈ S) : J z = J₀ z := by
    change iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2 =
      iteratedFDeriv ℝ n (W z.1) z.2
    rw [hW z.1 hz.1]
  let M (z : SpaceTime) := velocityJacobian v (flowLift X (z.1,V z.2))
  have hLift : ContDiffOn ℝ ∞ (flowLift X) O := contDiff_fst.contDiffOn.prodMk hX
  have hM : ContinuousOn M S :=
    (velocityJacobian_contDiffOn hU hv).continuousOn.comp
      (hLift.continuousOn.comp
        (continuous_fst.prodMk (hV.continuous.comp continuous_snd)).continuousOn
        (fun z hz => hSlab ⟨hz.1,mem_univ _⟩))
      (fun z hz => hMap (hSlab ⟨hz.1,mem_univ _⟩))
  have hGRep (z : SpaceTime) (hz : z ∈ S) :
      G z = (M z).compContinuousMultilinearMap (J z)+H z := by
    let t := z.1
    let x := z.2
    let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)
    have hWt : ContDiff ℝ ∞ (W t) := by
      change ContDiff ℝ ∞ (eval ∘ Q)
      exact eval.contDiff.comp hQ
    have hbt : ContDiff ℝ ∞ (b t) := A.smooth (projIcc 0 T hT t)
    change iteratedFDeriv ℝ n (b t ∘ W t) x = _
    rw [iteratedFDeriv_comp_eq_linear_add_rest hn
      ((contDiff_infty.mp hWt n).contDiffAt) ((contDiff_infty.mp hbt n).contDiffAt),
      hb t hz.1,hW t hz.1] <;> rfl
  have hJc : ContinuousOn J S := hJ₀.continuousOn.congr hJ
  have hMc : ContinuousOn (fun z => (M z).compContinuousMultilinearMap (J z)) S :=
    ((jetPostcomposition (E := Space) n).continuous.comp_continuousOn hM).clm_apply hJc
  refine ⟨(hG.continuousOn.sub hMc).congr (fun z hz => ?_),?_,?_⟩
  · change H z = G z-(M z).compContinuousMultilinearMap (J z)
    rw [hGRep z hz,add_sub_cancel_left]
  · intro t x
    have h := hDer t t.property x
    change HasDerivWithinAt (fun r => J₀ (r,x)) (G (t,x)) I t at h
    rw [hGRep (t,x) ⟨t.property,mem_univ _⟩] at h
    exact h.congr_of_mem (fun r hr => hJ (r,x) ⟨hr,mem_univ _⟩) t.property
  · intro hn₂ x
    rw [hJ (s,x) ⟨s.property,mem_univ _⟩]
    exact completeParticleFlow_highJet_initial hT s (fun y => (hPX (V y) s).trans (hXV y)) hn₂ x

set_option maxHeartbeats 14500000 in
theorem completeFlow_firstDisplacement_variation {T : ℝ} (hT : 0 ≤ T)
    {U O : Set SpaceTime} (hU : IsOpen U)
    {v X : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v U) (hX : ContDiffOn ℝ ∞ X O)
    (hMap : MapsTo (flowLift X) O U)
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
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
  have hLift : ContDiffOn ℝ ∞ (flowLift X) O := contDiff_fst.contDiffOn.prodMk hX
  have hBc : ContinuousOn B S :=
    (velocityJacobian_contDiffOn hU hv).continuousOn.comp
      (hLift.continuousOn.comp (continuous_fst.prodMk (hV.continuous.comp continuous_snd)).continuousOn
        (fun z hz => hSlab ⟨hz.1,mem_univ _⟩))
      (fun z hz => hMap (hSlab ⟨hz.1,mem_univ _⟩))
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
  obtain ⟨_,hDer,_⟩ := completeFlow_variationData hT hU hv hX hMap hSlab A hP hAX hPX hEq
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
theorem completeFlow_exists_uniform_spatialJet_bound {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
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
    apply flowJet_norm_le_uniform_source hT hO hU hX hv hMap hFlow hInv hSlab (hV s) n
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

theorem fderiv_flowStartingInverse {X : SpaceTime → Space} {V : Space → Space} {s : ℝ}
    (hX : Differentiable ℝ (fun x => X (s,x))) (hV : Differentiable ℝ V)
    (hXV : ∀ x, X (s,V x) = x) (x : Space)
    (hInv : IsUnit (velocityJacobian X (s,V x))) :
    fderiv ℝ V x = inverseFlowJacobian X (s,V x) := by
  let F := velocityJacobian X (s,V x)
  let G := fderiv ℝ V x
  have hId : (fun y => X (s,y)) ∘ V = id := funext hXV
  have hD := (hX (V x)).hasFDerivAt.comp x (hV x).hasFDerivAt
  rw [hId] at hD
  have hProd : F*G = 1 := hD.unique (hasFDerivAt_id x)
  change G = Ring.inverse F
  calc
    G = Ring.inverse F*(F*G) := (Ring.inverse_mul_cancel_left F G hInv).symm
    _ = Ring.inverse F := by rw [hProd,mul_one]

set_option maxHeartbeats 17500000 in
/-- The uniform pointwise bounds for every positive spatial derivative
are consequences of the genuine forward flow and its inverse. -/
theorem completeFlow_uniform_spatialJets_of_paths {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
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
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) :
    ∀ n, 1 ≤ n → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (s t : Icc (0:ℝ) T) x,
        ‖iteratedFDeriv ℝ n (fun y => X (t,V s y)) x‖ ≤ B := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hBounded (n : ℕ) : ∃ C : ℝ, ∀ t : I, ‖A.jet n t‖ ≤ C := by
    have hCont : Continuous (fun t : I => dist (A.jet n t) 0) :=
      (A.jet n).continuous.dist continuous_const
    obtain ⟨C,hC⟩ := (isCompact_range hCont).bddAbove
    exact ⟨C,fun t => by
      rw [BoundedContinuousFunction.norm_def]
      exact hC (mem_range_self t)⟩
  choose C hC using hBounded
  let B (n : ℕ) := max 0 (C n)
  have hB (n : ℕ) (t : I) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y => v (t,y)) x‖ ≤ B n := by
    rw [show (fun y => v (t,y)) = A.field t from (funext (hAX t)).symm,← A.jet_eq]
    exact ((A.jet n t).norm_coe_le_norm x).trans ((hC n t).trans (le_max_right _ _))
  have hXt (t : I) : Differentiable ℝ (fun y => X (t,y)) := by
    intro y
    have hz : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ _⟩
    have h := (hX.contDiffAt (hO.mem_nhds (hSlab hz))).differentiableAt (by simp)
    exact h.comp y (hasFDerivAt_prodMk_right (t:ℝ) y).differentiableAt
  have hFirst (s t : I) (x : Space) :
      ‖iteratedFDeriv ℝ 1 (fun y => X (t,V s y)) x‖ ≤ K^2 := by
    have hDiffV : Differentiable ℝ (V s) := (hV s).differentiable (by simp)
    have hs : ((s:ℝ),V s x) ∈ S := ⟨s.property,mem_univ _⟩
    have ht : ((t:ℝ),V s x) ∈ S := ⟨t.property,mem_univ _⟩
    have hVx : fderiv ℝ (V s) x = inverseFlowJacobian X (s,V s x) :=
      fderiv_flowStartingInverse (X := X) (V := V s) (s := (s:ℝ))
        (hXt s) hDiffV (hXV s) x (hInv (s,V s x) (hSlab hs))
    rw [norm_iteratedFDeriv_one]
    change ‖fderiv ℝ ((fun y => X (t,y)) ∘ V s) x‖ ≤ _
    rw [fderiv_comp x (hXt t (V s x)) (hDiffV x),hVx,pow_two]
    let forward := velocityJacobian X (t,V s x)
    let backward := inverseFlowJacobian X (s,V s x)
    change ‖forward.comp backward‖ ≤ K*K
    have hProduct : ‖forward.comp backward‖ ≤ ‖forward‖*‖backward‖ := opNorm_comp_le _ _
    exact hProduct.trans (mul_le_mul (hF _ ht) (hG _ hs) (norm_nonneg backward) hK)
  have hData (s : I) (n : ℕ) (hn : 2 ≤ n) :=
    completeFlow_variationData hT hU hv hX hMap hSlab A hP hAX hPX hEq s (hV s) (hXV s) n
      (by omega : 0 < n)
  exact completeFlow_exists_uniform_spatialJet_bound hT hO hU hX hv hMap hFlow hInv hSlab
    hK hF hG B (fun n => le_max_left 0 (C n)) hB V (fun s => (hV s).continuous) hFirst
    (fun s n hn => (hData s n hn).1) (fun s n hn => (hData s n hn).2.1)
    (fun s n hn => (hData s n hn).2.2 hn)

end ChaplyginBlowup.Acoustic
