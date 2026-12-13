import ChaplyginBlowup.SmoothLinearPathJoint
import ChaplyginBlowup.PiolaSpaceSliceDerivative
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.CompleteFlowSpatialBound

/-! The time derivative of an actual spatial jet on the closed slab.
The argument uses local smoothness at each point, so it applies when
only finitely many spatial derivatives have global Sobolev bounds. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped BigOperators ContDiff

namespace ChaplyginBlowup.Acoustic

open EulerLinearDuhamel

set_option maxHeartbeats 4300000 in
/-- The spatial Fréchet derivative commutes with the time derivative,
including the one-sided time derivatives at the ends of the slab. -/
theorem hasDerivWithinAt_spatialSliceIteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {O : Set SpaceTime} (hO : IsOpen O)
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {f : SpaceTime → E} (hf : ContDiffOn ℝ ∞ f O)
    (n : ℕ) (t : Icc (0:ℝ) T) (x : Space) :
    HasDerivWithinAt
      (fun s => iteratedFDeriv ℝ n (fun y : Space => f (s,y)) x)
      (iteratedFDeriv ℝ n (fun y : Space => directional (1,0) f (t,y)) x)
      (Icc (0:ℝ) T) t := by
  let I := Icc (0:ℝ) T
  let U (s : ℝ) := iteratedFDeriv ℝ n (fun y : Space => f (s,y)) x
  let D := iteratedFDeriv ℝ n (fun y : Space => directional (1,0) f (t,y)) x
  have hU : ContDiffOn ℝ ∞ U I :=
    (contDiffOn_spatialSliceJets_of_closedSlab hT (hf.mono hSlab) n).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs,mem_univ x⟩)
  have hDer : HasDerivWithinAt U (derivWithin U I t) I t :=
    (hU.differentiableOn (by simp) t t.property).hasDerivWithinAt
  change HasDerivWithinAt U D I t
  suffices hValue : derivWithin U I t = D by simpa only [hValue] using hDer
  apply ContinuousMultilinearMap.ext
  intro w
  let ev : (Space [×n]→L[ℝ] E) →L[ℝ] E :=
    ({ toFun := fun A => A w
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (Space [×n]→L[ℝ] E) →ₗ[ℝ] E).mkContinuous
      (∏ i, ‖w i‖) (fun A => by
        change ‖A w‖ ≤ (∏ i, ‖w i‖)*‖A‖
        rw [mul_comm]
        exact A.le_opNorm w)
  let l := List.ofFn w
  let word := spacetimeSpatialWord l
  let W := orderedDerivative word f
  have hW := orderedDerivative_contDiffOn hO word hf
  have hPoint (s : ℝ) (hs : s ∈ I) (y : Space) : (s,y) ∈ O :=
    hSlab ⟨hs,mem_univ y⟩
  have hSlice (s : ℝ) (hs : s ∈ I) : ContDiff ℝ ∞ (fun y : Space => f (s,y)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y _ => hPoint s hs y))
  have hEv (s : ℝ) (hs : s ∈ I) : (ev ∘ U) s = W (s,x) :=
    (iteratedFDeriv_apply_directionWord n w (hSlice s hs) x).trans
      (orderedDerivative_eq_at_spatial_slice hO hf (hPoint s hs) l x).symm
  have hJet := hasDerivAt_timeSlice (z := ((t:ℝ),x))
    ((hW.contDiffAt (hO.mem_nhds (hPoint t t.property x))).differentiableAt (by simp))
  have hEvDer := ev.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hDer
  have hUnique := uniqueDiffOn_Icc hT t t.property
  have hEvValue : ev (derivWithin U I t) = directional (1,0) W (t,x) :=
    (hEvDer.derivWithin hUnique).symm.trans
      ((hJet.hasDerivWithinAt.congr_of_mem hEv t.property).derivWithin hUnique)
  have hDf := directional_contDiffOn hO (1,0) hf
  have hDfSlice : ContDiff ℝ ∞ (fun y : Space => directional (1,0) f (t,y)) :=
    contDiffOn_univ.mp (hDf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y _ => hPoint t t.property y))
  change ev (derivWithin U I t) = D w
  calc
    _ = directional (1,0) W (t,x) := hEvValue
    _ = orderedDerivative word (directional (1,0) f) (t,x) :=
      (orderedDerivative_directional hO word (1,0) hf).symm (hPoint t t.property x)
    _ = orderedDerivative l (fun y : Space => directional (1,0) f (t,y)) x :=
      orderedDerivative_eq_at_spatial_slice hO hDf (hPoint t t.property) l x
    _ = D w := (iteratedFDeriv_apply_directionWord n w hDfSlice x).symm

/-- The variation equation for the actual flow starting at time `s`.
The spatial jet equation uses the given flow on its open neighborhood. -/
theorem completeFlow_variationData_of_slab_equation {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    (hPhysical : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ U)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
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
  let label (z : SpaceTime) := (z.1,V z.2)
  let pre := label ⁻¹' O
  have hLabel : ContDiff ℝ ∞ label := contDiff_fst.prodMk (hV.comp contDiff_snd)
  have hPre : IsOpen pre := hO.preimage hLabel.continuous
  have hInside : S ⊆ pre := fun z hz => hSlab ⟨hz.1,mem_univ (V z.2)⟩
  have hY : ContDiffOn ℝ ∞ Y pre := hX.comp hLabel.contDiffOn (fun _ hz => hz)
  let F (z : SpaceTime) := v (z.1,Y z)
  have hLift : MapsTo (flowLift Y) pre U := fun z hz => hMap (show label z ∈ O from hz)
  have hF : ContDiffOn ℝ ∞ F pre :=
    hv.comp (contDiff_fst.contDiffOn.prodMk hY) hLift
  have hEq : EqOn (directional (1,0) Y) F pre := by
    rintro ⟨t,x⟩ ht
    have h1 := hasDerivAt_timeSlice (z := (t,V x))
      ((hX.contDiffAt (hO.mem_nhds (show label (t,x) ∈ O from ht))).differentiableAt (by simp))
    have h2 := hasDerivAt_timeSlice (z := (t,x))
      ((hY.contDiffAt (hPre.mem_nhds ht)).differentiableAt (by simp))
    exact (h2.unique h1).trans (hFlow (show label (t,x) ∈ O from ht))
  let G (z : SpaceTime) := iteratedFDeriv ℝ n (fun y => F (z.1,y)) z.2
  let M (z : SpaceTime) := velocityJacobian v (flowLift Y z)
  have hMc : ContinuousOn M S :=
    ((velocityJacobian_contDiffOn hU hv).comp
      (contDiff_fst.contDiffOn.prodMk hY) hLift).continuousOn.mono hInside
  have hJc : ContinuousOn J S :=
    (contDiffOn_spatialSliceJets_of_closedSlab hT (hY.mono hInside) n).continuousOn
  have hGc : ContinuousOn G S :=
    (contDiffOn_spatialSliceJets_of_closedSlab hT (hF.mono hInside) n).continuousOn
  have hSplit (z : SpaceTime) (hz : z ∈ S) :
      G z = (M z).compContinuousMultilinearMap (J z)+H z := by
    let yt (x : Space) := Y (z.1,x)
    let vt (x : Space) := v (z.1,x)
    have hyt : ContDiff ℝ ∞ yt := contDiffOn_univ.mp
      (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => hInside ⟨hz.1,mem_univ x⟩))
    have hvt : ContDiff ℝ ∞ vt := contDiffOn_univ.mp
      (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => hPhysical ⟨hz.1,mem_univ x⟩))
    change iteratedFDeriv ℝ n (vt ∘ yt) z.2 = _
    rw [iteratedFDeriv_comp_eq_linear_add_rest hn
      ((contDiff_infty.mp hyt n).contDiffAt) ((contDiff_infty.mp hvt n).contDiffAt)]
    rfl
  have hML : ContinuousOn (fun z => (M z).compContinuousMultilinearMap (J z)) S :=
    ((jetPostcomposition (E := Space) n).continuous.comp_continuousOn hMc).clm_apply hJc
  refine ⟨(hGc.sub hML).congr (fun z hz => ?_),?_,?_⟩
  · change H z = G z-(M z).compContinuousMultilinearMap (J z)
    rw [hSplit z hz,add_sub_cancel_left]
  · intro t x
    have hd := hasDerivWithinAt_spatialSliceIteratedFDeriv hT hPre hInside hY n t x
    have hEqSlice : (fun y : Space => directional (1,0) Y (t,y)) = fun y => F (t,y) :=
      funext fun y => hEq (hInside ⟨t.property,mem_univ y⟩)
    rw [hEqSlice] at hd
    change HasDerivWithinAt (fun q => J (q,x)) (G (t,x)) I t at hd
    rw [hSplit (t,x) ⟨t.property,mem_univ x⟩] at hd
    exact hd
  · intro h2 x
    have hId : (fun y : Space => Y (s,y)) = id := funext hXV
    change iteratedFDeriv ℝ n (fun y : Space => Y (s,y)) x = 0
    rw [hId]
    exact iteratedFDeriv_spaceId_eq_zero h2 x

/-- The first displacement derivative has zero initial data at the starting time. -/
theorem completeFlow_firstDisplacement_variation_of_slab_equation {T : ℝ} (hT : 0 < T)
    {U O : Set SpaceTime} (hU : IsOpen U) (hO : IsOpen O)
    {v X : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v U) (hX : ContDiffOn ℝ ∞ X O)
    (hMap : MapsTo (flowLift X) O U)
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    (hPhysical : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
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
    have hY : ContDiff ℝ ∞ (Y z.1) := contDiffOn_univ.mp
      (hX.comp (contDiff_const.prodMk hV).contDiffOn
        (fun x _ => hSlab ⟨hz.1,mem_univ (V x)⟩))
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
  obtain ⟨_,hDer,_⟩ := completeFlow_variationData_of_slab_equation
    hT hO hU hX hv hSlab hPhysical hMap hFlow s hV hXV 1 Nat.zero_lt_one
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

set_option maxHeartbeats 7300000 in
/-- Finite-order qualitative derivative bounds for the two-time map.
Only velocity derivatives up to the specified order are used. -/
theorem completeFlow_uniform_spatialJets_of_slab_equation {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    (hPhysical : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ U)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x)
    {r : ℕ} (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hVelo : ∀ i ≤ r, ∀ (t : Icc (0:ℝ) T) x,
      ‖iteratedFDeriv ℝ i (fun y => v (t,y)) x‖ ≤ A i) :
    ∀ n, 1 ≤ n → n ≤ r → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (s t : Icc (0:ℝ) T) x,
        ‖iteratedFDeriv ℝ n (fun y => X (t,V s y)) x‖ ≤ B := by
  classical
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let Y (s : I) (z : SpaceTime) := X (z.1,V s z.2)
  let J (s : I) (n : ℕ) (z : SpaceTime) :=
    iteratedFDeriv ℝ n (fun x => Y s (z.1,x)) z.2
  have hXt (t : I) : Differentiable ℝ (fun y => X (t,y)) := by
    intro y
    have hz : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ y⟩
    have h := (hX.contDiffAt (hO.mem_nhds (hSlab hz))).differentiableAt (by simp)
    exact h.comp y (hasFDerivAt_prodMk_right (t:ℝ) y).differentiableAt
  have hFirst (s t : I) (x : Space) : ‖J s 1 (t,x)‖ ≤ K^2 := by
    have hDiffV : Differentiable ℝ (V s) := (hV s).differentiable (by simp)
    have hs : ((s:ℝ),V s x) ∈ S := ⟨s.property,mem_univ _⟩
    have ht : ((t:ℝ),V s x) ∈ S := ⟨t.property,mem_univ _⟩
    have hVx := fderiv_flowStartingInverse (X := X) (V := V s) (s := (s:ℝ))
      (hXt s) hDiffV (hXV s) x (hInv (s,V s x) (hSlab hs))
    change ‖iteratedFDeriv ℝ 1 ((fun y => X (t,y)) ∘ V s) x‖ ≤ K^2
    rw [norm_iteratedFDeriv_one,fderiv_comp x (hXt t (V s x)) (hDiffV x),hVx,pow_two]
    let forward := velocityJacobian X (t,V s x)
    let backward := inverseFlowJacobian X (s,V s x)
    change ‖forward.comp backward‖ ≤ K*K
    exact (opNorm_comp_le _ _).trans (mul_le_mul (hF _ ht) (hG _ hs) (norm_nonneg backward) hK)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hnR
    by_cases h1 : n = 1
    · subst n
      exact ⟨K^2,sq_nonneg K,hFirst⟩
    have hn₂ : 2 ≤ n := by omega
    choose C hC₀ hC using ih
    let B (i : ℕ) := if h : i < n ∧ 1 ≤ i then C i h.1 h.2 (h.1.le.trans hnR) else 0
    let M := ∑ c : OrderedFinpartition n with 2 ≤ c.length, A c.length*∏ i, B (c.partSize i)
    have hB (i : ℕ) : 0 ≤ B i := by
      unfold B
      split
      · exact hC₀ _ _ _ _
      · exact le_rfl
    have hM : 0 ≤ M := sum_nonneg
      (fun c _ => mul_nonneg (hA _) (prod_nonneg fun i _ => hB (c.partSize i)))
    refine ⟨K^2*M*T,mul_nonneg (mul_nonneg (sq_nonneg K) hM) hT.le,fun s t x => ?_⟩
    have hVariation := completeFlow_variationData_of_slab_equation
      hT hO hU hX hv hSlab hPhysical hMap hFlow s (hV s) (hXV s) n (by omega)
    obtain ⟨hCont,hDer,hZero⟩ := hVariation
    change ‖J s n (t,x)‖ ≤ K^2*M*T
    refine flowJet_norm_le_uniform_source hT.le hO hU hX hv hMap hFlow hInv hSlab
      (hV s).continuous n hK hF hG s t (J := J s n) (H := flowVariationSource v (Y s) n)
      hCont hDer (hZero hn₂) hM ?_ x
    intro z hz
    let u : I := ⟨z.1,hz.1⟩
    change ‖flowVariationSource v (Y s) n (u,z.2)‖ ≤ M
    unfold flowVariationSource
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun c hc => ?_
    have hLen := (mem_filter.mp hc).2
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    apply mul_le_mul (hVelo c.length (c.length_le.trans hnR) u (Y s (u,z.2))) _
      (prod_nonneg fun _ _ => norm_nonneg _) (hA _)
    refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    have hlt := flowPartition_size_lt c hLen i
    have hi : c.partSize i < n ∧ 1 ≤ c.partSize i := ⟨hlt,c.partSize_pos i⟩
    change ‖J s (c.partSize i) (u,z.2)‖ ≤ B (c.partSize i)
    rw [show B (c.partSize i) = C (c.partSize i) hi.1 hi.2 (hi.1.le.trans hnR) from dif_pos hi]
    exact hC (c.partSize i) hi.1 hi.2 (hi.1.le.trans hnR) s u z.2

end ChaplyginBlowup.Acoustic
