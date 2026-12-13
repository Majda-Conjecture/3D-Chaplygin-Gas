import ChaplyginBlowup.ClosedSlabSpatialJetTimeDerivative
import ChaplyginBlowup.FlowPartitionTimeNorm
import ChaplyginBlowup.WeightedFlowMeasure

/-! Coarse Sobolev membership for the terms of the flow variation. The
outer velocity derivative is in L², and every inner flow factor has
strictly smaller order in a nonlinear partition. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped BigOperators ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

theorem flowPartition_lpNorm_of_bounded_jets
    {g Y : Space → Space} (hg : ContDiff ℝ ∞ g) (hY : ContDiff ℝ ∞ Y)
    {n : ℕ} (c : OrderedFinpartition n) (μ : Measure Space)
    (B : Fin c.length → ℝ) (hB : ∀ i, 0 ≤ B i) :
    let G (x : Space) := iteratedFDeriv ℝ c.length g (Y x)
    let J (i : Fin c.length) := iteratedFDeriv ℝ (c.partSize i) Y
    let F (x : Space) := c.compAlongOrderedFinpartition (G x) (fun i => J i x)
    MemLp G 2 μ → (∀ i x, ‖J i x‖ ≤ B i) →
    MemLp F 2 μ ∧ lpNorm F 2 μ ≤ (∏ i, B i)*lpNorm G 2 μ := by
  intro G J F hG hJ
  let D := ∏ i, B i
  have hD : 0 ≤ D := prod_nonneg (fun i _ => hB i)
  have hGc : Continuous G := (contDiff_infty.mp hg c.length).continuous_iteratedFDeriv'.comp hY.continuous
  have hJc : Continuous (fun x i => J i x) :=
    continuous_pi (fun i => (contDiff_infty.mp hY (c.partSize i)).continuous_iteratedFDeriv')
  have hFc : Continuous F :=
    (c.compAlongOrderedFinpartitionL ℝ Space Space Space).continuous_uncurry_of_multilinear.comp (hGc.prodMk hJc)
  have hPoint (x : Space) : ‖F x‖ ≤ D*‖G x‖ := by
    calc
      _ ≤ ‖G x‖*(∏ i, ‖J i x‖) := c.norm_compAlongOrderedFinpartition_le _ _
      _ ≤ ‖G x‖*D := mul_le_mul_of_nonneg_left
        (prod_le_prod (fun i _ => norm_nonneg (J i x)) (fun i _ => hJ i x)) (norm_nonneg (G x))
      _ = _ := mul_comm _ _
  have hMajor : MemLp (D • fun x => ‖G x‖) 2 μ := hG.norm.const_smul D
  refine ⟨hMajor.of_le hFc.aestronglyMeasurable (Eventually.of_forall fun x => ?_),?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg hD (norm_nonneg _))]
    exact hPoint x
  · exact (lpNorm_mono_real hMajor hPoint).trans_eq (by
      rw [lpNorm_const_smul]
      change ‖D‖*lpNorm (fun x => ‖G x‖) 2 μ = D*lpNorm G 2 μ
      rw [Real.norm_of_nonneg hD, lpNorm_norm hG.1])

/-- Change of spatial measure for the actual two-time flow. Only the
first derivative and the physical velocity are needed for this step. -/
theorem completeFlow_measure_of_slab_equation {T : ℝ} (hT : 0 ≤ T)
    {O : Set SpaceTime} (hO : IsOpen O)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {K M : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (hVel : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ M)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x)
    (hVX : ∀ (s : Icc (0:ℝ) T) x, V s (X (s,x)) = x)
    {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) :
    let I := Icc (0:ℝ) T
    let Y (s t : I) (x : Space) := X (t,V s x)
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let C := (1+M*T/R)^(2*a)*(6*K^6)
    0 ≤ C ∧ ∀ (s t : I),
      ContDiff ℝ ∞ (Y s t) ∧ μ.map (Y s t) ≤ ENNReal.ofReal C • μ ∧
        ∀ x, ‖fderiv ℝ (Y s t) x‖ ≤ K^2 := by
  intro I Y μ C
  let X₀ (t : I) (x : Space) := X (t,x)
  have hSlice (t : I) : ContDiff ℝ ∞ (X₀ t) := contDiffOn_univ.mp
    (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  have hKX (t : I) (x : Space) : ‖fderiv ℝ (X₀ t) x‖ ≤ K :=
    hF (t,x) ⟨t.property,mem_univ x⟩
  have hKV (t : I) (x : Space) : ‖fderiv ℝ (V t) x‖ ≤ K := by
    have hx : ((t:ℝ),V t x) ∈ I ×ˢ (univ : Set Space) := ⟨t.property,mem_univ _⟩
    rw [fderiv_flowStartingInverse (X := X) (V := V t) (s := (t:ℝ))
      ((hSlice t).differentiable (by simp)) ((hV t).differentiable (by simp)) (hXV t) x (hInv _ (hSlab hx))]
    exact hG _ hx
  have hTravel (s t : I) (x : Space) : ‖X (s,V t x)-x‖ ≤ M*T := by
    have hCurve (u : ℝ) (hu : u ∈ I) :
        HasDerivWithinAt (fun q => X (q,V t x)) (v (u,X (u,V t x))) I u := by
      have hz := hSlab (show (u,V t x) ∈ I ×ˢ (univ : Set Space) from ⟨hu,mem_univ _⟩)
      have hd := hasDerivAt_timeSlice (z := (u,V t x))
        ((hX.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      rw [hFlow hz] at hd
      exact hd.hasDerivWithinAt
    have hDist : ‖(s:ℝ)-(t:ℝ)‖ ≤ T := by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨by linarith only [s.property.1,t.property.2],by linarith only [s.property.2,t.property.1]⟩
    have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hCurve
      (fun u hu => hVel ⟨u,hu⟩ (X (u,V t x))) (convex_Icc (0:ℝ) T) t.property s.property
    change ‖X (s,V t x)-X (t,V t x)‖ ≤ M*‖(s:ℝ)-(t:ℝ)‖ at hLip
    rw [hXV] at hLip
    exact hLip.trans (mul_le_mul_of_nonneg_left hDist hM)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨hC,fun s t => ⟨(hSlice t).comp (hV s),?_,?_⟩⟩
  · change μ.map (X₀ t ∘ V s) ≤ ENNReal.ofReal C • μ
    exact map_conjugatingWeight_le_completeFlow X₀ V
      (fun t => contDiff_infty.mp (hSlice t) 1) (fun t => contDiff_infty.mp (hV t) 1)
      hXV hVX hK hKX hKV s t ha hR (hTravel s t)
  · intro x
    change ‖fderiv ℝ (X₀ t ∘ V s) x‖ ≤ K^2
    rw [fderiv_comp x ((hSlice t).differentiable (by simp) (V s x))
      ((hV s).differentiable (by simp) x),pow_two]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hKX t _) (hKV s x) (norm_nonneg _) (zero_le_one.trans hK))

end ChaplyginBlowup.Acoustic
