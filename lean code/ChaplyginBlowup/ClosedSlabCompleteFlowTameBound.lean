import ChaplyginBlowup.ClosedSlabDisplacementSobolev
import ChaplyginBlowup.ClosedSlabFlowMeasure
import ChaplyginBlowup.FiniteCompleteFlowTameBound

/-! Use the original counted displacement argument on the continuous
spatial jets of the closed particle paths. The constants are unchanged. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 48000000 in
theorem completeFlow_weightedDisplacement_of_closedPath {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (Ftime : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, Ftime.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (Ftime.superposition (P x)))
    {K : ℝ} (hK : 1 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    {a R L Mvel : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hL : 1 ≤ L) (hMvel : 0 ≤ Mvel)
    (hSpeed : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ Mvel)
    (hLow : ∀ (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L)
    {r : ℕ} (hr : 2 ≤ r) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j) :
    let I := Icc (0:ℝ) T
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let Y (s t : I) (x : Space) := X (t,V s x)
    let C := (1+Mvel*T/R)^(2*a)*(6*K^6)
    let J := C^(1/2:ℝ)
    let m := r-1
    let Q := 1+K^2
    let C₀ := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
    let C₁ := 2*(m:ℝ)+|a|/R
    let E := (1+T)*L*C₀^(r+1)*C₁^((m:ℝ)^2/2)
    let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
    let D (u : ℝ) := ∑ j : Fin r, lpNorm (iteratedFDeriv ℝ (j.val+1) (fun x => v (u,x))) 2 μ
    (∀ j ≤ r, ∀ t : I, MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 μ ≤ M j) →
    ∀ (j : Fin r) (s t : I),
      let Z := iteratedFDeriv ℝ (j.val+1) (fun x => Y s t x-x)
      MemLp Z 2 μ ∧ lpNorm Z 2 μ ≤ (2*((N:ℝ)+1)*E)^r*J*Q^(2*r)*(∫ u in I, D u) := by
  classical
  intro I μ Y C J m Q C₀ C₁ E N D hVelocity
  let S := I ×ˢ (univ : Set Space)
  let D₀ := ∫ u in I, D u
  let G₀ := K^2*J
  letI : Nonempty I := ⟨⟨0,le_rfl,hT.le⟩⟩
  letI : SigmaFinite μ := by dsimp only [μ,densityMeasure]; infer_instance
  have hK₀ := zero_le_one.trans hK
  have boundGeometry := completeFlow_measure_of_closedRates hT.le hFlow (closedFlow_spatialSlice_contDiff hP hPX) hK hMvel
    hF hG hSpeed V hV hXV hVX ha hR
  obtain ⟨hC,hGeometry⟩ := boundGeometry
  have hYSlice (s t : I) : ContDiff ℝ ∞ (Y s t) := (hGeometry s t).1
  have hChange (s t : I) := (hGeometry s t).2.1
  have hDY (s t : I) := (hGeometry s t).2.2
  have hLp (j : Fin r) := completeFlow_exists_uniform_displacement_L2_of_closedPath
    hT hFlow Ftime hP hAX hPX hEq hK₀ hF hG V hV hXV μ hC hChange
    (n := j.val+1) (Nat.succ_pos _) M hM
    (fun i hi => hVelocity i (hi.trans (Nat.succ_le_of_lt j.isLt)))
  choose k hKbound hMem using hLp
  have hJ : 0 ≤ J := Real.rpow_nonneg hC _
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (sq_nonneg K)
  have hQ₀ := zero_le_one.trans hQ
  have hQpos := zero_lt_one.trans_le hQ
  have hLpos := zero_lt_one.trans_le hL
  have hC₀ : 1 ≤ C₀ := by
    dsimp only [C₀]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by norm_num))) (le_max_left _ _)
  have hC₁ : 1 ≤ C₁ := by
    have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
    have hR₀ := div_nonneg (abs_nonneg a) hR.le
    dsimp only [C₁]
    linarith
  have hE : 1 ≤ E := by
    dsimp only [E]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hL)
        (one_le_pow₀ hC₀)) (Real.one_le_rpow hC₁ (by positivity))
  have hDfun (u : ℝ) : 0 ≤ D u := sum_nonneg fun _ _ => lpNorm_nonneg
  have hD₀ : 0 ≤ D₀ := integral_nonneg hDfun
  have hVSlice (t : I) : ContDiff ℝ ∞ (fun x => v (t,x)) :=
    (funext (hAX t)) ▸ Ftime.smooth t
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have hInt (n : ℕ) (hn : n ≤ r) :
      IntegrableOn (fun u : ℝ => lpNorm (iteratedFDeriv ℝ n (fun x => v (u,x))) 2 μ) I :=
    integrable_lpNorm_slice (memLp_of_uniform_spatial_slices_on_slab μ
      (continuousOn_spatialJets_of_timeField hT.le Ftime hAX n) (hVelocity n hn))
  have hDi : IntegrableOn D I := integrable_finsetSum (Finset.univ : Finset (Fin r))
    fun j _ => hInt (j.val+1) (Nat.succ_le_of_lt j.isLt)
  have hDaily (u : I) : D u ≤ ∑ j : Fin r, M (j.val+1) :=
    sum_le_sum fun j _ => (hVelocity _ (Nat.succ_le_of_lt j.isLt) u).2
  have hFirst (s t : I) : lpNorm (iteratedFDeriv ℝ 1 (fun x => Y s t x-x)) 2 μ ≤ G₀*D₀ := by
    have h := completeFlow_firstDisplacement_L2_of_closedPath hT hFlow Ftime hP hAX hPX hEq
      hK₀ hF hG s t (hV s) (hXV s) μ hC
      (fun u hu => hChange s ⟨u,hu⟩) (hVelocity 1 (by omega))
    apply h.2.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg K) hJ)
    apply integral_mono (hInt 1 (by omega)) hDi
    intro u
    let F (j : Fin r) := lpNorm (iteratedFDeriv ℝ (j.val+1) (fun x => v (u,x))) 2 μ
    let first : Fin r := ⟨0,by omega⟩
    change F first ≤ ∑ j : Fin r, F j
    exact single_le_sum (f := F) (fun _ _ => lpNorm_nonneg) (Finset.mem_univ first)
  have hG₀ : G₀ ≤ E*J*Q^3 := by
    have hQ3 : K^2 ≤ Q^3 := (le_add_of_nonneg_left zero_le_one).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hQ (by norm_num : 1 ≤ (3:ℕ)))
    calc
      G₀ ≤ Q^3*J := mul_le_mul_of_nonneg_right hQ3 hJ
      _ = 1*J*Q^3 := by ring
      _ ≤ E*J*Q^3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE hJ) (pow_nonneg hQ₀ _)
  let Part (j : Fin r) := {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length}
  let θ (k : Sigma Part) := ((k.2.val.length-1+(r-(k.1.val+1)) : ℕ) : ℝ)/(m:ℝ)
  let B (k : Sigma Part) := E*J^(θ k)*Q^((k.2.val.length:ℝ)+θ k)
  have hFinal := completeFlow_displacement_le_of_counted_bounds Y μ hr
    (mul_nonneg (sq_nonneg K) hJ) hD₀ hE hQ hJ hG₀ B
    (fun j => ⟨k j,hKbound j,fun s t => (hMem j s t).2⟩)
    (fun k => ⟨by dsimp only [B]; positivity,le_rfl⟩) hFirst
  refine fun j s t => ⟨(hMem j s t).1, hFinal ?_ j s t⟩
  intro bound hbound hSup j' hj s' t'
  let n := j'.val+1
  have hn : 0 < n := Nat.succ_pos _
  have hnr : n ≤ r := j'.isLt
  let W := uIcc (s':ℝ) (t':ℝ)
  let Y₀ (z : SpaceTime) := X (z.1,V s' z.2)
  have hYS : ContinuousOn Y₀ S := hFlow.continuous_position.comp
    (continuous_fst.prodMk ((hV s').continuous.comp continuous_snd)).continuousOn
    (fun z hz => ⟨hz.1,mem_univ (V s' z.2)⟩)
  have hSub : W ⊆ I := uIcc_subset_Icc s'.property t'.property
  let F₀ (c : Part j') (z : SpaceTime) := c.val.compAlongOrderedFinpartition
    (iteratedFDeriv ℝ c.val.length (fun x => v (z.1,x)) (Y₀ z))
    (fun i => iteratedFDeriv ℝ (c.val.partSize i) (fun x => Y₀ (z.1,x)) z.2)
  let K₀ (c : Part j') := J^(θ ⟨j',c⟩)*C₀^(c.val.length+1)*C₁^((m:ℝ)^2/2)*
    L^(1-θ ⟨j',c⟩)*Q^((c.val.length:ℝ)-1+θ ⟨j',c⟩)*bound^(1-θ ⟨j',c⟩)
  have hK₀' (c : Part j') : 0 ≤ K₀ c := by dsimp only [K₀]; positivity
  have hθ (c : Part j') : 0 < θ ⟨j',c⟩ ∧ θ ⟨j',c⟩ ≤ 1 :=
    ⟨(flowPartition_interpolation_fractions hn hnr hr c.val c.property).1,
      (flowPartition_interpolation_fractions hn hnr hr c.val c.property).2.1⟩
  have hSlice (c : Part j') (u : ℝ) (hu : u ∈ W) :
      MemLp (fun x => F₀ c (u,x)) 2 μ ∧
        lpNorm (fun x => F₀ c (u,x)) 2 μ ≤ K₀ c*(D u)^(θ ⟨j',c⟩) := by
    let t₀ : I := ⟨u,hSub hu⟩
    have hV' : ContDiff ℝ ∞ (fun x => v (u,x)) := hVSlice t₀
    have hY' : ContDiff ℝ ∞ (fun x => Y₀ (u,x)) := hYSlice s' t₀
    have hVo (x : Space) : ‖fderiv ℝ (fun x => v (u,x)) x‖ ≤ L := hLow t₀ x
    have hJac (x : Space) : ‖fderiv ℝ (fun x => Y₀ (u,x)) x‖ ≤ K^2 := by
      change ‖fderiv ℝ ((fun y => X (t₀,y)) ∘ V s') x‖ ≤ K^2
      exact hDY s' t₀ x
    have hYo (x : Space) : ‖fderiv ℝ (fun x => Y₀ (u,x)) x‖ ≤ Q := by
      change ‖fderiv ℝ (fun x => Y₀ (u,x)) x‖ ≤ 1+K^2
      exact (hJac x).trans (le_add_of_nonneg_left zero_le_one)
    have hWo (x : Space) : ‖fderiv ℝ (fun x => Y₀ (u,x)-x) x‖ ≤ Q := by
      change ‖fderiv ℝ ((fun x => Y₀ (u,x))-id) x‖ ≤ Q
      rw [fderiv_sub (hY'.differentiable (by simp) x) differentiableAt_id,fderiv_id]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_id]
      calc
        _ ≤ K^2+1 := add_le_add (hJac x) le_rfl
        _ = Q := add_comm _ _
    apply completeFlow_weightedPartition_slice_bound hV' hY' hn hnr hr c.val c.property hR hC
      hLpos hQpos (hDfun u) hbound hVo hYo hWo (hChange s' t₀)
    · intro l hl
      have hlr : l ≤ r-1 := hl
      let i : Fin r := ⟨l,by omega⟩
      exact ⟨(hVelocity _ (Nat.succ_le_of_lt i.isLt) t₀).1,(hMem i s' t₀).1⟩
    · intro l hl
      have hlr : l ≤ r-1 := hl
      let i : Fin r := ⟨l,by omega⟩
      refine ⟨?_,hSup i s' t₀⟩
      let F (k : Fin r) := lpNorm (iteratedFDeriv ℝ (k.val+1) (fun x => v (u,x))) 2 μ
      change F i ≤ ∑ k : Fin r, F k
      exact single_le_sum (f := F) (fun _ _ => lpNorm_nonneg) (Finset.mem_univ i)
  have hProduct (c : Part j') : MemLp (F₀ c) 2 ((volume.restrict W).prod μ) := by
    let supD := ∑ j : Fin r, M (j.val+1)
    let ν := (volume : Measure ℝ).restrict W
    letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_ne_top
    have hw : ∀ᵐ u ∂ν, u ∈ W := ae_restrict_mem measurableSet_Icc
    have hcV : ContinuousOn (fun z : SpaceTime =>
        iteratedFDeriv ℝ c.val.length (fun x => v (z.1,x)) (Y₀ z)) S :=
      (continuousOn_spatialJets_of_timeField hT.le Ftime hAX c.val.length).comp
        (continuous_fst.continuousOn.prodMk hYS) (fun z hz => ⟨hz.1,mem_univ (Y₀ z)⟩)
    have hcY : ContinuousOn (fun (z : SpaceTime) i =>
        iteratedFDeriv ℝ (c.val.partSize i) (fun x => Y₀ (z.1,x)) z.2) S :=
      continuousOn_pi.mpr (fun i => continuousOn_spatialJets_of_closedPaths hT.le
        Ftime hP hPX hEq (hV s') (c.val.partSize i))
    have hcF : ContinuousOn (F₀ c) S :=
      (c.val.compAlongOrderedFinpartitionL ℝ Space Space Space).continuous_uncurry_of_multilinear
        |>.comp_continuousOn (hcV.prodMk hcY)
    have hWinside : ∀ᵐ z ∂ν.prod μ, z ∈ S :=
      (Measure.quasiMeasurePreserving_fst.ae hw).mono (fun z hz => ⟨hSub hz,mem_univ _⟩)
    have hFₘ : AEStronglyMeasurable (F₀ c) (ν.prod μ) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hWinside]
      exact hcF.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    apply EulerLpParameterIntegral.memLp_two_prod_of_uniform_slices ν μ (F₀ c) hFₘ
      (K₀ c*supD^(θ ⟨j',c⟩))
    filter_upwards [hw] with u hu
    obtain ⟨h₁,h₂⟩ := hSlice c u hu
    rw [toReal_eLpNorm h₁.1]
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hDfun u) (hDaily ⟨u,hSub hu⟩) (hθ c).1.le) (hK₀' c))⟩
  have hHigh := (completeFlow_highDisplacement_L2_of_closedPath hT hFlow Ftime hP hAX hPX hEq
    hK₀ hF hG s' t' (hV s') (hXV s') μ hj hProduct).2
  refine hHigh.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  let τ := θ ⟨j',c⟩
  have hI := integral_flowPartition_slice_bound s' t' μ hDi hDfun (hθ c).1.le (hθ c).2 (hK₀' c)
    (hProduct c) (fun u hu => (hSlice c u hu).2)
  have he : 1-τ ≤ (1:ℝ) := sub_le_self _ (hθ c).1.le
  have hTime : T^(1-τ) ≤ 1+T := by
    calc
      _ ≤ (1+T)^(1-τ) := Real.rpow_le_rpow hT.le (le_add_of_nonneg_left zero_le_one) (sub_nonneg.mpr (hθ c).2)
      _ ≤ (1+T)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hT.le) he
      _ = _ := Real.rpow_one _
  have hLpow : L^(1-τ) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hL he).trans_eq (Real.rpow_one _)
  have hCpow : C₀^(c.val.length+1) ≤ C₀^(r+1) :=
    pow_le_pow_right₀ hC₀ (Nat.succ_le_succ (c.val.length_le.trans hnr))
  have hQpow : K^2*Q^((c.val.length:ℝ)-1+τ) ≤ Q^((c.val.length:ℝ)+τ) := by
    calc
      _ ≤ Q*Q^((c.val.length:ℝ)-1+τ) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg hQ₀ _)
      _ = Q^(1:ℝ)*Q^((c.val.length:ℝ)-1+τ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hQpos]; congr 1; ring
  have hFactor : K^2*K₀ c*T^(1-τ) ≤ B ⟨j',c⟩*bound^(1-τ) := by
    calc
      _ = (T^(1-τ)*L^(1-τ)*C₀^(c.val.length+1)*C₁^((m:ℝ)^2/2))*
          J^τ*(K^2*Q^((c.val.length:ℝ)-1+τ))*bound^(1-τ) := by dsimp only [K₀]; ring
      _ ≤ ((1+T)*L*C₀^(r+1)*C₁^((m:ℝ)^2/2))*J^τ*Q^((c.val.length:ℝ)+τ)*bound^(1-τ) := by
        gcongr
      _ = _ := rfl
  calc
    _ ≤ K^2*(K₀ c*(D₀^τ*T^(1-τ))) := mul_le_mul_of_nonneg_left hI (sq_nonneg K)
    _ = (K^2*K₀ c*T^(1-τ))*D₀^τ := by ring
    _ ≤ (B ⟨j',c⟩*bound^(1-τ))*D₀^τ := mul_le_mul_of_nonneg_right hFactor (Real.rpow_nonneg hD₀ _)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
