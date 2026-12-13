import ChaplyginBlowup.AcousticWeakFluxSourceIdentity
import ChaplyginBlowup.ShiftedSpatialProductTime
import ChaplyginBlowup.AcousticOrderedEnergyReadout

/-! The lower terms of the acoustic flux commutator use the actual
spatial derivatives of the state, through the previous order only. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

theorem ordinaryNorm_le_sqrtTime_mul_lpNorm {T : ℝ} (hT : 0 ≤ T) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] {f : SpaceTime → E}
    (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space))) :
    ordinaryNorm (timeMeasure T) f ≤
      ENNReal.ofReal (Real.sqrt T*lpNorm f 2 ((timeMeasure T).prod (volume : Measure Space))) := by
  have hTime : ((timeMeasure T) univ)^((2:ℝ)⁻¹) = ENNReal.ofReal (Real.sqrt T) := by
    rw [show (timeMeasure T) univ = ENNReal.ofReal T by simp [timeMeasure,Real.volume_Ioc],
      show ((2:ℝ)⁻¹) = 1/2 by norm_num,Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg hT (by norm_num : 0 ≤ (1:ℝ)/2)]
  have hLp : ENNReal.ofReal (lpNorm f 2 ((timeMeasure T).prod (volume : Measure Space))) =
      eLpNorm f 2 ((timeMeasure T).prod (volume : Measure Space)) := by
    rw [← toReal_eLpNorm hf.1,ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),hLp,mul_comm,← hTime]
  exact ordinaryNorm_le_spacetimeL2 hf

/-- On an open time slab, an ordered spatial derivative of a slice is
the corresponding iterated spatial-direction derivative on spacetime. -/
theorem orderedFluxSlice_eq_of_differentiable_words {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} {t : ℝ} (ht : t ∈ I) (l : List Space)
    (ha : ∀ k : List Space, k.length < l.length →
      DifferentiableOn ℝ (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' I)) :
    orderedDerivative l (fun x : Space => a (t,x)) =
      fun x => orderedDerivative (l.map fun d => ((0,d) : SpaceTime)) a (t,x) := by
  have hO := hI.preimage (continuous_fst : Continuous (Prod.fst : SpaceTime → ℝ))
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hTail := ih (fun k hk => ha k (hk.trans (by simp)))
    simp only [orderedDerivative,List.map_cons,hTail]
    funext x
    have hMem : (t,x) ∈ Prod.fst ⁻¹' I := ht
    have hD := (ha l (by simp) (t,x) hMem).differentiableAt (hO.mem_nhds hMem)
    have hx := (hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
    exact congrArg (fun L : Space →L[ℝ] ℝ => L e) hx

/-- On an open time slab, an ordered spatial derivative of a slice is
the corresponding iterated spatial-direction derivative on spacetime. -/
theorem orderedFluxSlice_eq {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} (ha : ContDiffOn ℝ ∞ a (Prod.fst ⁻¹' I))
    {t : ℝ} (ht : t ∈ I) (l : List Space) :
    orderedDerivative l (fun x : Space => a (t,x)) =
      fun x => orderedDerivative (l.map fun d => ((0,d) : SpaceTime)) a (t,x) :=
  orderedFluxSlice_eq_of_differentiable_words hI ht l fun k _ =>
    (orderedDerivative_contDiffOn (hI.preimage continuous_fst) _ ha).differentiableOn (by simp)

private theorem lowerCommutatorWords_map {D E : Type*} (f : D → E) (d : D) (l : List D) :
    lowerCommutatorWords (f d) (l.map f) =
      (lowerCommutatorWords d l).map (fun p => (p.1.map f,p.2.map f)) := by
  simp only [lowerCommutatorWords,derivativePartitions_map,List.filter_map,List.map_append,
    List.map_map,Function.comp_def,List.length_map,List.map_cons]

private theorem commutatorPartitions_eq_filter_length {D : Type*} (l : List D) :
    commutatorPartitions l = (derivativePartitions l).filter (fun p => decide (0 < p.1.length)) := by
  unfold commutatorPartitions
  congr 1
  funext p
  rcases p with ⟨a,b⟩
  cases a <;> simp

private theorem weakFluxDerivativeRemainder_eq_lowerWords {n : ℕ} (J : Fin (n+1) → Fin 3)
    (d : Fin 3) (a : SpaceTime → ℝ) (u : List Space → SpaceTime → ℝ) :
    weakFluxDerivativeRemainder J (axis d) a u =
      ((lowerCommutatorWords d (List.ofFn J)).map (fun p z =>
        u (p.2.map axis) z * orderedDerivative (p.1.map fun i => ((0,axis i) : SpaceTime)) a z)).sum := by
  let f (p : List Space × List Space) (z : SpaceTime) :=
    u p.2 z * orderedDerivative (p.1.map fun e => ((0,e) : SpaceTime)) a z
  have hMap : (((lowerCommutatorWords d (List.ofFn J)).map fun p =>
      (p.1.map axis,p.2.map axis)).map f).sum =
      ((lowerCommutatorWords d (List.ofFn J)).map (fun p z =>
        u (p.2.map axis) z * orderedDerivative (p.1.map fun i => ((0,axis i) : SpaceTime)) a z)).sum := by
    simp only [List.map_map,f,Function.comp_def]
  rw [← hMap,← lowerCommutatorWords_map]
  have hWord : List.ofFn (fun i => axis (J i)) = (List.ofFn J).map axis := by
    simp only [List.map_ofFn,Function.comp_def]
  simp only [weakFluxDerivativeRemainder,hWord,f,
    lowerCommutatorWords,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    commutatorPartitions_eq_filter_length]

theorem weakFluxDerivativeRemainder_aestronglyMeasurable_of_continuous_words {T : ℝ} {n : ℕ}
    (J : Fin (n+1) → Fin 3) (d : Fin 3) {a : SpaceTime → ℝ}
    (ha : ∀ k : List Space, k.length ≤ n+2 →
      ContinuousOn (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' Ioo 0 T))
    (u : List Space → SpaceTime → ℝ)
    (hu : ∀ l : List (Fin 3), l.length ≤ n →
      AEStronglyMeasurable (u (l.map axis)) ((timeMeasure T).prod (volume : Measure Space))) :
    AEStronglyMeasurable (weakFluxDerivativeRemainder J (axis d) a u)
      ((timeMeasure T).prod (volume : Measure Space)) := by
  rw [weakFluxDerivativeRemainder_eq_lowerWords]
  let W := lowerCommutatorWords d (List.ofFn J)
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let I := Ioo (0:ℝ) T
  let F (p : List (Fin 3) × List (Fin 3)) (z : SpaceTime) :=
    u (p.2.map axis) z * orderedDerivative (p.1.map fun i => ((0,axis i) : SpaceTime)) a z
  have hCyl : I ×ˢ (univ : Set Space) = Prod.fst ⁻¹' I := by ext z; simp
  have hPart (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ W) :
      AEStronglyMeasurable (F p) μ := by
    have hp' := lowerCommutatorWords_orders hp
    simp only [List.length_ofFn] at hp'
    let a' := orderedDerivative (p.1.map fun i => ((0,axis i) : SpaceTime)) a
    let O := I ×ˢ (univ : Set Space)
    have hO : MeasurableSet O := measurableSet_Ioo.prod MeasurableSet.univ
    have hCoeff : ContinuousOn a' O := by
      change ContinuousOn a' (I ×ˢ (univ : Set Space))
      rw [hCyl]
      simpa only [a',List.map_map,Function.comp_def] using ha (p.1.map axis) (by rw [List.length_map]; omega)
    have hMeas : Measurable (O.piecewise a' (fun _ => 0)) :=
      hCoeff.measurable_piecewise continuousOn_const hO
    have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ I := by
      change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0:ℝ) T
      rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    have hAE : ∀ᵐ z ∂μ, z ∈ O := by
      apply (Measure.ae_prod_iff_ae_ae hO).2
      exact hTime.mono fun t ht => Eventually.of_forall fun x => ⟨ht,mem_univ x⟩
    have hm : AEStronglyMeasurable a' μ := hMeas.aestronglyMeasurable.congr
      (hAE.mono fun z hz => piecewise_eq_of_mem O a' (fun _ => 0) hz)
    exact (hu p.2 (by omega)).mul hm
  change AEStronglyMeasurable (W.map F).sum μ
  have hSum (s : List (List (Fin 3) × List (Fin 3))) (hs : ∀ p ∈ s, p ∈ W) :
      AEStronglyMeasurable (s.map F).sum μ := by
    induction s with
    | nil =>
      change AEStronglyMeasurable (fun _ : SpaceTime => (0:ℝ)) μ
      exact aestronglyMeasurable_const
    | cons p s ih =>
      simpa only [List.map_cons,List.sum_cons] using
        (hPart p (hs p List.mem_cons_self)).add (ih (fun i hi => hs i (List.mem_cons_of_mem _ hi)))
  exact hSum W (fun _ hp => hp)

theorem weakFluxDerivativeRemainder_aestronglyMeasurable {T : ℝ} {n : ℕ}
    (J : Fin (n+1) → Fin 3) (d : Fin 3) {a : SpaceTime → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Prod.fst ⁻¹' Ioo 0 T))
    (u : List Space → SpaceTime → ℝ)
    (hu : ∀ l : List (Fin 3), l.length ≤ n →
      AEStronglyMeasurable (u (l.map axis)) ((timeMeasure T).prod (volume : Measure Space))) :
    AEStronglyMeasurable (weakFluxDerivativeRemainder J (axis d) a u)
      ((timeMeasure T).prod (volume : Measure Space)) :=
  weakFluxDerivativeRemainder_aestronglyMeasurable_of_continuous_words J d
    (fun k _ => (orderedDerivative_contDiffOn (isOpen_Ioo.preimage continuous_fst) _ ha).continuousOn) u hu

private theorem orderedDerivative_const_lower (l : List Space) (h : l ≠ []) (a : ℝ) :
    orderedDerivative l (fun _ : Space => a) = 0 := by
  induction l with
  | nil => exact (h rfl).elim
  | cons e l ih =>
    cases l with
    | nil =>
      funext x
      simp [orderedDerivative,directional]
    | cons d l =>
      rw [orderedDerivative,ih (by simp)]
      funext x
      simp [directional]

/-- Integrate a measurable slab field whose spatial L² norms are bounded
by a given time L² function. -/
theorem memLp_and_norm_le_of_spatial_slices {T : ℝ} {f : SpaceTime → ℝ}
    {E : Type*} [NormedAddCommGroup E]
    (hf : AEStronglyMeasurable f ((timeMeasure T).prod volume)) (g : TimeL2 T E)
    (h : ∀ᵐ t ∂timeMeasure T, eLpNorm (fun x => f (t,x)) 2 (volume : Measure Space) ≤ ‖g t‖ₑ) :
    MemLp f 2 ((timeMeasure T).prod volume) ∧ lpNorm f 2 ((timeMeasure T).prod volume) ≤ ‖g‖ := by
  have hNorm : eLpNorm f 2 ((timeMeasure T).prod volume) ≤
      eLpNorm (g : ℝ → E) 2 (timeMeasure T) := by
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤),ENNReal.toReal_ofNat]
    apply ENNReal.rpow_le_rpow _ (by norm_num : 0 ≤ (1:ℝ)/2)
    have hm : AEMeasurable (fun z : SpaceTime => ‖f z‖ₑ ^ (2:ℝ))
        ((timeMeasure T).prod (volume : Measure Space)) :=
      (ENNReal.continuous_rpow_const (y := (2:ℝ))).aemeasurable.comp_aemeasurable hf.enorm
    rw [lintegral_prod _ hm]
    apply lintegral_mono_ae
    filter_upwards [h] with t ht
    have hPow := ENNReal.rpow_le_rpow ht (by norm_num : (0:ℝ) ≤ 2)
    simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤),ENNReal.toReal_ofNat,one_div,← ENNReal.rpow_mul,
      show (2:ℝ)⁻¹*2 = 1 by norm_num,ENNReal.rpow_one] using hPow
  have hm : MemLp f 2 ((timeMeasure T).prod volume) := ⟨hf,
    hNorm.trans_lt (Lp.memLp g).eLpNorm_lt_top⟩
  refine ⟨hm,?_⟩
  rw [← toReal_eLpNorm hf,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top hNorm

set_option maxHeartbeats 15000000 in
theorem exists_weakFluxDerivativeRemainder_L2_bound_of_finite_coefficients :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} {n b : ℕ} (hb : 5 ≤ b) (hbn : b ≤ n)
      (J : Fin (n+1) → Fin 3) (d : Fin 3) (a : SpaceTime → ℝ) (aFar : ℝ)
      (u : List Space → SpaceTime → ℝ) (U : List Space → TimeL2 T ScalarL2)
      (A : ℝ → List Space → ScalarL2),
    let I := Ioo (0:ℝ) T
    let R := weakFluxDerivativeRemainder J (axis d) a u
    let τ := timeMeasure T
    (∀ k : List Space, k.length < n+2 →
      DifferentiableOn ℝ (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' I)) →
    (∀ t ∈ I, ContDiff ℝ ∞ (fun x => a (t,x))) →
    HasTimeL2SpatialWeakDerivativesTo n U →
    (∀ᵐ t ∂τ, ∀ l : List (Fin 3), l.length ≤ n →
      (U (l.map axis) t : Space → ℝ) =ᵐ[volume] fun x => u (l.map axis) (t,x)) →
    AEStronglyMeasurable R (τ.prod volume) →
    ∀ {A₀ A₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ᵐ t ∂τ,
        let F (l : List Space) := orderedDerivative l (fun x : Space => a (t,x)-aFar)
        (∀ l : List Space, l.length ≤ n+2 → (A t l : Space → ℝ) =ᵐ[volume] F l) ∧
        HasSpatialWeakDerivativesTo (n+2) (A t) ∧
        (∀ k ≤ b, spatialWordMaximum (A t) k ≤ A₀) ∧
        ∀ k ≤ n+2, spatialWordMaximum (A t) k ≤ A₁) →
    MemLp R 2 (τ.prod volume) ∧
    lpNorm R 2 (τ.prod volume) ≤ (2:ℝ)^(n+2)*C*
      (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U n‖) := by
  obtain ⟨C,hC,hTame⟩ := exists_lowerCommutatorWordSum_bound (K := ℝ) (L := ℝ) (E := ℝ)
  let P := ContinuousLinearMap.mul ℝ ℝ
  refine ⟨C*(‖P‖+1),by positivity,?_⟩
  intro T n b hb hbn J d a aFar u U A I R τ ha hSmoothAll hU hRep hm A₀ A₁ hA₀ hA₁ hA
  let u₀ := timeSpatialWordControl U b
  let u₁ := timeSpatialWordControl U n
  let M := (2:ℝ)^(n+2)*(C*(‖P‖+1))
  let g : TimeL2 T ℝ := M • (A₁ • u₀+A₀ • u₁)
  have hTmem : ∀ᵐ t ∂τ, t ∈ I := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hSlice : ∀ᵐ t ∂τ, eLpNorm (fun x => R (t,x)) 2 (volume : Measure Space) ≤ ‖g t‖ₑ := by
    filter_upwards [hA,hRep,hU.coordinateSlices,hTmem,timeSpatialWordControl_dominates U b,
      timeSpatialWordControl_dominates U n,Lp.coeFn_smul M (A₁ • u₀+A₀ • u₁),
      Lp.coeFn_add (A₁ • u₀) (A₀ • u₁),Lp.coeFn_smul A₁ u₀,Lp.coeFn_smul A₀ u₁]
      with t ht hRaw hWeak hI h₀ h₁ hSc hAdd hLo hHi
    let F (l : List Space) := orderedDerivative l (fun x : Space => a (t,x)-aFar)
    obtain ⟨hRepA,hWeakA,hAlow,hAhigh⟩ := ht
    have hSmooth : ContDiff ℝ ∞ (fun x : Space => a (t,x)) := hSmoothAll t hI
    have hS : ContDiff ℝ ∞ (fun x : Space => a (t,x)-aFar) := hSmooth.sub contDiff_const
    have hF (l : List Space) : ContDiff ℝ ∞ (F l) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hS.contDiffOn)
    let X (l : List Space) := coordinateJetEvaluation l (fun j => U (j.map axis) t)
    have hX : HasSpatialWeakDerivativesTo n X := by
      intro l e hl
      exact coordinateJetEvaluation_weakDerivative_of_length _ l e
        (fun j hLen i => hWeak j (by simpa only [hLen] using hl) i)
    have hAxis (l : List (Fin 3)) : X (l.map axis) = U (l.map axis) t :=
      coordinateJetEvaluation_map_axis l _
    have hMax (k : ℕ) : spatialWordMaximum X k = spatialWordMaximum (fun l => U l t) k := by
      simp only [spatialWordMaximum,hAxis]
    let W := lowerCommutatorWords d (List.ofFn J)
    let B := (W.map (fun p x => P (F (p.1.map axis) x) (X (p.2.map axis) x))).sum
    have hEq : (fun x => R (t,x)) =ᵐ[volume] B := by
      have hu : ∀ᵐ x ∂(volume : Measure Space), ∀ k : List (Fin 3), k.length ≤ n →
          U (k.map axis) t x = u (k.map axis) (t,x) :=
        ae_all_iff.mpr (fun k => by
          by_cases hk : k.length ≤ n
          · exact (hRaw k hk).mono fun _ hx _ => hx
          · exact Eventually.of_forall fun _ hn => (hk hn).elim)
      filter_upwards [hu] with x hx
      change weakFluxDerivativeRemainder J (axis d) a u (t,x) = B x
      rw [weakFluxDerivativeRemainder_eq_lowerWords]
      have hSum (s : List (List (Fin 3) × List (Fin 3)))
          {Y : (List (Fin 3) × List (Fin 3)) → SpaceTime → ℝ}
          {Z : (List (Fin 3) × List (Fin 3)) → Space → ℝ}
          (he : ∀ p ∈ s, Y p (t,x) = Z p x) : (s.map Y).sum (t,x) = (s.map Z).sum x := by
        induction s with
        | nil => rfl
        | cons p s ih =>
          simp only [List.map_cons,List.sum_cons,Pi.add_apply,he p (List.mem_cons_self ..),
            ih (fun j hj => he j (List.mem_cons_of_mem _ hj))]
      apply hSum W
      intro p hp
      have hpOrd := lowerCommutatorWords_orders hp
      simp only [List.length_ofFn] at hpOrd
      have h₁p : p.1.map axis ≠ [] := by
        intro h
        have hLen := congrArg List.length h
        simp only [List.length_map,List.length_nil] at hLen
        omega
      have hFa : F (p.1.map axis) x =
          orderedDerivative (p.1.map fun i => ((0,axis i) : SpaceTime)) a (t,x) := by
        rw [show F (p.1.map axis) x = _ from orderedDerivative_sub isOpen_univ _
          hSmooth.contDiffOn contDiffOn_const (mem_univ x)]
        simp only [orderedDerivative_const_lower _ h₁p,Pi.zero_apply,sub_zero]
        have hWord := orderedFluxSlice_eq_of_differentiable_words isOpen_Ioo hI (p.1.map axis)
          (fun k hk => ha k (by rw [List.length_map] at hk; omega))
        rw [hWord,List.map_map,Function.comp_def]
      rw [hAxis,hx _ (by omega),hFa]
      exact mul_comm _ _
    have hSliceBound {ε : ℝ} (hε : 0 < ε) :
        eLpNorm (fun x => R (t,x)) 2 (volume : Measure Space) ≤
          ENNReal.ofReal (M*max (A₁*(u₀ t+ε)) (A₀*u₁ t)) := by
      have hIneq := hTame F (A t) X hF (fun l i x => rfl) (List.ofFn J) d b hb
        (by simpa only [List.length_ofFn] using Nat.lt_succ_of_le hbn)
        (by simpa only [List.length_ofFn,Nat.add_assoc] using hRepA)
        (by simpa only [List.length_ofFn,Nat.add_assoc] using fun l hl e => hWeakA l e hl)
        (by simpa only [List.length_ofFn,Nat.add_one_sub_one] using fun l hl e => hX l e hl)
        hA₀ (add_pos_of_nonneg_of_pos h₀.1 hε) hAlow
        (fun k hk => (hMax k).trans_le ((h₀.2 k hk).trans (le_add_of_nonneg_right hε.le)))
        (by simpa only [List.length_ofFn,Nat.add_assoc] using hAhigh)
        (by simpa only [List.length_ofFn,Nat.add_one_sub_one] using
          fun k hk => (hMax k).trans_le (h₁.2 k hk)) P
      simp only [List.length_ofFn,Nat.add_assoc] at hIneq
      rw [eLpNorm_congr_ae hEq,← Lp.enorm_toLp hIneq.1,← ofReal_norm,Lp.norm_toLp]
      apply ENNReal.ofReal_le_ofReal
      rw [toReal_eLpNorm hIneq.1.1]
      refine hIneq.2.trans ?_
      have hMax₀ : 0 ≤ max (A₁*(u₀ t+ε)) (A₀*u₁ t) :=
        (mul_nonneg hA₀.le h₁.1).trans (le_max_right _ _)
      have hConst : (2:ℝ)^(n+2)*(C*‖P‖) ≤ M := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC.le) (by positivity)
      change (2:ℝ)^(n+2)*(C*‖P‖*max (A₁*(u₀ t+ε)) (A₀*u₁ t)) ≤
        M*max (A₁*(u₀ t+ε)) (A₀*u₁ t)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hConst hMax₀
    let ε (j : ℕ) : ℝ := 1/((j:ℝ)+1)
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hLim : Tendsto (fun j => M*max (A₁*(u₀ t+ε j)) (A₀*u₁ t)) atTop
        (𝓝 (M*max (A₁*u₀ t) (A₀*u₁ t))) := by
      simpa only [add_zero] using
        ((((tendsto_const_nhds (x := u₀ t)).add hε).const_mul A₁).max tendsto_const_nhds).const_mul M
    have hFin := ge_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLim)
      (fun j => hSliceBound (show 0 < ε j by dsimp only [ε]; positivity))
    have hg : g t = M*(A₁*u₀ t+A₀*u₁ t) := by
      change (M • (A₁ • u₀+A₀ • u₁)) t = _
      rw [hSc]
      change M*((A₁ • u₀+A₀ • u₁) t) = _
      rw [hAdd]
      change M*((A₁ • u₀) t+(A₀ • u₁) t) = _
      rw [hLo,hHi]
      rfl
    have hg₀ : 0 ≤ M*(A₁*u₀ t+A₀*u₁ t) :=
      mul_nonneg (by dsimp only [M]; positivity)
        (add_nonneg (mul_nonneg hA₁ h₀.1) (mul_nonneg hA₀.le h₁.1))
    rw [hg,← ofReal_norm,Real.norm_of_nonneg hg₀]
    exact hFin.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (mul_nonneg hA₀.le h₁.1))
        (le_add_of_nonneg_left (mul_nonneg hA₁ h₀.1))) (by dsimp only [M]; positivity)))
  obtain ⟨hMem,hNorm⟩ := memLp_and_norm_le_of_spatial_slices hm g hSlice
  refine ⟨hMem,hNorm.trans ?_⟩
  rw [show ‖g‖ = M*‖A₁ • u₀+A₀ • u₁‖ by
    rw [show g = M • (A₁ • u₀+A₀ • u₁) by rfl,norm_smul,
      Real.norm_of_nonneg (by dsimp only [M]; positivity)]]
  apply mul_le_mul_of_nonneg_left _ (by dsimp only [M]; positivity)
  simpa only [norm_smul,Real.norm_of_nonneg hA₁,Real.norm_of_nonneg hA₀.le] using
    norm_add_le (A₁ • u₀) (A₀ • u₁)

set_option maxHeartbeats 15000000 in
theorem exists_weakFluxDerivativeRemainder_L2_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} {n b : ℕ} (hb : 5 ≤ b) (hbn : b ≤ n)
      (J : Fin (n+1) → Fin 3) (d : Fin 3) (a : SpaceTime → ℝ) (aFar : ℝ)
      (u : List Space → SpaceTime → ℝ) (U : List Space → TimeL2 T ScalarL2)
      (A : ℝ → List Space → ScalarL2),
    let I := Ioo (0:ℝ) T
    let R := weakFluxDerivativeRemainder J (axis d) a u
    let τ := timeMeasure T
    ContDiffOn ℝ ∞ a (Prod.fst ⁻¹' I) →
    HasTimeL2SpatialWeakDerivativesTo n U →
    (∀ᵐ t ∂τ, ∀ l : List (Fin 3), l.length ≤ n →
      (U (l.map axis) t : Space → ℝ) =ᵐ[volume] fun x => u (l.map axis) (t,x)) →
    AEStronglyMeasurable R (τ.prod volume) →
    ∀ {A₀ A₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ᵐ t ∂τ,
        let F (l : List Space) := orderedDerivative l (fun x : Space => a (t,x)-aFar)
        (∀ l : List Space, l.length ≤ n+2 → (A t l : Space → ℝ) =ᵐ[volume] F l) ∧
        HasSpatialWeakDerivativesTo (n+2) (A t) ∧
        (∀ k ≤ b, spatialWordMaximum (A t) k ≤ A₀) ∧
        ∀ k ≤ n+2, spatialWordMaximum (A t) k ≤ A₁) →
    MemLp R 2 (τ.prod volume) ∧
    lpNorm R 2 (τ.prod volume) ≤ (2:ℝ)^(n+2)*C*
      (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U n‖) := by
  obtain ⟨C,hC,hBound⟩ := exists_weakFluxDerivativeRemainder_L2_bound_of_finite_coefficients
  refine ⟨C,hC,?_⟩
  intro T n b hb hbn J d a aFar u U A I R τ ha
  refine hBound hb hbn J d a aFar u U A (fun k _ => ?_) (fun t ht => ?_)
  · exact (orderedDerivative_contDiffOn (isOpen_Ioo.preimage continuous_fst) _ ha).differentiableOn (by simp)
  · apply contDiffOn_univ.mp
    exact ha.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)

set_option maxHeartbeats 11000000 in
theorem weakFluxDerivativeRemainder_L2_bound_of_uniform {T A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {n : ℕ}
    (J : Fin (n+1) → Fin 3) (d : Fin 3) (a : SpaceTime → ℝ) (u : List Space → SpaceTime → ℝ) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let v (l : List (Fin 3)) := orderedDerivative (l.map fun i => ((0,axis i) : SpaceTime)) a
    (∀ l : List (Fin 3), l.length ≤ n+2 →
      AEStronglyMeasurable (v l) μ ∧ ∀ᵐ z ∂μ, ‖v l z‖ ≤ A) →
    (∀ l : List (Fin 3), l.length ≤ n →
      MemLp (u (l.map axis)) 2 μ ∧ lpNorm (u (l.map axis)) 2 μ ≤ B) →
    let R := weakFluxDerivativeRemainder J (axis d) a u
    MemLp R 2 μ ∧ lpNorm R 2 μ ≤ (2:ℝ)^(n+2)*A*B := by
  intro μ v hv hu R
  let W := lowerCommutatorWords d (List.ofFn J)
  let F (p : List (Fin 3) × List (Fin 3)) (z : SpaceTime) := u (p.2.map axis) z*v p.1 z
  have hF (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ W) :
      MemLp (F p) 2 μ ∧ lpNorm (F p) 2 μ ≤ A*B := by
    have hLengths := lowerCommutatorWords_orders hp
    simp only [List.length_ofFn] at hLengths
    obtain ⟨m₁,h₁⟩ := hv p.1 (by omega)
    obtain ⟨m₂,h₂⟩ := hu p.2 (by omega)
    let G (z : SpaceTime) := A*‖u (p.2.map axis) z‖
    have hG : MemLp G 2 μ := m₂.norm.const_mul A
    have mF : AEStronglyMeasurable (F p) μ := m₂.1.mul m₁
    have hDom : ∀ᵐ z ∂μ, ‖F p z‖ ≤ ‖G z‖ := by
      filter_upwards [h₁] with z hz
      rw [show ‖G z‖ = A*‖u (p.2.map axis) z‖ from Real.norm_of_nonneg (by dsimp only [G]; positivity)]
      simp only [F,norm_mul]
      exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_comm _ _)
    refine ⟨hG.mono mF hDom,?_⟩
    have hLp : lpNorm (F p) 2 μ ≤ lpNorm G 2 μ := by
      rw [← toReal_eLpNorm mF,← toReal_eLpNorm hG.1]
      exact ENNReal.toReal_mono hG.eLpNorm_ne_top (eLpNorm_mono_ae hDom)
    have hGnorm : lpNorm G 2 μ = A*lpNorm (u (p.2.map axis)) 2 μ := by
      change lpNorm (A • fun z => ‖u (p.2.map axis) z‖) 2 μ = _
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hA,lpNorm_norm m₂.1]
    exact hLp.trans (hGnorm.trans_le (mul_le_mul_of_nonneg_left h₂ hA))
  have hS (L : List (List (Fin 3) × List (Fin 3)))
      (hL : ∀ v ∈ L, MemLp (F v) 2 μ ∧ lpNorm (F v) 2 μ ≤ A*B) :
      MemLp (L.map F).sum 2 μ ∧ lpNorm (L.map F).sum 2 μ ≤ (L.length:ℝ)*(A*B) := by
    induction L with
    | nil => simp
    | cons x L ih =>
      have h₀ := hL x (List.mem_cons_self ..)
      have h₁ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      refine ⟨h₀.1.add h₁.1,(lpNorm_add_le h₀.1 (by norm_num)).trans ?_⟩
      linarith only [h₀.2,h₁.2]
  have hLen : (W.length:ℝ) ≤ (2:ℝ)^(n+2) := by
    exact_mod_cast (show W.length ≤ 2^(n+2) by
      simpa only [W,List.length_ofFn,Nat.add_assoc] using lowerCommutatorWords_length d (List.ofFn J))
  change MemLp (weakFluxDerivativeRemainder J (axis d) a u) 2 μ ∧
    lpNorm (weakFluxDerivativeRemainder J (axis d) a u) 2 μ ≤ _
  rw [weakFluxDerivativeRemainder_eq_lowerWords]
  exact ⟨(hS W hF).1,(hS W hF).2.trans ((mul_le_mul_of_nonneg_right hLen (mul_nonneg hA hB)).trans_eq
    (mul_assoc _ _ _).symm)⟩

set_option maxHeartbeats 11500000 in
theorem weakAcousticFluxRemainder_L2_bounds {T K : ℝ} {n : ℕ}
    (J : Fin (n+1) → Fin 3) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (U : List Space → Variables ℝ) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let R (d : Fin 3) := weakFluxDerivativeRemainder J (axis d)
    let cp (d : Fin 3) := R d (fun z => c z^3) (fun l => (U l).p)
    let vq (d i : Fin 3) := R d (fun z => v z i) (fun l z => (U l).q z i)
    let iq (d : Fin 3) := R d (fun z => (c z)⁻¹) (fun l z => (U l).q z d)
    let vp (d : Fin 3) := R d (fun z => v z d) (fun l => (U l).p)
    (∀ d, MemLp (cp d) 2 μ ∧ lpNorm (cp d) 2 μ ≤ K) →
    (∀ d i, MemLp (vq d i) 2 μ ∧ lpNorm (vq d i) 2 μ ≤ K) →
    (∀ d, MemLp (iq d) 2 μ ∧ lpNorm (iq d) 2 μ ≤ K) →
    (∀ d, MemLp (vp d) 2 μ ∧ lpNorm (vp d) 2 μ ≤ K) →
    let H (z : SpaceTime) := WithLp.toLp 2 (fun d => scalarFluxDerivativeRemainder J d c v U z)
    let e := ∑ d : Fin 3, vectorFluxDerivativeRemainder J d d c v U
    (MemLp H 2 μ ∧ lpNorm H 2 μ ≤ 12*K) ∧ (MemLp e 2 μ ∧ lpNorm e 2 μ ≤ 6*K) := by
  intro μ R cp vq iq vp hcp hvq hiq hvp H e
  have hSum {E : Type} [NormedAddCommGroup E] (F : Fin 3 → SpaceTime → E) {C : ℝ}
      (hF : ∀ d, MemLp (F d) 2 μ ∧ lpNorm (F d) 2 μ ≤ C) :
      MemLp (∑ d, F d) 2 μ ∧ lpNorm (∑ d, F d) 2 μ ≤ 3*C := by
    refine ⟨memLp_finsetSum' _ fun d _ => (hF d).1,?_⟩
    calc
      _ ≤ ∑ d, lpNorm (F d) 2 μ := lpNorm_sum_le (fun d _ => (hF d).1) (by norm_num)
      _ ≤ ∑ _ : Fin 3, C := Finset.sum_le_sum (fun d _ => (hF d).2)
      _ = _ := by simp [nsmul_eq_mul]
  have hSub (f g : SpaceTime → ℝ) {P Q : ℝ}
      (hf : MemLp f 2 μ ∧ lpNorm f 2 μ ≤ P)
      (hg : MemLp g 2 μ ∧ lpNorm g 2 μ ≤ Q) :
      MemLp (f-g) 2 μ ∧ lpNorm (f-g) 2 μ ≤ P+Q :=
    ⟨hf.1.sub hg.1,(lpNorm_sub_le hf.1 (by norm_num)).trans (add_le_add hf.2 hg.2)⟩
  let G (d : Fin 3) := scalarFluxDerivativeRemainder J d c v U
  have hG (d : Fin 3) : MemLp (G d) 2 μ ∧ lpNorm (G d) 2 μ ≤ 4*K := by
    change MemLp (cp d-∑ i, vq d i) 2 μ ∧ lpNorm (cp d-∑ i, vq d i) 2 μ ≤ 4*K
    have hV := hSum (E := ℝ) (vq d) (C := K) (hvq d)
    obtain ⟨hMem,hBound⟩ := hSub _ _ (hcp d) hV
    exact ⟨hMem,hBound.trans_eq (by ring)⟩
  let W (d : Fin 3) (z : SpaceTime) := G d z • axis d
  have hW (d : Fin 3) : MemLp (W d) 2 μ ∧ lpNorm (W d) 2 μ ≤ 4*K := by
    let P := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis d)
    have hMem : MemLp (W d) 2 μ := P.comp_memLp' (hG d).1
    have hNorm : (fun z => ‖W d z‖) = fun z => ‖G d z‖ := by
      funext z
      simp [W,norm_smul,axis]
    refine ⟨hMem,?_⟩
    rw [← lpNorm_norm hMem.1,hNorm,lpNorm_norm (hG d).1.1]
    exact (hG d).2
  have hH : H = ∑ d : Fin 3, W d := by
    funext z
    rw [Finset.sum_apply]
    simpa only [W,G,H,axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (H z)).symm
  constructor
  · rw [hH]
    obtain ⟨hMem,hBound⟩ := hSum (E := Space) W (C := 4*K) hW
    exact ⟨hMem,hBound.trans_eq (by ring)⟩
  · let F (d : Fin 3) := vectorFluxDerivativeRemainder J d d c v U
    have hF (d : Fin 3) : MemLp (F d) 2 μ ∧ lpNorm (F d) 2 μ ≤ 2*K := by
      change MemLp (iq d-vp d) 2 μ ∧ lpNorm (iq d-vp d) 2 μ ≤ 2*K
      exact ⟨(hSub _ _ (hiq d) (hvp d)).1,(hSub _ _ (hiq d) (hvp d)).2.trans_eq (by ring)⟩
    obtain ⟨hMem,hBound⟩ := hSum (E := ℝ) F (C := 2*K) hF
    exact ⟨hMem,hBound.trans_eq (by ring)⟩

end ChaplyginBlowup.Acoustic
