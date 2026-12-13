import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.WeakFourierRealTrace
import ChaplyginBlowup.WeakFourierTimeL2
import ChaplyginBlowup.SlabSpatialWeakDerivative
import ChaplyginBlowup.SeedGevreyWordProducts

/-! The weighted physical solution has velocity u+q and sound c²p.
The two closed time traces therefore combine in the same physical
Sobolev norm, with the original zero sound trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 7500000 in
theorem exists_weightedPhysicalTrace_spatialJets {T : ℝ} (hT : 0 < T) (n : ℕ)
    {u q : SpaceTime → Space} {σ : SpaceTime → ℝ}
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (U []) t x = u (t,x))
    (hW₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (W []) t x = energyPairMap (σ (t,x),q (t,x))) :
    ∃ Z : List Space → Trace T EnergySpace,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => Z l t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le (Z []) t x = energyPairMap (σ (t,x),u (t,x)+q (t,x))) ∧
      (W [] (leftEndpoint hT.le) = 0 → acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0) ∧
      ∀ l (t : Icc (0:ℝ) T), ‖Z l t‖ ≤ ‖W l t‖+‖acousticVectorInsert‖*‖U l t‖ := by
  let I := Icc (0:ℝ) T
  let V (l : List Space) := acousticVectorInsert.compLeftContinuous ℝ I (U l)
  let Z (l : List Space) := W l+V l
  have hV (t : I) : HasSpatialWeakDerivativesTo n (fun l => V l t) :=
    fun l e hl => (hU t l e hl).compLpL (energyPairMap.comp (inr ℝ ℝ Space))
  refine ⟨Z,fun t l e hl => (hW t l e hl).add (hV t l e hl),?_,?_,?_⟩
  · filter_upwards [hU₀,hW₀] with t hu hw
    let s := projIcc 0 T hT.le t
    have hV₀ : ∀ᵐ x ∂(volume : Measure Space), V [] s x = energyPairMap (0,U [] s x) :=
      (energyPairMap.comp (inr ℝ ℝ Space)).coeFn_compLpL (U [] s)
    filter_upwards [hu,hw,hV₀,Lp.coeFn_add (W [] s) (V [] s)] with x hu' hw' hv' hsum
    change Z [] s x = _
    change U [] s x = _ at hu'
    change W [] s x = _ at hw'
    change Z [] s x = W [] s x+V [] s x at hsum
    rw [hsum,hw',hv',hu',← map_add,Prod.mk_add_mk,add_zero,add_comm (q (t,x))]
  · intro hZero
    change acousticScalarL2 (W [] (leftEndpoint hT.le)+
      acousticVectorInsert (U [] (leftEndpoint hT.le))) = 0
    rw [hZero,show (0:EnergySpace) = acousticScalarInsert 0 from (map_zero acousticScalarInsert).symm,
      acousticScalarL2_insert]
  · intro l t
    change ‖W l t+acousticVectorInsert (U l t)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add le_rfl (acousticVectorInsert.le_opNorm _))


set_option maxHeartbeats 6800000 in
theorem exists_weightedPhysicalFourierTrace {T M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (Z : List Space → Trace T EnergySpace)
    (hZ : ∀ t, HasSpatialWeakDerivativesTo n (fun l => Z l t))
    (hB : ∀ j ≤ n, ∀ (w : Fin j → Fin 3) (t : Icc (0:ℝ) T),
      ‖Z (List.ofFn (fun i => axis (w i))) t‖ ≤ M) :
    let P := WithLp.fstL 2 ℝ ℝ Space
    let V (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space)
    let A (L : AcousticFibre →L[ℝ] ℝ) := (Complex.ofRealCLM.comp L).compLpL 2 (volume : Measure Space)
    ∃ (f : Trace T Sobolev.SpatialL2) (g : Fin 3 → Trace T Sobolev.SpatialL2),
      (∀ t, Sobolev.IsWeightedTransform n (A P (Z [] t)) (f t)) ∧
      (∀ i t, Sobolev.IsWeightedTransform n (A (V i) (Z [] t)) (g i t)) ∧
      ‖f‖+(∑ i, ‖g i‖) ≤ (2:ℝ)^n*(‖A P‖+∑ i, ‖A (V i)‖)*M := by
  intro P V A
  obtain ⟨f,hf,hfRep⟩ := Sobolev.exists_weightedTransform_trace_of_real_component hM n P Z hZ hB
  have h (i : Fin 3) := Sobolev.exists_weightedTransform_trace_of_real_component hM n (V i) Z hZ hB
  choose g hg hgRep using h
  refine ⟨f,g,hfRep,hgRep,?_⟩
  have hSum : (∑ i : Fin 3, ‖g i‖) ≤ ∑ i : Fin 3, (2:ℝ)^n*(‖A (V i)‖*M) :=
    Finset.sum_le_sum (fun i _ => hg i)
  calc
    _ ≤ (2:ℝ)^n*(‖A P‖*M)+(∑ i : Fin 3, (2:ℝ)^n*(‖A (V i)‖*M)) :=
      add_le_add hf hSum
    _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul,← mul_add,← add_mul]; ring

/-- Sum the norms of all derivatives up to the given order in their
actual trace or time L² space. -/
def spatialWordNormSum {E : Type*} [NormedAddCommGroup E] (U : List Space → E) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), Seed.coordinateWordSum (fun l => ‖U (l.map axis)‖) j

theorem spatialWordNormSum_nonneg {E : Type*} [NormedAddCommGroup E] (U : List Space → E) (m : ℕ) :
    0 ≤ spatialWordNormSum U m :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem spatialWordNormSum_monotone {E : Type*} [NormedAddCommGroup E] (U : List Space → E) :
    Monotone (spatialWordNormSum U) := by
  intro i j h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem norm_coordinateWord_le_spatialWordNormSum {E : Type*} [NormedAddCommGroup E]
    (U : List Space → E) {j m : ℕ} (h : j ≤ m) (I : Fin j → Fin 3) :
    ‖U ((List.ofFn I).map axis)‖ ≤ spatialWordNormSum U m := by
  calc
    _ ≤ Seed.coordinateWordSum (fun l => ‖U (l.map axis)‖) j :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ I)
    _ ≤ _ := Finset.single_le_sum
      (f := fun k => Seed.coordinateWordSum (fun l => ‖U (l.map axis)‖) k)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

set_option maxHeartbeats 7000000 in
theorem spatialWordNormSum_traceToLp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) (U : List Space → Trace T E) (m : ℕ) :
    spatialWordNormSum (fun l => traceToLp hT (U l)) m ≤ Real.sqrt T*spatialWordNormSum U m := by
  have hOp : ‖(traceToLp hT : Trace T E →L[ℝ] TimeL2 T E)‖ ≤ Real.sqrt T := by
    unfold traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  simp only [spatialWordNormSum,Seed.coordinateWordSum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun I _ =>
    (traceToLp hT).le_of_opNorm_le hOp (U ((List.ofFn I).map axis))

set_option maxHeartbeats 9500000 in
theorem exists_weightedPhysicalFourierTrace_of_wordNormSum {T : ℝ} (hT : 0 < T) (n : ℕ)
    {u q : SpaceTime → Space} {σ : SpaceTime → ℝ}
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (U []) t x = u (t,x))
    (hW₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (W []) t x = energyPairMap (σ (t,x),q (t,x))) :
    let P := WithLp.fstL 2 ℝ ℝ Space
    let V (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space)
    let A (L : AcousticFibre →L[ℝ] ℝ) := (Complex.ofRealCLM.comp L).compLpL 2 (volume : Measure Space)
    let M := spatialWordNormSum W n+‖acousticVectorInsert‖*spatialWordNormSum U n
    ∃ (Z : List Space → Trace T EnergySpace) (f : Trace T Sobolev.SpatialL2)
      (g : Fin 3 → Trace T Sobolev.SpatialL2),
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le (Z []) t x = energyPairMap (σ (t,x),u (t,x)+q (t,x))) ∧
      (W [] (leftEndpoint hT.le) = 0 → acousticScalarL2 (Z [] (leftEndpoint hT.le)) = 0) ∧
      (∀ t, Sobolev.IsWeightedTransform n (A P (Z [] t)) (f t)) ∧
      (∀ i t, Sobolev.IsWeightedTransform n (A (V i) (Z [] t)) (g i t)) ∧
      ‖f‖+(∑ i, ‖g i‖) ≤ (2:ℝ)^n*(‖A P‖+∑ i, ‖A (V i)‖)*M := by
  intro P V A M
  obtain ⟨Z,hZ,hRep,hInit,hLp⟩ := exists_weightedPhysicalTrace_spatialJets hT n U W hU hW hU₀ hW₀
  have hM : 0 ≤ M := add_nonneg (spatialWordNormSum_nonneg W n)
    (mul_nonneg (norm_nonneg acousticVectorInsert) (spatialWordNormSum_nonneg U n))
  have hSlice (j : ℕ) (hj : j ≤ n) (I : Fin j → Fin 3) (t : Icc (0:ℝ) T) :
      ‖Z (List.ofFn (fun i => axis (I i))) t‖ ≤ M := by
    let l := (List.ofFn I).map axis
    have hEq : List.ofFn (fun i => axis (I i)) = l := by
      simp only [l,List.map_ofFn,Function.comp_def]
    rw [hEq]
    exact (hLp l t).trans (add_le_add
      ((ContinuousMap.norm_coe_le_norm (W l) t).trans (norm_coordinateWord_le_spatialWordNormSum W hj I))
      (mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_coe_le_norm (U l) t).trans (norm_coordinateWord_le_spatialWordNormSum U hj I))
        (norm_nonneg _)))
  obtain ⟨f,g,hF,hG,hNorm⟩ := exists_weightedPhysicalFourierTrace hM n Z hZ hSlice
  exact ⟨Z,f,g,hRep,hInit,hF,hG,hNorm⟩

set_option maxHeartbeats 14200000 in
/-- Read the actual time-L² Fourier Sobolev norm of a real displacement
or material velocity from its physical weak coordinate derivatives. -/
theorem exists_weightedPhysicalVector_timeL2_of_wordNormSum {T : ℝ} (n : ℕ)
    (U : List Space → HilbertSpatialL2 (TimeL2 T Space)) (hU : HasSpatialWeakDerivativesTo n U)
    {u : SpaceTime → Space}
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (U []) t x = u (t,x)) :
    let L (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    ∃ (F G : Fin 3 → TimeL2 T Sobolev.SpatialL2),
      (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), F i t x = ((u (t,x) i : ℝ):ℂ)) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, Sobolev.IsWeightedTransform n (F i t) (G i t)) ∧
      (∑ i, ‖G i‖) ≤ (2:ℝ)^n*(∑ i, ‖L i‖)*spatialWordNormSum U n := by
  intro L
  let τ := timeMeasure T
  let μ := (volume : Measure Space)
  let A := slabSpatialSlices T
  let V (l : List Space) := A.symm (U l)
  let Q (i : Fin 3) := (L i).compLpL 2 μ
  let W (i : Fin 3) (l : List Space) := (Q i).compLpL 2 τ (V l)
  have hV : HasTimeL2SpatialWeakDerivativesTo n V := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [V,A,LinearIsometryEquiv.apply_symm_apply] using hU l e hl
  have hW (i : Fin 3) : HasTimeL2SpatialWeakDerivativesTo n (W i) :=
    hV.map (Q i) (fun _ _ _ h => h.compLpL (L i))
  choose G hG hNorm using fun i => Sobolev.exists_weightedTransform_timeL2_of_weakCoordinateJets n (W i) (hW i)
  refine ⟨fun i => W i [],G,?_,hG,?_⟩
  · intro i
    filter_upwards [hU₀,(Q i).coeFn_compLpL (V [])] with t ht hW₀
    change W i [] t = Q i (V [] t) at hW₀
    rw [hW₀]
    filter_upwards [ht,(L i).coeFn_compLpL (V [] t)] with x hx hQ
    change V [] t x = u (t,x) at hx
    change Q i (V [] t) x = L i (V [] t x) at hQ
    rw [hQ,hx]
    rfl
  · let M := spatialWordNormSum U n
    have hM : 0 ≤ M := spatialWordNormSum_nonneg U n
    have hPoint (i : Fin 3) (k : ℕ) (hk : k ≤ n) (I : Fin k → Fin 3) :
        ‖W i (List.ofFn (fun j => axis (I j)))‖ ≤ ‖L i‖*M := by
      let l := (List.ofFn I).map axis
      have hEq : List.ofFn (fun j => axis (I j)) = l := by
        simp only [l,List.map_ofFn,Function.comp_def]
      have hQ : ‖(Q i).compLpL 2 τ‖ ≤ ‖L i‖ :=
        ((Q i).norm_compLpL_le (p := 2) (μ := τ)).trans ((L i).norm_compLpL_le (p := 2) (μ := μ))
      rw [hEq]
      calc
        ‖W i l‖ ≤ ‖L i‖*‖V l‖ := ((Q i).compLpL 2 τ).le_of_opNorm_le hQ _
        _ ≤ ‖L i‖*M := mul_le_mul_of_nonneg_left
          (((A.symm.norm_map _).le).trans (norm_coordinateWord_le_spatialWordNormSum U hk I))
          (norm_nonneg _)
    have hBinom : (∑ k ∈ Finset.range (n+1), (n.choose k:ℝ)*(3:ℝ)^k) = (4:ℝ)^n := by
      have h := add_pow (3:ℝ) 1 n
      simpa only [show (3:ℝ)+1 = 4 by norm_num,one_pow,mul_one,one_mul,mul_comm] using h.symm
    have hGBound (i : Fin 3) : ‖G i‖ ≤ (2:ℝ)^n*(‖L i‖*M) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [hNorm i]
      calc
        _ ≤ ∑ k ∈ Finset.range (n+1), (n.choose k:ℝ)*((3:ℝ)^k*(‖L i‖*M)^2) := by
          apply Finset.sum_le_sum
          intro k hk
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          calc
            _ ≤ ∑ _ : Fin k → Fin 3, (‖L i‖*M)^2 := Finset.sum_le_sum fun I _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hPoint i k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) I) 2
            _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
              nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        _ = (∑ k ∈ Finset.range (n+1), (n.choose k:ℝ)*(3:ℝ)^k)*(‖L i‖*M)^2 := by
          simp only [Finset.sum_mul,mul_assoc]
        _ = _ := by
          have hFour : (4:ℝ)^n = (2:ℝ)^(n*2) := by
            rw [Nat.mul_comm n 2,pow_mul]
            norm_num
          rw [hBinom,hFour,pow_mul,mul_pow]
          ring
    calc
      _ ≤ ∑ i : Fin 3, (2:ℝ)^n*(‖L i‖*M) := Finset.sum_le_sum (fun i _ => hGBound i)
      _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul]; ring

end ChaplyginBlowup.Acoustic
