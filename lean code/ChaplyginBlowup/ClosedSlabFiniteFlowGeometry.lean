import ChaplyginBlowup.ClosedSlabCompleteFlowTameBound
import ChaplyginBlowup.ClosedSlabFlowPhysicalComposition
import ChaplyginBlowup.FiniteCompleteFlowSobolevAtBothOrders

/-! The two physical Sobolev orders of the actual forward and backward
flow are bounded by the original polynomial and cubic-log factors. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open Sobolev TimeSobolev EulerContinuousTimeIntegral

theorem completeFlow_finiteVelocitySobolevInput_of_timeField
    {T : ℝ} (hT : 0 < T) {v : SpaceTime → Space}
    (Ftime : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, Ftime.field t x = v (t,x))
    (m : ℕ) {c γ : SpaceTime → ℝ}
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space), Γ [] t x = γ (t,x))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) :
    let I := Icc (0:ℝ) T
    let N := (3:ℝ)^(m+1)*weightedInverseBackgroundSobolevNorm m G Γ E
    let D (u : ℝ) := ∑ k : Fin (m+1), lpNorm
      (iteratedFDeriv ℝ (k.val+1) (fun x => v (u,x))) 2 volume
    (∀ j ≤ m+1, ∀ t : I, MemLp (iteratedFDeriv ℝ j (fun x => v (t,x)))
      2 (volume : Measure Space) ∧ lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ N) ∧
    (∫ u in I, D u) ≤ T*((m+1:ℕ):ℝ)*N ∧
    ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ i ≤ m, ∀ (t : I) x,
      ‖iteratedFDeriv ℝ i (fun y => v (t,y)) x‖ ≤ B i := by
  intro I N D
  let S := I ×ˢ (univ : Set Space)
  have hVs (t : I) : ContDiff ℝ ∞ (fun x => v (t,x)) :=
    (funext (hAX t)) ▸ Ftime.smooth t
  have background := pressureBackground_derivative_norms_of_SobolevTrace m G Γ E
    hG hΓ hG₀ hΓ₀ hVs hc hγ
  have hDerivative (j : ℕ) (hj : j ≤ m+1) (t : I) :
      MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ N :=
    (background.2 t).1 j hj
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have hCont (j : ℕ) : ContinuousOn (fun z : SpaceTime =>
      iteratedFDeriv ℝ j (fun x => v (z.1,x)) z.2) S :=
    continuousOn_spatialJets_of_timeField hT.le Ftime hAX j
  have hInt : IntegrableOn D I := integrable_finsetSum (Finset.univ : Finset (Fin (m+1)))
    fun j _ => integrable_lpNorm_slice (memLp_of_uniform_spatial_slices_on_slab
      volume (hCont (j.val+1)) (hDerivative (j.val+1) j.isLt))
  have hBound (u : I) : D u ≤ ((m+1:ℕ):ℝ)*N := calc
    _ ≤ ∑ _j : Fin (m+1), N := sum_le_sum fun j _ => (hDerivative (j.val+1) j.isLt u).2
    _ = _ := by simp
  have hTime : (∫ u in I, D u) ≤ T*((m+1:ℕ):ℝ)*N := calc
    _ ≤ ∫ _ in I, ((m+1:ℕ):ℝ)*N := setIntegral_mono_on hInt
      (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc (fun u hu => hBound ⟨u,hu⟩)
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hT.le),sub_zero,mul_assoc]
  let f (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hf (t : I) : ContDiff ℝ ∞ (f t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hVs t))
  have hWords : HasContinuousBoundedSpatialDerivativesTo m f :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G f hf hG hG₀
  have hVWords : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => v (t,x)) :=
    hWords.map (WithLp.sndL 2 ℝ ℝ Space) hf
  exact ⟨hDerivative,hTime,exists_uniform_iteratedFDeriv_bounds_of_slab_trace m hVs hVWords⟩

/-- The single high norm in the flow and in the Piola matrix is the
background from supplement (3.72), measured on the physical velocity. The
bound holds for both orders of the two times. -/
theorem completeFlow_finite_displacementJacobian_of_closedPath (a : ℕ) :
    ∃ d : ℕ, ∀ {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (Ftime : SmoothTimeField (Icc (0:ℝ) T) Space Space) {path : Space → Trace T Space}
    (hPath : ContDiff ℝ ∞ path)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, Ftime.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), path x t = X (t,x))
    (hEq : ∀ x, path x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (Ftime.superposition (path x)))
    {K L P : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 2 ≤ P)
    (hTa : 1+T ≤ P^a) (hKa : K ≤ P^a) (hLa : L ≤ P^a)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hI : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    (hLow : ∀ (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L)
    (m : ℕ) (hm : 1 ≤ m) {c γ : SpaceTime → ℝ}
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space), Γ [] t x = γ (t,x))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))),
    let B := weightedInverseBackgroundSobolevNorm m G Γ E
    let N := P^(d*(m+1))*Real.exp ((d:ℝ)*(((m:ℝ)+1)^3*max 1 (Real.log ((m:ℝ)+2))))*B
    ∀ (s t : Icc (0:ℝ) T), let Y (x : Space) := X (t,V s x)
      (∀ j ≤ m, MemLp (iteratedFDeriv ℝ (j+1) (fun x => Y x-x)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ (j+1) (fun x => Y x-x)) 2 volume ≤ N) ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ Y x-1)) m N := by
  obtain ⟨d,hOrder⟩ := completeFlow_physicalBackground_orderCost_cubicLog a
  refine ⟨d,?_⟩
  intro T hT X v hFlow Ftime path hPath hAX hPX hEq K L P hK hL hP hTa hKa hLa
    hF hI V hV hXV hVX hLow m hm c γ G Γ E hG hΓ hG₀ hΓ₀ hc hγ B N s t Y
  have hVelo := completeFlow_finiteVelocitySobolevInput_of_timeField hT Ftime hAX m G Γ E
    hG hΓ hG₀ hΓ₀ hc hγ
  obtain ⟨hVelocity,hIntegral,Bhead,hBhead,hLowJets⟩ := hVelo
  have hSpeed (u : Icc (0:ℝ) T) (x : Space) : ‖v (u,x)‖ ≤ Bhead 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hLowJets 0 (Nat.zero_le _) u x
  have hWeight : densityMeasure (fun x : Space => (conjugatingWeight 0 1 x)^2) =
      (volume : Measure Space) := by
    change (volume : Measure Space).withDensity _ = volume
    simp [conjugatingWeight]
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  let S := max 1 ‖spatialOperatorEntries‖
  let dim := max 1 ‖spatialMatrixAction‖*S
  let C := P^((6*a+3)*(m+2))*Real.exp ((8+Real.log dim)*(((m:ℝ)+2)^3*max 1 (Real.log ((m:ℝ)+3))))
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg hP₀ _) (Real.exp_pos _).le
  let M := (3:ℝ)^(m+1)*B
  have hM : 0 ≤ M := lpNorm_nonneg.trans (hVelocity 0 (Nat.zero_le _) t).2
  let raw := C*(T*((m+1:ℕ):ℝ)*M)
  have hRaw : 0 ≤ raw := mul_nonneg hC (mul_nonneg (mul_nonneg hT.le (Nat.cast_nonneg _)) hM)
  have hB : 0 ≤ B := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hSN : S*raw ≤ N := hOrder hP hT.le hTa hB m
  have hN : raw ≤ N := (le_mul_of_one_le_left hRaw (le_max_left _ _)).trans hSN
  have hNorm (j : ℕ) (hj : j ≤ m) :
      MemLp (iteratedFDeriv ℝ (j+1) (fun x => Y x-x)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ (j+1) (fun x => Y x-x)) 2 volume ≤ raw := by
    have h := completeFlow_weightedDisplacement_of_closedPath hT hFlow Ftime hPath hAX hPX hEq hK hF hI V hV hXV hVX (a := 0) (R := 1)
      le_rfl zero_lt_one hL (hBhead 0) hSpeed hLow (r := m+1) (by omega)
      (fun _ => M) (fun _ => hM) (by simpa only [hWeight] using hVelocity) ⟨j,by omega⟩ s t
    have hOrderCost := completeFlow_unweighted_orderCost_cubicLog hT.le hK hL hP a (m+1) hTa hKa hLa
    have hMatrixOrder :
        (max 1 ‖spatialMatrixAction‖*(3:ℝ)^((m+1)-1))*max 1 ‖spatialOperatorEntries‖ =
          dim*(3:ℝ)^((m+1)-1) := mul_right_comm _ _ _
    have hBase d : 0 ≤ ∫ u in Icc (0:ℝ) T,
        ∑ k : Fin d, lpNorm (iteratedFDeriv ℝ (k.val+1) (fun x => v (u,x))) 2 volume :=
      integral_nonneg fun _ => sum_nonneg fun _ _ => lpNorm_nonneg
    have hAdd : (((m+1:ℕ):ℝ)+1) = (m:ℝ)+2 := by push_cast; ring
    have hLog : (((m+1:ℕ):ℝ)+2) = (m:ℝ)+3 := by push_cast; ring
    simp only [Fin.val_mk,hWeight,mul_zero,Real.rpow_zero,one_mul,abs_zero,zero_div,add_zero,
      hMatrixOrder] at h
    dsimp only at hOrderCost
    rw [hAdd,hLog] at hOrderCost
    refine ⟨h.1,h.2.trans ?_⟩
    simpa only [Real.sqrt_eq_rpow,raw,C,dim,S] using
      (mul_le_mul_of_nonneg_right hOrderCost (hBase (m+1))).trans
        (mul_le_mul_of_nonneg_left hIntegral hC)
  have hSlice : ContDiff ℝ ∞ (fun x : Space => X (t,x)) :=
    closedFlow_spatialSlice_contDiff hPath hPX t
  refine ⟨fun j hj => ⟨(hNorm j hj).1,(hNorm j hj).2.trans hN⟩,?_⟩
  intro l hl
  obtain ⟨hMem,hBound⟩ := displacementJacobian_coordinateL2Bound (hSlice.comp (hV s)) m hNorm l hl
  exact ⟨hMem,hBound.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hRaw).trans hSN)⟩

set_option maxHeartbeats 8500000 in
theorem completeFlow_closed_physicalSobolev_geometry_low_high (a b : ℕ) (hb : 1 ≤ b) :
    ∃ g : ℕ, a ≤ g ∧ ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P →
    ∀ {X v : SpaceTime → Space}, ClosedSlabFlowRegularity T X v →
    ∀ (Ftime : SmoothTimeField (Icc (0:ℝ) T) Space Space) {path : Space → Trace T Space},
    ContDiff ℝ ∞ path →
    (∀ (t : Icc (0:ℝ) T) x, Ftime.field t x = v (t,x)) →
    (∀ x (t : Icc (0:ℝ) T), path x t = X (t,x)) →
    (∀ x, path x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (Ftime.superposition (path x))) →
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    (∀ (t : I) x, 0 < (velocityJacobian X (t,x)).det) →
    ∀ {K Lv : ℝ}, 1 ≤ K → 1 ≤ Lv → 1+T ≤ P^a → K ≤ P^a → Lv ≤ P^a →
    (∀ z ∈ slab, ‖velocityJacobian X z‖ ≤ K) → (∀ z ∈ slab, ‖inverseFlowJacobian X z‖ ≤ K) →
    ∀ (V : I → Space → Space), (∀ s, ContDiff ℝ ∞ (V s)) →
    (∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) → (∀ s x, V s (X (s,x)) = x) →
    (∀ (t : I) x, ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ Lv) →
    ∀ m, b ≤ m → ∀ {c γ : SpaceTime → ℝ}, ∀ (G : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)) (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂volume, G [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂volume, Γ [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let H (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    H b ≤ P^a →
    let Y (s t : I) (x : Space) := X (t,V s x)
    ∃ d J k L N₀ N₁ : ℝ, 0 < d ∧ 1 ≤ J ∧ 1 ≤ k ∧ 0 ≤ L ∧ 0 < N₀ ∧ 0 < N₁ ∧
      J ≤ 6*k^6 ∧ k ≤ P^g ∧ Real.sqrt (d⁻¹) ≤ P^g ∧ N₀ ≤ P^g ∧
      N₁ ≤ P^(g*(m+1))*Real.exp ((g:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))*H m ∧
      ∀ s t, hasPhysicalCompositionBounds (Y s t) b d J k L N₀ ∧
        hasPhysicalCompositionBounds (Y s t) m d J k L N₁ ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ (Y s t) x-1)) b N₀ ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ (Y s t) x-1)) m N₁ := by
  obtain ⟨e,hDisplacement⟩ := completeFlow_finite_displacementJacobian_of_closedPath a
  let θ (j : ℕ) := ((j:ℝ)+1)^3*Real.log ((j:ℝ)+2)
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (Real.exp ((e:ℝ)*θ b)) (by norm_num : (1:ℝ)<2)
  let g := 4+6*a+e*(b+1)+w+a+e
  refine ⟨g,by dsimp only [g]; omega,?_⟩
  intro T P hT hP X v hFlow Ftime path hPath hAX hPX hEq I slab hPos K Lv hK hLv hTa hKa hLa
    hF hG V hV hXV hVX hLow m hbm c γ G Γ E hGd hΓ hG₀ hΓ₀ hc hγ H hBase Y
  have hP₁ := one_le_two.trans hP
  have hPpos := zero_lt_two.trans_le hP
  let J := 6*K^6
  let k := K^2+1
  have hJ : 1 ≤ J := by
    have h : 1 ≤ K^6 := one_le_pow₀ hK
    dsimp only [J]
    linarith
  have hk : 1 ≤ k := by dsimp only [k]; nlinarith [sq_nonneg K]
  have hKk : K ≤ k := (le_self_pow₀ hK (by decide : (2:ℕ) ≠ 0)).trans (le_add_of_nonneg_right zero_le_one)
  have hJg : J ≤ P^g := calc
    _ ≤ P^3*(P^a)^6 := mul_le_mul ((by norm_num : (6:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ zero_le_two hP 3))
      (pow_le_pow_left₀ (zero_le_one.trans hK) hKa 6) (by positivity) (by positivity)
    _ = P^(3+a*6) := by rw [pow_add,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hP₁ (by dsimp only [g]; omega)
  have hkg : k ≤ P^g := calc
    _ ≤ (P^a)^2+(P^a)^2 := add_le_add (pow_le_pow_left₀ (zero_le_one.trans hK) hKa 2) (one_le_pow₀ (one_le_pow₀ hP₁))
    _ ≤ P*(P^a)^2 := by rw [← two_mul]; exact mul_le_mul_of_nonneg_right hP (by positivity)
    _ = P^(1+a*2) := by rw [pow_add,pow_one,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hP₁ (by dsimp only [g]; omega)
  have hHpos (j : ℕ) : 0 < H j := by dsimp [H,weightedInverseBackgroundSobolevNorm]; positivity
  let N (j : ℕ) := P^(e*(j+1))*Real.exp ((e:ℝ)*θ j)*H j
  have hNpos (j : ℕ) : 0 < N j := mul_pos (mul_pos (pow_pos hPpos _) (Real.exp_pos _)) (hHpos j)
  have hNb : N b ≤ P^g := calc
    _ ≤ P^(e*(b+1))*P^w*P^a := mul_le_mul
      (mul_le_mul_of_nonneg_left (hw.le.trans (pow_le_pow_left₀ zero_le_two hP w)) (by positivity))
      hBase (hHpos b).le (by positivity)
    _ = P^(e*(b+1)+w+a) := by rw [pow_add,pow_add]
    _ ≤ _ := pow_le_pow_right₀ hP₁ (by dsimp only [g]; omega)
  have hlog (j : ℕ) (hj : 1 ≤ j) : 1 ≤ Real.log ((j:ℝ)+2) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ j+2)))
  have he : e ≤ g := by dsimp only [g]; omega
  have hNm : N m ≤ P^(g*(m+1))*Real.exp ((g:ℝ)*θ m)*H m :=
    mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ he))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he)
        (mul_nonneg (by positivity) (zero_le_one.trans (hlog m (hb.trans hbm)))))) (Real.exp_pos _).le (by positivity))
      (hHpos m).le
  have velocityData := completeFlow_finiteVelocitySobolevInput_of_timeField hT Ftime hAX
    m G Γ E hGd hΓ hG₀ hΓ₀ hc hγ
  obtain ⟨_,_,A,hA,hVelo⟩ := velocityData
  have hSpeed (t : I) (x : Space) : ‖v (t,x)‖ ≤ A 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hVelo 0 (Nat.zero_le _) t x
  have bounds := completeFlow_physicalComposition_geometry_of_closedPath hT hFlow Ftime hPath hAX hPX hEq hPos
    hK hF hG (hA 0) hSpeed V hV hXV hVX m
  obtain ⟨L,hL,hGeom⟩ := bounds
  have hAt (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (s t : I) := hDisplacement hT hFlow Ftime hPath hAX hPX hEq hK hLv hP hTa hKa hLa hF hG V hV hXV hVX hLow j hj G Γ E
    (fun t l u hl => hGd t l u (hl.trans_le (Nat.add_le_add_right hjm 2)))
    (fun t l u hl => hΓ t l u (hl.trans_le (Nat.add_le_add_right hjm 1))) hG₀ hΓ₀ hc hγ s t
  have hBound (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (s t : I) : hasPhysicalCompositionBounds (Y s t) j J⁻¹ J k L (N j) := by
    obtain ⟨hs,hd,hM,hK',hJ'⟩ := hGeom s t
    have h := (hAt j hj hjm s t).1
    rw [max_eq_right (hlog j hj)] at h
    exact ⟨hs,hd,hM,hK',fun i hi hij => hJ' i hi (hij.trans hjm),
      fun i hi => (h i (by omega)).1,fun i hi => (h i (by omega)).2⟩
  have hJac (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (s t : I) :
      CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ (Y s t) x-1)) j (N j) := by
    simpa only [N,θ,max_eq_right (hlog j hj)] using (hAt j hj hjm s t).2
  exact ⟨J⁻¹,J,k,L,N b,N m,inv_pos.mpr (zero_lt_one.trans_le hJ),hJ,hk,zero_le_one.trans hL,hNpos b,hNpos m,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hK) hKk 6) (by norm_num),
    hkg,by simpa only [inv_inv] using (Real.sqrt_le_self_iff.mpr (Or.inr hJ)).trans hJg,
    hNb,hNm,fun s t => ⟨hBound b hb hbm s t,hBound m (hb.trans hbm) le_rfl s t,hJac b hb hbm s t,hJac m (hb.trans hbm) le_rfl s t⟩⟩

end ChaplyginBlowup.Acoustic
