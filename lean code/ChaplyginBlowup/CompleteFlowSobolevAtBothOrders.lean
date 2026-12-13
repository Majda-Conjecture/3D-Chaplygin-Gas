import ChaplyginBlowup.CompleteFlowPhysicalCompositionBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The same forward or backward flow is used at the fixed order and
at order j. Only the Sobolev norm at order j occurs in its high-order
bound, using the complete-flow estimate of Section 3.4. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

def hasPhysicalCompositionBounds (f : Space → Space) (m : ℕ) (d J K L N : ℝ) : Prop :=
  let W (x : Space) := f x-x
  ContDiff ℝ ∞ f ∧ (∀ x, d ≤ (fderiv ℝ f x).det) ∧
  (volume : Measure Space).map f ≤ ENNReal.ofReal J • volume ∧
  (∀ x, ‖fderiv ℝ f x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
  (∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ L^j) ∧
  (∀ j ≤ m-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
  ∀ j ≤ m-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ N

set_option maxHeartbeats 8500000 in
theorem completeFlow_physicalSobolev_geometry_low_high (a b : ℕ) (hb : 1 ≤ b) :
    ∃ g : ℕ, a ≤ g ∧ ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P →
    ∀ {O U : Set SpaceTime}, IsOpen O → IsOpen U →
    ∀ {X v : SpaceTime → Space}, ContDiffOn ℝ ∞ X O → ContDiffOn ℝ ∞ v U →
    MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v ∘ flowLift X) O →
    (∀ x, X (0,x) = x) → (∀ z ∈ O, IsUnit (velocityJacobian X z)) →
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    slab ⊆ O → ∀ {K Lv : ℝ}, 1 ≤ K → 1 ≤ Lv → 1+T ≤ P^a → K ≤ P^a → Lv ≤ P^a →
    (∀ z ∈ slab, ‖velocityJacobian X z‖ ≤ K) → (∀ z ∈ slab, ‖inverseFlowJacobian X z‖ ≤ K) →
    ∀ (A : SmoothTimeField I Space Space) (Z : Space → Trace T Space), ContDiff ℝ ∞ Z →
    (∀ (t : I) x, A.field t x = v (t,x)) → (∀ x (t : I), Z x t = X (t,x)) →
    (∀ x, Z x = (ContinuousLinearMap.const ℝ I) x+integral T hT.le (A.superposition (Z x))) →
    ∀ (V : I → Space → Space), (∀ s, ContDiff ℝ ∞ (V s)) →
    (∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) → (∀ s x, V s (X (s,x)) = x) →
    (∀ t x, ‖fderiv ℝ (A.field t : Space → Space) x‖ ≤ Lv) →
    ∀ m, b ≤ m → ∀ {c γ : SpaceTime → ℝ}, ∀ (G : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)) (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ j t, HasSpatialWeakDerivativesTo j (fun l => G l t)) →
    (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ l t)) →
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
  obtain ⟨e,hDisplacement⟩ := completeFlow_displacementJacobian_of_physicalBackground_cubicLog a
  let θ (j : ℕ) := ((j:ℝ)+1)^3*Real.log ((j:ℝ)+2)
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (Real.exp ((e:ℝ)*θ b)) (by norm_num : (1:ℝ)<2)
  let g := 4+6*a+e*(b+1)+w+a+e
  refine ⟨g,by dsimp only [g]; omega,?_⟩
  intro T P hT hP O U hO hU X v hX hv hMap hFlow hInit hInv I slab hSlab K Lv hK hLv hTa hKa hLa
    hF hG A Z hZ hAX hZX hEq V hV hXV hVX hLow m hbm c γ G Γ E hGd hΓ hG₀ hΓ₀ hc hγ H hBase Y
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
  obtain ⟨L,hL,hGeom⟩ := completeFlow_physicalComposition_geometry hT.le hO hU hX hv hMap hFlow hInit hInv hSlab
    hK hF hG A hZ hAX hZX hEq V hV hXV hVX m
  have hAt (j : ℕ) (hj : 1 ≤ j) (s t : I) := hDisplacement hT hO hU hX hv hMap hFlow hInv hSlab hK hLv
    hP hTa hKa hLa hF hG A hZ hAX hZX hEq V hV hXV hVX hLow j hj G Γ E (hGd (j+2)) (hΓ (j+1)) hG₀ hΓ₀ hc hγ s t
  have hBound (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (s t : I) : hasPhysicalCompositionBounds (Y s t) j J⁻¹ J k L (N j) := by
    obtain ⟨hs,hd,hM,hK',hJ'⟩ := hGeom s t
    have h := (hAt j hj s t).1
    rw [max_eq_right (hlog j hj)] at h
    exact ⟨hs,hd,hM,hK',fun i hi hij => hJ' i hi (hij.trans hjm),
      fun i hi => (h i (by omega)).1,fun i hi => (h i (by omega)).2⟩
  have hJac (j : ℕ) (hj : 1 ≤ j) (s t : I) :
      CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ (Y s t) x-1)) j (N j) := by
    simpa only [N,θ,max_eq_right (hlog j hj)] using (hAt j hj s t).2
  exact ⟨J⁻¹,J,k,L,N b,N m,inv_pos.mpr (zero_lt_one.trans_le hJ),hJ,hk,zero_le_one.trans hL,hNpos b,hNpos m,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hK) hKk 6) (by norm_num),
    hkg,by simpa only [inv_inv] using (Real.sqrt_le_self_iff.mpr (Or.inr hJ)).trans hJg,
    hNb,hNm,fun s t => ⟨hBound b hb hbm s t,hBound m (hb.trans hbm) le_rfl s t,hJac b hb s t,hJac m (hb.trans hbm) s t⟩⟩

end ChaplyginBlowup.Acoustic
