import ChaplyginBlowup.CompleteFlowUnweightedTame
import ChaplyginBlowup.FlowVelocitySobolevInput
import ChaplyginBlowup.FlowGradientInterpolation
import ChaplyginBlowup.PiolaLabelNormBounds

/-! Physical background bounds for the derivatives of the map from time
s to time t and for its Jacobi matrix minus the identity. Taking either
time to be zero gives the two maps used in the physical Piola estimate. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev EulerContinuousTimeIntegral

theorem displacementJacobian_coordinateL2Bound {Y : Space → Space}
    (hY : ContDiff ℝ ∞ Y) (m : ℕ) {N : ℝ}
    (hW : ∀ j ≤ m, MemLp (iteratedFDeriv ℝ (j+1) (fun x => Y x-x)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ (j+1) (fun x => Y x-x)) 2 volume ≤ N) :
    CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ Y x-1)) m
      (‖spatialOperatorEntries‖*N) := by
  let W (x : Space) := Y x-x
  let g := spatialOperatorEntries ∘ fderiv ℝ W
  have hs : ContDiff ℝ ∞ W := hY.sub contDiff_id
  have hg : ContDiff ℝ ∞ g := spatialOperatorEntries.contDiff.comp (hs.fderiv_right (by simp))
  have heq : (fun x => spatialOperatorEntries (fderiv ℝ Y x-1)) = g := by
    funext x
    have hDY : HasFDerivAt Y (fderiv ℝ Y x) x :=
      ((contDiff_infty.mp hY 1).differentiable (by simp) x).hasFDerivAt
    have hDW : HasFDerivAt W (fderiv ℝ Y x - ContinuousLinearMap.id ℝ Space) x :=
      hDY.sub (hasFDerivAt_id (𝕜 := ℝ) x)
    change spatialOperatorEntries (fderiv ℝ Y x - 1) =
      spatialOperatorEntries (fderiv ℝ W x)
    rw [hDW.fderiv]
    rfl
  rw [heq]
  intro I hI
  obtain ⟨hm,hN⟩ := hW I.length hI
  have he := (flowGradient_entries_memLp_of_displacement hs (volume : Measure Space) I.length hm).2 I rfl
  have hc : ContDiff ℝ ∞ (coordinateJet g I) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (I.map axis) hg.contDiffOn)
  have hmem : MemLp (coordinateJet g I) 2 (volume : Measure Space) :=
    ⟨hc.continuous.aestronglyMeasurable,he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.eLpNorm_lt_top)⟩
  change eLpNorm (coordinateJet g I) 2 volume ≤
    ENNReal.ofReal ‖spatialOperatorEntries‖*eLpNorm (iteratedFDeriv ℝ (I.length+1) W) 2 volume at he
  have hEntries : 0 ≤ ‖spatialOperatorEntries‖ := norm_nonneg spatialOperatorEntries
  have hProduct : ENNReal.ofReal (‖spatialOperatorEntries‖ *
      lpNorm (iteratedFDeriv ℝ (I.length+1) (fun x => Y x-x)) 2 volume) =
      ENNReal.ofReal ‖spatialOperatorEntries‖ *
        ENNReal.ofReal (lpNorm (iteratedFDeriv ℝ (I.length+1) (fun x => Y x-x)) 2 volume) :=
    ENNReal.ofReal_mul hEntries
  rw [← ofReal_lpNorm hmem, ← ofReal_lpNorm hm, ← hProduct] at he
  exact ⟨hmem, ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hEntries lpNorm_nonneg)).mp he).trans
    (mul_le_mul_of_nonneg_left hN hEntries)⟩

/-- The single high norm in the flow and in the Piola matrix is the
background from (3.74), measured on the physical velocity. The
bound holds for both orders of the two times. -/
theorem completeFlow_displacementJacobian_of_physicalBackground_cubicLog (a : ℕ) :
    ∃ d : ℕ, ∀ {T : ℝ} (hT : 0 < T) {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {K L P : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 2 ≤ P)
    (hTa : 1+T ≤ P^a) (hKa : K ≤ P^a) (hLa : L ≤ P^a)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hI : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {Z : Space → Trace T Space} (hZ : ContDiff ℝ ∞ Z)
    (hA : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hZX : ∀ x (t : Icc (0:ℝ) T), Z x t = X (t,x))
    (hEq : ∀ x, Z x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT.le (A.superposition (Z x)))
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    (hLow : ∀ (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (A.field t : Space → Space) x‖ ≤ L)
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
  intro T hT O U hO hU X v hX hv hMap hFlow hInv hSlab K L P hK hL hP hTa hKa hLa
    hF hI A Z hZ hA hZX hEq V hV hXV hVX hLow m hm c γ G Γ E hG hΓ hG₀ hΓ₀ hc hγ B N s t Y
  obtain ⟨hVelocity,_,hIntegral⟩ :=
    completeFlow_velocityJet_integral_of_background hT.le m A hA G Γ E hG hΓ hG₀ hΓ₀ hc hγ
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
    have h := completeFlow_unweightedDisplacement_le_one_high_norm_cubicLog hT hO hU hX hv hMap hFlow
      hInv hSlab hK hL hP a hTa hKa hLa hF hI A hZ hA hZX hEq V hV hXV hVX hLow
      (r := m+1) (by omega) (fun _ => M) (fun _ => hM) hVelocity ⟨j,by omega⟩ s t
    have hAdd : (((m+1:ℕ):ℝ)+1) = (m:ℝ)+2 := by push_cast; ring
    have hLog : (((m+1:ℕ):ℝ)+2) = (m:ℝ)+3 := by push_cast; ring
    simp only [Fin.val_mk,hAdd,hLog] at h
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hIntegral hC)⟩
  have hSlice : ContDiff ℝ ∞ (fun x : Space => X (t,x)) :=
    contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  refine ⟨fun j hj => ⟨(hNorm j hj).1,(hNorm j hj).2.trans hN⟩,?_⟩
  intro l hl
  obtain ⟨hMem,hBound⟩ := displacementJacobian_coordinateL2Bound (hSlice.comp (hV s)) m hNorm l hl
  exact ⟨hMem,hBound.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hRaw).trans hSN)⟩

theorem completeFlow_displacementJacobian_of_physicalBackground (a : ℕ) :
    ∃ d : ℕ, ∀ {T : ℝ} (hT : 0 < T) {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {K L P : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 2 ≤ P)
    (hTa : 1+T ≤ P^a) (hKa : K ≤ P^a) (hLa : L ≤ P^a)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hI : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {Z : Space → Trace T Space} (hZ : ContDiff ℝ ∞ Z)
    (hA : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hZX : ∀ x (t : Icc (0:ℝ) T), Z x t = X (t,x))
    (hEq : ∀ x, Z x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT.le (A.superposition (Z x)))
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    (hLow : ∀ (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (A.field t : Space → Space) x‖ ≤ L)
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
    let N := P^(d*(m+1))*Real.exp ((d:ℝ)*((m:ℝ)+1)^4)*B
    ∀ (s t : Icc (0:ℝ) T), let Y (x : Space) := X (t,V s x)
      (∀ j ≤ m, MemLp (iteratedFDeriv ℝ (j+1) (fun x => Y x-x)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ (j+1) (fun x => Y x-x)) 2 volume ≤ N) ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (fderiv ℝ Y x-1)) m N := by
  obtain ⟨d,hFlowBound⟩ := completeFlow_displacementJacobian_of_physicalBackground_cubicLog a
  refine ⟨d,?_⟩
  intro T hT O U hO hU X v hX hv hMap hFlow hInv hSlab K L P hK hL hP hTa hKa hLa
    hF hI A Z hZ hA hZX hEq V hV hXV hVX hLow m hm c γ G Γ E hG hΓ hG₀ hΓ₀ hc hγ B N s t Y
  obtain ⟨hDer,hJac⟩ := hFlowBound hT hO hU hX hv hMap hFlow hInv hSlab hK hL hP hTa hKa hLa
    hF hI A hZ hA hZX hEq V hV hXV hVX hLow m hm G Γ E hG hΓ hG₀ hΓ₀ hc hγ s t
  have hB : 0 ≤ B := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hWide := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (flowLogCubic_le_fourth m) (Nat.cast_nonneg d)))
    (pow_nonneg (zero_le_two.trans hP) (d*(m+1)))) hB
  exact ⟨fun j hj => ⟨(hDer j hj).1,(hDer j hj).2.trans hWide⟩,
    fun l hl => ⟨(hJac l hl).1,(hJac l hl).2.trans hWide⟩⟩

end ChaplyginBlowup.Acoustic
