import ChaplyginBlowup.CompleteFlowJacobianFromBackground
import ChaplyginBlowup.FiniteCompleteFlowTameBound
import ChaplyginBlowup.FiniteFlowVelocitySobolevInput

/-! Estimate the actual displacement and Jacobian directly from the
stated finite Sobolev norms of the physical background. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

/-- The single high norm in the flow and in the Piola matrix is the
background from (3.74), measured on the physical velocity. The
bound holds for both orders of the two times. -/
theorem completeFlow_finite_displacementJacobian_of_physicalBackground (a : ℕ) :
    ∃ d : ℕ, ∀ {T : ℝ} (hT : 0 < T) {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    (hPhysical : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ U)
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
  intro T hT O U hO hU X v hX hv hMap hFlow hInv hSlab hPhysical K L P hK hL hP hTa hKa hLa
    hF hI V hV hXV hVX hLow m hm c γ G Γ E hG hΓ hG₀ hΓ₀ hc hγ B N s t Y
  have hVelo := completeFlow_finiteVelocitySobolevInput_of_background hT hv hPhysical m G Γ E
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
    have h := completeFlow_weightedDisplacement_of_slab_equation hT hO hU hX hv hMap hFlow
      hInv hSlab hPhysical hK hF hI V hV hXV hVX (a := 0) (R := 1)
      le_rfl zero_lt_one hL (hBhead 0) hSpeed hLow (r := m+1) (by omega)
      Bhead (fun _ => M) hBhead (fun _ => hM) (fun i hi => hLowJets i (Nat.le_of_lt_succ hi))
      (by simpa only [hWeight] using hVelocity) ⟨j,by omega⟩ s t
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
    contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  refine ⟨fun j hj => ⟨(hNorm j hj).1,(hNorm j hj).2.trans hN⟩,?_⟩
  intro l hl
  obtain ⟨hMem,hBound⟩ := displacementJacobian_coordinateL2Bound (hSlice.comp (hV s)) m hNorm l hl
  exact ⟨hMem,hBound.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hRaw).trans hSN)⟩

end ChaplyginBlowup.Acoustic
