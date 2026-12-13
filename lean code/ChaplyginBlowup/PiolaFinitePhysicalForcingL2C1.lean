import ChaplyginBlowup.PhysicalMassProjection
import ChaplyginBlowup.PiolaFiniteActualSourceMatricesC1
import ChaplyginBlowup.ClosedPiolaSourceMatrixWords
import ChaplyginBlowup.PiolaFiniteSourcesFromPhysicalSobolevC1

/-! The two L² label sources of the fixed Jacobi equation, from the actual
physical fields. Only the value source G₁ uses a continuous physical
Sobolev trace. Both label norms have the cubic-log order factor. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 24000000 in
theorem exists_finite_piolaPhysicalSources_L2_cubicLog_of_C1 (b a : ℕ) (hb : 4 ≤ b) :
    ∃ d₀ d₁ : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    ∀ (X : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let S : Set SpaceTime := slabInterior T
    let Y (z : SpaceTime) := X z.1 z.2
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (X z.1 : Space → Space) z.2) S) →
    Measurable Y →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) S) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t ∈ I, ContDiff ℝ ∞ ((X t).symm : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ ((X t).symm : Space → Space) x).det) →
    ∀ {d J K H₀ H₁ L H : ℝ}, 0 < d → 1 ≤ J → 1 ≤ K → 0 < H₀ → 0 < H₁ → 0 ≤ L → 0 ≤ H →
    J ≤ 6*K^6 → K ≤ P^a → Real.sqrt (d⁻¹) ≤ P^a → H₀ ≤ P^a →
    let Z (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))
    H₁ ≤ Z a*H →
    let Geom (n : ℕ) (M : ℝ) := ∀ t : I, let W (x : Space) := X t x-x
      ContDiff ℝ ∞ (X t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (X t : Space → Space) x).det) ∧
      (volume : Measure Space).map (X t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (X t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (X t : Space → Space) x‖ ≤ L^j) ∧
      (∀ j ≤ n-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ n-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ M
    Geom b H₀ → Geom m H₁ →
    ∀ {N₀ N₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ → N₀ ≤ P^a → N₁ ≤ Z a*H →
    let Raw (t : I) (n : ℕ) (N : ℝ) :=
      CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian Y (t,x)-1)) n N ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian v (flowLift Y (t,x)))) n N
    (∀ t, Raw t (b+2) N₀) → (∀ t, Raw t m N₁) →
    let C (z : SpaceTime) := (velocityJacobian Y z).adjoint
    let τ := timeMeasure T
    ∀ (G₀ G₁ : SpaceTime → Space) (U : List Space → spaceFirstL2 T) (F : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m U → (∀ t, HasSpatialWeakDerivativesTo m (fun l => F l t)) →
    let slices := slabSpatialSlices T
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (U []) t x = G₀ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (F []) t x = G₁ (t,x)) →
    ∀ {Fbase Ftop : ℝ}, 0 ≤ Fbase → 0 ≤ Ftop →
    labelTimeSobolevNorm U b+Real.sqrt T*‖spatialSobolevTraceSize F b‖ ≤ P^a*Fbase →
    labelTimeSobolevNorm U m+Real.sqrt T*‖spatialSobolevTraceSize F m‖ ≤ Z a*(Ftop+H*Fbase) →
    ∃ f₁ f₀ : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m f₁ ∧ HasSpatialWeakDerivativesTo m f₀ ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (f₁ []) t x = C (t,x) (G₁ (flowLift Y (t,x)))) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (f₀ []) t x =
        C (t,x) ((velocityJacobian v (flowLift Y (t,x))).adjoint (G₁ (flowLift Y (t,x)))-G₀ (flowLift Y (t,x)))) ∧
      labelTimeSobolevNorm f₁ b+labelTimeSobolevNorm f₀ b ≤ P^d₀*Fbase ∧
      labelTimeSobolevNorm f₁ m+labelTimeSobolevNorm f₀ m ≤ Z d₁*(Ftop+H*Fbase) := by
  let θ (j : ℕ) := ((j:ℝ)+1)^3*Real.log ((j:ℝ)+2)
  have hθ (j : ℕ) : 0 ≤ θ j :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) j]))
  have hDom (j : ℕ) (hj : b ≤ j) : ((j:ℝ)+1)^3*max 1 (Real.log ((j:ℝ)+2)) ≤ θ j := by
    have hNat : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hThree : (3:ℝ) ≤ (j:ℝ)+2 := by linarith only [hNat]
    have hLog := (Real.le_log_iff_exp_le (by linarith only [hThree] : 0 < (j:ℝ)+2)).mpr
      (Real.exp_one_lt_three.le.trans hThree)
    rw [max_eq_right hLog]
  obtain ⟨dMatrix,hMatrices⟩ := exists_finite_piolaSourceMatrices_data_of_spatialSlices b a hb θ hθ
  let e := a+dMatrix
  obtain ⟨d₀,d₁,hSources⟩ := exists_finite_piolaJacobiSources_Sobolev_twoOrders_of_physicalC1 b e hb θ hθ hDom
  refine ⟨d₀,d₁,?_⟩
  intro T P hT hP m hbm X v I S Y hY hMeas hv hvs hInv
    d J K H₀ H₁ L H hd hJ hK hH₀ hH₁ hL hH hJK hKP hDP hH₀P Z hH₁P Geom hGeom₀ hGeom₁
    N₀ N₁ hN₀ hN₁ hN₀P hN₁P Raw hRaw₀ hRaw₁ C τ G₀ G₁ U F hU hF slices hUrep hFrep
    Fbase Ftop hBase hTop hSlo hShi
  have hθm : 0 ≤ ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2) := hθ m
  have hYs (t : I) : ContDiff ℝ ∞ (X t : Space → Space) := (hGeom₁ t).1
  have hInside (t : ℝ) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (X t : Space → Space) :=
    hYs ⟨t,Ioo_subset_Icc_self ht⟩
  have hReg : ContDiffOn ℝ 1 Y S :=
    contDiffOn_one_of_spatialJet_zero (f := Y) (S := S) (hY 0)
  have hOpen : IsOpen S := (slabInterior T).isOpen
  have hDiff (z : SpaceTime) (hz : z ∈ S) : DifferentiableAt ℝ Y z :=
    (hReg.contDiffAt (hOpen.mem_nhds hz)).differentiableAt one_ne_zero
  obtain ⟨hJacobian,hJv,hC,hD⟩ :=
    piolaSourceMatrices_spatialWords_of_actual_slices (X := Y) hYs hvs hY hv
  obtain ⟨A,A',B,B',hA,hB,hAb,hBb,hAform,hBform,hSup,K₀,K₁,hK₀,hK₁,hK₀P,hK₁P,hCoefA,hCoefB⟩ :=
    hMatrices hP hbm Y v hJacobian hJv hN₀ hN₁ hH hN₀P hN₁P hRaw₀ hRaw₁ hC hD
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have haₑ : a ≤ e := by dsimp only [e]; omega
  have hMatrixₑ : dMatrix ≤ e := by dsimp only [e]; omega
  have hPa : P^a ≤ P^e := pow_le_pow_right₀ hP₁ haₑ
  have hPmat : P^dMatrix ≤ P^e := pow_le_pow_right₀ hP₁ hMatrixₑ
  have hZmono : Monotone Z := by
    intro i j hij
    dsimp only [Z]
    exact mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right (m+1) hij))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hθm))
      (Real.exp_pos _).le (by positivity)
  have hZₐ : Z a ≤ Z e := hZmono haₑ
  have hZmat : Z dMatrix ≤ Z e := hZmono hMatrixₑ
  obtain ⟨hWords,hCap,hSlope⟩ := finite_coordinate_jacobian_slab_bounds_of_sliceJets (X := Y)
    (show 1 ≤ m by omega) hInside hY (fun t ht j hj hjm x =>
      (hGeom₁ ⟨t,Ioo_subset_Icc_self ht⟩).2.2.2.2.1 j hj hjm x)
  have hDet (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : d ≤ (Piola.jacobian (X t : Space → Space) x).det := by
    have h := hGeom₁ ⟨t,Ioo_subset_Icc_self ht⟩
    exact (h.2.1 x).trans_eq (spatial_fderiv_det_eq_piola (h.1.differentiable (by simp) x))
  obtain ⟨f₁,f₀,hf₁,hf₀,hf₁rep,hf₀rep,hLow,hHigh⟩ := hSources hT.le hP hbm X v hDiff hMeas hInside
    hd hJ hK hH₀ hH₁ hL hH hJK (hKP.trans hPa) (hDP.trans hPa) (hH₀P.trans hPa)
    (hH₁P.trans (mul_le_mul_of_nonneg_right hZₐ hH)) hDet (fun t ht => hInv t (Ioo_subset_Icc_self ht))
    hWords hCap hSlope ((ae_timeInterior T).mono fun t ht => hGeom₀ ⟨t,Ioo_subset_Icc_self ht⟩)
    ((ae_timeInterior T).mono fun t ht => hGeom₁ ⟨t,Ioo_subset_Icc_self ht⟩)
    A A' B B' hA hB hAb hBb hAform hBform
    (fun l hl => ⟨(hSup l hl).1.trans hPmat,(hSup l hl).2.trans hPmat⟩)
    hK₀ hK₁ (hK₀P.trans hPmat) (hK₁P.trans (mul_le_mul_of_nonneg_right hZmat hH)) hCoefA hCoefB
    G₀ G₁ U F hU hF hUrep hFrep hBase hTop (hSlo.trans (mul_le_mul_of_nonneg_right hPa hBase))
    (hShi.trans (mul_le_mul_of_nonneg_right hZₐ (add_nonneg hTop (mul_nonneg hH hBase))))
  exact ⟨f₁,f₀,hf₁,hf₀,hf₁rep,hf₀rep,hLow,hHigh⟩

end ChaplyginBlowup.Acoustic
