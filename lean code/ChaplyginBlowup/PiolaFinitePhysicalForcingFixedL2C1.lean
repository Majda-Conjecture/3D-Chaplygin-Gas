import ChaplyginBlowup.PiolaFinitePhysicalForcingL2C1
import ChaplyginBlowup.PiolaFinitePhysicalDoubleSourceL2C1
import ChaplyginBlowup.ClosedPiolaFixedCoefficientWords

/-! Fixed-coordinate estimate for the same displacement from the physical G₀ and G₁. The sole time-continuous input is the physical source G₁. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 31000000 in
theorem OrdinaryJacobiSolution.exists_finite_piolaDerivative_from_physicalSobolev_cubicLog_of_C1 (b a : ℕ) (hb : 4 ≤ b) :
    ∃ dFixed d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {m : ℕ}, b < m →
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let X (z : SpaceTime) := Φ z.1 z.2
    let O := slabInterior T
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (Φ z.1 : Space → Space) z.2) O) →
    Measurable X →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => v (z.1,x)) z.2) O) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    let A := velocityJacobian v ∘ flowLift X
    (∀ t ∈ I, ContDiff ℝ ∞ ((Φ t).symm : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ ((Φ t).symm : Space → Space) x).det) →
    ∀ {dₓ Jₓ Kₓ H₀ H₁ Lₓ H : ℝ}, 0 < dₓ → 1 ≤ Jₓ → 1 ≤ Kₓ → 0 < H₀ → 0 < H₁ → 0 ≤ Lₓ → 1 ≤ H →
    Jₓ ≤ 6*Kₓ^6 → Kₓ ≤ P^a → Real.sqrt (dₓ⁻¹) ≤ P^a → H₀ ≤ P^a →
    let Z (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))
    H₁ ≤ Z a*H →
    let Geom (n : ℕ) (M : ℝ) := ∀ t : I, let W (x : Space) := Φ t x-x
      ContDiff ℝ ∞ (Φ t : Space → Space) ∧
      (∀ x, dₓ ≤ (fderiv ℝ (Φ t : Space → Space) x).det) ∧
      (volume : Measure Space).map (Φ t) ≤ ENNReal.ofReal Jₓ • volume ∧
      (∀ x, ‖fderiv ℝ (Φ t : Space → Space) x‖ ≤ Kₓ ∧ ‖fderiv ℝ W x‖ ≤ Kₓ) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (Φ t : Space → Space) x‖ ≤ Lₓ^j) ∧
      (∀ j ≤ n-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ n-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ M
    Geom b H₀ → Geom m H₁ →
    ∀ {N₀ N₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ → N₀ ≤ P^a → N₁ ≤ Z a*H →
    let RawSource (t : I) (j : ℕ) (N : ℝ) :=
      CoordinateL2Bound (fun x => spatialOperatorEntries (velocityJacobian X (t,x)-1)) j N ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (A (t,x))) j N
    (∀ t, RawSource t (b+2) N₀) → (∀ t, RawSource t m N₁) →
    ∀ {ρ β βseed : SpaceTime → ℝ} {G : MassSlabL2 T ρ} (S : OrdinaryJacobiSolution X v ρ βseed G),
    (∀ t : I, ContDiff ℝ ∞ (fun x => ρ (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => β (t,x))) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => ρ (z.1,x)) z.2) O) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (fun x => β (z.1,x)) z.2) O) →
    (∀ t ∈ I, ∀ x, 0 < lagrangianMass X ρ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      let y := flowLift X (t,x)
      jacobiCurvature ρ v y = relativeMassResidual ρ v y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y)) →
    ∀ (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ),
    ∀ {r κ Cinv Cβ Jmax k : ℝ}, 0 ≤ r → 0 < κ → 0 < Cinv → 0 ≤ Cβ → 0 ≤ Jmax → 0 ≤ k →
    Cinv ≤ P^a → κ⁻¹ ≤ P^a → 1+r*Jmax ≤ P^a →
    1+T/Real.pi ≤ P^a →
    (∀ t ∈ I, ∀ x, IsUnit (velocityJacobian X (t,x))) →
    (∀ t ∈ I, ∀ x, ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ Cinv) →
    ∀ (K B : SlabEndomorphism T),
    ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) →
    (∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2) →
    ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖β (flowLift X (t,x)) • A (t,x)‖ ≤ Cβ) →
    (∀ z : Graph T SpatialL2, z ∈ H10 T → ‖S.massScaling z.fst‖ ≤ r*‖S.massScaling z.snd‖) →
    κ ≤ 1-k*r^2-‖B‖*r-Cβ*r^2 →
    let M := massScaledFlowJacobian X ρ
    let L (z : SpaceTime) := A z-(A z).adjoint+β (flowLift X z) • 1
    MemLp M ∞ (labelSlabMeasure T) → MemLp A ∞ (labelSlabMeasure T) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖A (t,x)‖ ≤ Jmax) →
    ∀ {M₀ M₁ : ℝ}, 0 < M₀ → 0 ≤ M₁ → M₀ ≤ P^a → M₁ ≤ Z a*H →
    let Raw (t : I) (j : ℕ) (N : ℝ) :=
      CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) j N ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) j N
    (∀ t, Raw t (b+2) M₀) → (∀ t, Raw t m M₁) →
    ∀ (lift : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2),
    (∀ g : MassSlabL2 T ρ, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, lift g t x = pullNormalised X ρ g (t,x)) →
    ∀ (G₀ G₁ : MassSlabL2 T ρ), solvesJacobiLabel X v ρ β G₀ G₁ S.displacement →
    ∀ (U : List Space → spaceFirstL2 T) (F : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m U → (∀ t, HasSpatialWeakDerivativesTo m (fun l => F l t)) →
    let slices := slabSpatialSlices T
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, slices.symm (U []) t x = G₀ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (F []) t x = G₁ (t,x)) →
    ∀ {Fbase Ftop : ℝ}, 0 ≤ Fbase → 0 ≤ Ftop →
    labelTimeSobolevNorm U b+Real.sqrt T*‖spatialSobolevTraceSize F b‖ ≤ P^a*Fbase →
    labelTimeSobolevNorm U m+Real.sqrt T*‖spatialSobolevTraceSize F m‖ ≤ Z a*(Ftop+H*Fbase) →
    ∃ (N J : SlabEndomorphism T) (p : List Space → spaceFirstL2 T),
      ActsAsSlabCoefficient N M ∧ ActsAsSlabCoefficient J A ∧
      (∀ q : TimeL2 T SpatialL2, ‖q‖ ≤ Cinv*‖N q‖) ∧
      HasSpatialWeakDerivativesTo m p ∧ (∀ l, l.length ≤ m → p l ∈ slabSpatialPiolaSubspace hT) ∧
      N (slices.symm (p [])) = S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst) ∧
      labelTimeSobolevNorm p b ≤ P^dFixed*Fbase ∧
      labelTimeSobolevNorm p m ≤ Z d*(Ftop+H*Fbase) := by
  obtain ⟨d₀,d₁,hSources⟩ := exists_finite_piolaPhysicalSources_L2_cubicLog_of_C1 b a hb
  let e := a+d₀+d₁
  obtain ⟨dFixed,d,hFixed⟩ := OrdinaryJacobiSolution.exists_finitePiolaLabelL2_of_physicalDoubleSourceC1 b e hb
  refine ⟨dFixed,d,?_⟩
  intro T P hT hP m hbm Φ v I τ X O hX hMeas hv hvs A hInv
    dₓ Jₓ Kₓ H₀ H₁ Lₓ H hdₓ hJₓ hKₓ hH₀ hH₁ hLₓ hH hJK hKP hDetP hH₀P Z hH₁P Geom hGeom₀ hGeom₁
    N₀ N₁ hN₀ hN₁ hN₀P hN₁P RawSource hRawSrc₀ hRawSrc₁
    ρ β βseed G S hρs hβs hρ hβ hw hCurv flow mass r κ Cinv Cβ Jmax k hr hκ hCinv hCβ hJmax hk
    hCinvP hκP hJmaxP hTp hIsUnit hInvB K B hK hKB hB hBdrift hPoincare hMargin
    M L hMm hAm hAmax M₀ M₁ hM₀ hM₁ hM₀P hM₁P Raw hRaw₀ hRaw₁
    lift hLift G₀ G₁ hTwo U F hU hF slices hUrep hFrep Fbase Ftop hBase hTop hSlo hShi
  have hH₀' := zero_le_one.trans hH
  have hRhs := add_nonneg hTop (mul_nonneg hH₀' hBase)
  have hθ : 0 ≤ ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  have hP' {i : ℕ} (hi : i ≤ e) : P^i ≤ P^e := pow_le_pow_right₀ (one_le_two.trans hP) hi
  have hZ' {i : ℕ} (hi : i ≤ e) : Z i ≤ Z e := mul_le_mul
    (pow_le_pow_right₀ (one_le_two.trans hP) (Nat.mul_le_mul_right _ hi))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hθ))
    (Real.exp_pos _).le (pow_nonneg (zero_le_two.trans hP) _)
  have ha : a ≤ e := by dsimp only [e]; omega
  have hd₀ : d₀ ≤ e := by dsimp only [e]; omega
  have hd₁ : d₁ ≤ e := by dsimp only [e]; omega
  obtain ⟨f₁,f₀,hf₁,hf₀,hf₁rep,hf₀rep,hlo,hhi⟩ :=
    hSources hT hP hbm.le Φ v hX hMeas hv hvs hInv hdₓ hJₓ hKₓ hH₀ hH₁ hLₓ
      hH₀' hJK hKP hDetP hH₀P hH₁P hGeom₀ hGeom₁ hN₀ hN₁ hN₀P hN₁P hRawSrc₀ hRawSrc₁
      G₀ G₁ U F hU hF hUrep hFrep hBase hTop hSlo hShi
  obtain ⟨hMs,hLs,hGs,hRs,_,hGw,hRw,_⟩ :=
    piolaFixedCoefficient_spatialWords_of_C1 (fun t => (hGeom₁ t).1) hvs hρs hβs hX hv hρ hβ hw
  exact hFixed hT hP hr hk hκ hCinv hCβ hJmax (hCinvP.trans (hP' ha)) (hκP.trans (hP' ha))
    (hJmaxP.trans (hP' ha)) (hTp.trans (hP' ha)) hbm S hw hCurv
    flow mass hIsUnit hInvB K B hK hKB hB hBdrift hPoincare hMargin hMs hLs hGs hRs hGw hRw hMm hAm hAmax
    (lift G₀) (lift G₁) (hLift G₀) (hLift G₁) hTwo f₁ f₀ hf₁ hf₀ hf₁rep hf₀rep hM₀ hM₁ hH hBase hTop
    (hM₀P.trans (hP' ha)) (hM₁P.trans (mul_le_mul_of_nonneg_right (hZ' ha) hH₀')) hRaw₀ hRaw₁
    (hlo.trans (mul_le_mul_of_nonneg_right (hP' hd₀) hBase)) (hhi.trans (mul_le_mul_of_nonneg_right (hZ' hd₁) hRhs))

end ChaplyginBlowup.Acoustic
