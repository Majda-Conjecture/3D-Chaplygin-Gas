import ChaplyginBlowup.JacobiFiniteVelocityDisplacementPhysicalL2C1
import ChaplyginBlowup.JacobiDisplacementPhysicalRateL2
import ChaplyginBlowup.PiolaPhysicalL2OrderCost

/-! The physical three-term estimate immediately before the corrected
velocity is introduced. This uses the actual fixed-label derivative p
of the same displacement, with no prior time trace of velocity. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational

set_option maxRecDepth 4000 in
set_option maxHeartbeats 11500000 in
theorem OrdinaryJacobiSolution.exists_finite_kinematicL2_before_corrected_trace_of_C1 (b a : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    ∀ (Y : ℝ → Space ≃ₜ Space),
    (∀ z ∈ (slabInterior T : Set SpaceTime), DifferentiableAt ℝ (fun z : SpaceTime => Y z.1 z.2) z) →
    Measurable (fun z : SpaceTime => Y z.1 z.2) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (Y t : Space → Space)) →
    ∀ {detMin J K H₀ H₁ L : ℝ}, 0 < detMin → 1 ≤ J → 1 ≤ K → 0 < H₀ → 0 < H₁ → 0 ≤ L →
    J ≤ 6*K^6 → K ≤ P^a → Real.sqrt (detMin⁻¹) ≤ P^a → H₀ ≤ P^a →
    ∀ {B : ℝ}, 0 ≤ B → H₁ ≤ P^(a*(m+1))*Real.exp ((a:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))*B →
    (∀ t ∈ Ioo 0 T, ∀ x, detMin ≤ (Piola.jacobian (Y t : Space → Space) x).det) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ ((Y t).symm : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ ((Y t).symm : Space → Space) x).det) →
    let A (e : Space) (i : Fin 3) (z : SpaceTime) :=
      ((velocityJacobian (fun w : SpaceTime => Y w.1 w.2) z) e i) • ContinuousLinearMap.id ℝ Space
    let C (e : Space) (i : Fin 3) (l : List Space) :=
      orderedDerivative (l.map fun v => ((0,v) : SpaceTime)) (A e i)
    (∀ e i l, ContDiffOn ℝ 1 (C e i l) (slabInterior T)) →
    (∀ e i (l : List Space), l.length ≤ m-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
      ‖C e i l z‖ ≤ M) →
    (∀ e i (l : List Space), l.length < m-1 → ∃ M : ℝ≥0, ∀ z ∈ (slabInterior T : Set SpaceTime),
      ‖(fderiv ℝ (C e i l) z).comp (inr ℝ ℝ Space)‖ ≤ M) →
    let Geom (n : ℕ) (H : ℝ) := ∀ᵐ t ∂timeMeasure T, let W (x : Space) := Y t x-x
      ContDiff ℝ ∞ (Y t : Space → Space) ∧
      (∀ x, detMin ≤ (fderiv ℝ (Y t : Space → Space) x).det) ∧
      (volume : Measure Space).map (Y t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (Y t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (Y t : Space → Space) x‖ ≤ L^j) ∧
      (∀ j ≤ n-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ n-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ H
    Geom b H₀ → Geom m H₁ →
    let X (y : SpaceTime) := (Y y.1).symm y.2
    ∀ {C : ℝ} {v : SpaceTime → Space} {β βseed : SpaceTime → ℝ} (c : SpaceTime → ℝ),
    let ρ (y : SpaceTime) := (c y)⁻¹
    ∀ {g : MassSlabL2 T ρ}
      (sol : OrdinaryJacobiSolution X v ρ βseed g)
    (hPres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hWp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (hw : ∀ t ∈ Icc 0 T, ∀ x, 0 < lagrangianMass X ρ (t,x))
    (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ)
    {U J : SlabEndomorphism T} (hU : ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hCap : ∀ q : TimeL2 T SpatialL2, ‖q‖ ≤ C*‖U q‖)
    (hv : MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ)) {G₀ G₁ : SpaceTime → Space}
    (hSol : solvesJacobiLabel X v ρ β G₀ G₁ sol.displacement)
    (p : List Space → spaceFirstL2 T)
    (hp : HasSpatialWeakDerivativesTo m p) (hFix : ∀ l : List Space, l.length ≤ m → p l ∈ slabSpatialPiolaSubspace hT)
    (hEq : U ((slabSpatialSlices T).symm (p [])) = sol.massScaling sol.displacement.snd-J (sol.massScaling sol.displacement.fst)),
    let A (y : SpaceTime) := (lagrangianMass X ρ y)⁻¹ • velocityJacobian X y
    MemLp (fun y => A y-1) ⊤ (labelSlabMeasure T) →
    ∀ {N₀ N₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ →
    (∀ᵐ t ∂timeMeasure T, let f (x : Space) := spatialOperatorEntries (A (t,x)-1)
      ContDiff ℝ ∞ (fun x : Space => A (t,x)) ∧ CoordinateL2Bound f b N₀ ∧ CoordinateL2Bound f m N₁) →
    let γ := relativeMassResidual ρ v
    (∀ᵐ y ∂slabVolume T, P⁻¹ ≤ ρ y) → MemLp γ ⊤ (slabMassMeasure T ρ) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), Bg [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), Γ [] t x = γ (t,x)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    let Boff (i : ℕ) := weightedInverseBackgroundSobolevNorm i Bg Γ E
    (3:ℝ)^(b+2)*Boff (b+2) ≤ P^a → Boff m ≤ B → T/Real.pi ≤ P^a →
    let Cθ (j : ℕ) := P^(j*(m+1))*Real.exp ((j:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))
    ∀ {F H : ℝ}, 0 ≤ F → 0 ≤ H → B*F ≤ H →
    N₀ ≤ P^a → N₁ ≤ Cθ a*B → labelTimeSobolevNorm p b ≤ P^a*F → labelTimeSobolevNorm p m ≤ Cθ a*H →
    let r := ∫ t, lpNorm (fun x => γ (t,x)) ∞ (volume : Measure Space) ∂timeMeasure T
    let ell := Real.pi/T*Real.exp (-r/2)
    ∃ V R Z : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m V ∧ HasSpatialWeakDerivativesTo m R ∧ HasSpatialWeakDerivativesTo m Z ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (V []) t x = sol.velocity (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (slabSpatialSlices T).symm (R []) t x = sol.kinematics.Dξ (t,x)-γ (t,x) • sol.kinematics.ξ (t,x) ∧
        (slabSpatialSlices T).symm (Z []) t x = sol.kinematics.ξ (t,x)) ∧
      labelTimeSobolevNorm V b ≤ P^d*F ∧ labelTimeSobolevNorm V m ≤ Cθ d*H ∧
      labelTimeSobolevNorm V m+labelTimeSobolevNorm R m+ell*labelTimeSobolevNorm Z m ≤ Cθ d*H := by
  let pairBound := OrdinaryJacobiSolution.exists_finite_physicalL2_pair_of_piola_sobolev_C1 b a hb
  let D := pairBound.choose
  let d₀ := pairBound.choose_spec.choose
  let d₁ := pairBound.choose_spec.choose_spec.choose
  have hD : 0 < D := pairBound.choose_spec.choose_spec.choose_spec.1
  obtain ⟨s,hRate⟩ := OrdinaryJacobiSolution.exists_physicalRate_L2_from_velocity_displacement b a hb
  obtain ⟨d,hBound⟩ := piolaPhysicalL2_original_cost b a d₀ d₁ s D hD
  refine ⟨d,?_⟩
  intro T P hT hP m hbm Y hY hYm hYs detMin Jmax K H₀ H₁ M hd hJ hK hH₀ hH₁ hM
    hJK hKP hdP hH₀P B hB hH₁P hDet hInv Jop Jder hWords hCapY hSlope Geom hGeomLow hGeomHigh X
    C v β βseed c ρ g sol hPres hWm hWp hw flow mass U J hU hJv hCap hv G₀ G₁ hSol p hp hFix hEq A hA
    N₀ N₁ hN₀ hN₁ hCoeff γ hρ hγ Bg Γ E hBg hΓ hBg₀ hΓ₀ hvS hcS hγS Boff hLow hCmp hTπ
    Cθ F H hF hH hBF hN₀P hN₁P hp₀ hp₁ r ell
  obtain ⟨V,Z,hV,hZ,hV₀,hZ₀,hVl,hVh,hZl,hZh⟩ := pairBound.choose_spec.choose_spec.choose_spec.2 hT hP hbm Y hY hYm hYs
    hd hJ hK hH₀ hH₁ hM hJK hKP hdP hH₀P hB hH₁P hDet hInv hWords hCapY hSlope hGeomLow hGeomHigh
    sol hPres hWm hWp hw flow mass hU hJv hCap hv hSol p hp hFix hEq hA hN₀ hN₁ hCoeff
  obtain ⟨R,hR,hR₀,_,hRh⟩ := hRate hP m hbm c sol hρ hv hγ Bg Γ E hBg hΓ hBg₀ hΓ₀ hvS hcS hγS hLow
    V Z hV hZ hV₀ hZ₀
  have hr : 0 ≤ r := integral_nonneg fun _ => lpNorm_nonneg
  have hLift := mul_le_mul_of_nonneg_right hCmp (labelTimeSobolevNorm_nonneg Z b)
  have hProduct : 0 ≤ P^s*(correctedMatrixOrder m)^2 :=
    mul_nonneg (pow_nonneg (zero_le_two.trans hP) _) (sq_nonneg _)
  have hRateTop : labelTimeSobolevNorm R m ≤ (2:ℝ)^m*(labelTimeSobolevNorm V m+
      (P^s*(correctedMatrixOrder m)^2)*(labelTimeSobolevNorm Z m+B*labelTimeSobolevNorm Z b)) :=
    hRh.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hLift) hProduct))
      (pow_nonneg zero_le_two m))
  have hFull := hBound hP hT hr hTπ hbm hB hF hH hBF hN₀.le hN₁ (labelTimeSobolevNorm_nonneg p b)
    (labelTimeSobolevNorm_nonneg p m) (labelTimeSobolevNorm_nonneg Z b) (labelTimeSobolevNorm_nonneg Z m)
    (labelTimeSobolevNorm_nonneg V m) hN₀P hN₁P hp₀ hp₁ hVl hVh hZl hZh hRateTop
  refine ⟨V,R,Z,hV,hR,hZ,hV₀,?_,hFull⟩
  filter_upwards [hR₀,hZ₀] with t ht hz
  filter_upwards [ht,hz] with x hx hx'
  exact ⟨hx,hx'⟩

end ChaplyginBlowup.Acoustic
