import ChaplyginBlowup.PiolaPhysicalLabelReadoutL2
import ChaplyginBlowup.PiolaFiniteSourceFlowSobolevC1

/-! Return from the fixed labels to physical R³ by the inverse of the same
particle flow. The argument for velocity uses only square integrability
in time. The displacement carries the additional factor T/π. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational

set_option maxHeartbeats 6500000 in
theorem OrdinaryJacobiSolution.exists_finite_physicalL2_pair_of_piola_sobolev_C1 (b a : ℕ) (hb : 5 ≤ b) :
    ∃ (D : ℝ) (d₀ d₁ : ℕ), 0 < D ∧ ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    ∀ (Y : ℝ → Space ≃ₜ Space),
    (∀ z ∈ (slabInterior T : Set SpaceTime), DifferentiableAt ℝ (fun z : SpaceTime => Y z.1 z.2) z) →
    Measurable (fun z : SpaceTime => Y z.1 z.2) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (Y t : Space → Space)) →
    ∀ {d J K H₀ H₁ L : ℝ}, 0 < d → 1 ≤ J → 1 ≤ K → 0 < H₀ → 0 < H₁ → 0 ≤ L →
    J ≤ 6*K^6 → K ≤ P^a → Real.sqrt (d⁻¹) ≤ P^a → H₀ ≤ P^a →
    ∀ {B : ℝ}, 0 ≤ B → H₁ ≤ P^(a*(m+1))*Real.exp ((a:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))*B →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ (Piola.jacobian (Y t : Space → Space) x).det) →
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
      (∀ x, d ≤ (fderiv ℝ (Y t : Space → Space) x).det) ∧
      (volume : Measure Space).map (Y t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (Y t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (Y t : Space → Space) x‖ ≤ L^j) ∧
      (∀ j ≤ n-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ n-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ H
    Geom b H₀ → Geom m H₁ →
    let X (y : SpaceTime) := (Y y.1).symm y.2
    ∀ {C : ℝ} {v : SpaceTime → Space} {ρ β βseed : SpaceTime → ℝ} {g : MassSlabL2 T ρ}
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
    let k (n : ℕ) := (2:ℝ)^n*((2:ℝ)^n*D)*(3:ℝ)^(n+1)
    let l := labelTimeSobolevNorm p b
    let h := labelTimeSobolevNorm p m
    let lo := (2:ℝ)^b*(l+k b*(2*N₀*l))
    let hi := (2:ℝ)^m*(h+k m*(N₁*l+N₀*h))
    let cost := P^(d₁*(m+1))*Real.exp ((d₁:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))
    ∃ V Z : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m V ∧ HasSpatialWeakDerivativesTo m Z ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (V []) t x = sol.velocity (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (Z []) t x = sol.kinematics.ξ (t,x)) ∧
      labelTimeSobolevNorm V b ≤ P^d₀*lo ∧ labelTimeSobolevNorm V m ≤ cost*(hi+B*lo) ∧
      labelTimeSobolevNorm Z b ≤ (T/Real.pi)*(P^d₀*lo) ∧
      labelTimeSobolevNorm Z m ≤ (T/Real.pi)*(cost*(hi+B*lo)) := by
  let label := OrdinaryJacobiSolution.exists_velocity_displacement_labelL2_from_same_piola
  let pullback := exists_finite_piolaSource_pullbackSobolev_cubicLog_of_C1 b a (by omega)
  let D := label.choose
  let d₀ := pullback.choose
  let d₁ := pullback.choose_spec.choose
  refine ⟨D,d₀,d₁,label.choose_spec.1,?_⟩
  intro T P hT hP m hbm Y hY hYm hYs d Jmax K H₀ H₁ M hd hJ hK hH₀ hH₁ hM
    hJK hKP hdP hH₀P B hB hH₁P hDet hInv Jop Jder hWords hBound hSlope Geom hGeomLow hGeomHigh X
    C v ρ β βseed g sol hPres hWm hWp hw flow mass U J hU hJv hCap hv G₀ G₁ hSol p hp hFix hEq A hA
    N₀ N₁ hN₀ hN₁ hCoeff k l h lo hi cost
  obtain ⟨L,hL⟩ := exists_normalisedSlabL2Equiv (Y := fun z => Y z.1 z.2) hPres hYm
    (fun z _ => Prod.ext rfl ((Y z.1).apply_symm_apply z.2)) hWm hWp
  obtain ⟨Vₗ,Zₗ,hVl,hZl,hVrep,hZrep,hVl₀,hVl₁,hZl₀,hZl₁⟩ := label.choose_spec.2 (T := T) (C := C) (X := X) hT sol hPres hWm hWp hw L hL
    flow mass hU hJv hCap hv hSol hb hbm p hp hFix hEq hA hN₀ hN₁ hCoeff
  have hPull := (Exists.choose_spec (Exists.choose_spec pullback)) hP hbm Y hY hYm hYs hd hJ hK hH₀ hH₁ hM hJK hKP hdP hH₀P hB hH₁P
    hDet hInv hWords hBound hSlope hGeomLow hGeomHigh
  let gV (y : SpaceTime) := sol.velocity (flowLift X y)
  let gZ (y : SpaceTime) := sol.kinematics.ξ (flowLift X y)
  obtain ⟨V,hV,hVr,hV₀,hV₁⟩ := hPull Vₗ gV hVl hVrep
  obtain ⟨Z,hZ,hZr,hZ₀,hZ₁⟩ := hPull Zₗ gZ hZl hZrep
  have hKp : 0 ≤ P^d₀ := pow_nonneg (zero_le_two.trans hP) _
  have hc : 0 ≤ cost := mul_nonneg (pow_nonneg (zero_le_two.trans hP) _) (Real.exp_pos _).le
  refine ⟨V,Z,hV,hZ,?_,?_,hV₀.trans (mul_le_mul_of_nonneg_left hVl₀ hKp),
    hV₁.trans (mul_le_mul_of_nonneg_left (add_le_add hVl₁ (mul_le_mul_of_nonneg_left hVl₀ hB)) hc),
    ?_,?_⟩
  · simpa only [gV,flowLift,X,Homeomorph.symm_apply_apply] using hVr
  · simpa only [gZ,flowLift,X,Homeomorph.symm_apply_apply] using hZr
  · exact (hZ₀.trans (mul_le_mul_of_nonneg_left hZl₀ hKp)).trans_eq (by ring)
  · exact (hZ₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add hZl₁ (mul_le_mul_of_nonneg_left hZl₀ hB)) hc)).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
