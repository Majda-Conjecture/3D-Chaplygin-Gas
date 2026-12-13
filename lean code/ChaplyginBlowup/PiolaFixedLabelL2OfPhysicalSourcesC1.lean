import ChaplyginBlowup.PiolaFiniteJacobiPhysicalDerivativesC1
import ChaplyginBlowup.PiolaFiniteFixedOrderBudget
import ChaplyginBlowup.PiolaFixedSobolevBudget
import ChaplyginBlowup.PiolaVelocityTraceFromSources
import ChaplyginBlowup.PiolaPrimitiveCoordinateBoundsC1
import ChaplyginBlowup.PiolaCoefficientTraceInputsC1

/-! Fixed-order part of the Piola estimate in the supplement.
At a step up to the fixed base order, both matrix coefficients are
bounded multipliers through the requested order. The source is only
differentiated up to that step, including when the step is the first. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 2800000 in
private theorem fixedPiolaLabel_powerBudget
    {P T margin A₀ C₀ K₀ S₀ S₁ : ℝ} {b a m q : ℕ}
    (hP : 2 ≤ P) (hT : 0 < T) (hMarginPos : 0 < margin) (hA₀ : 0 < A₀)
    (hC₀ : 0 < C₀) (hK₀ : 0 < K₀) (hS₀ : 0 ≤ S₀) (hS₁ : 0 ≤ S₁)
    (hmb : m ≤ b) (hq : 1 + C₀*K₀ < (2:ℝ)^q)
    (hA₀P : A₀ ≤ P^a) (hTp : 1+T/Real.pi ≤ P^a) (hInvMargin : margin⁻¹ ≤ P^(5*a)) :
    let s := b+2+a
    let dB := q+2*(s+1)+a+1
    let dR := 6*a+b+dB+1
    let Bcap := 1+C₀*(K₀*((2:ℝ)^(b+2)*A₀+1)^2*A₀)
    let R₀ := max 2 ((1+T/Real.pi)*(2:ℝ)^m*Bcap/margin)
    let D₀ := S₀+(T/Real.pi)*S₁
    (2:ℝ)^m*(R₀^(1+2*m)*(D₀/margin)) ≤ P^(b+dR*(1+2*b)+6*a)*(S₀+S₁) := by
  intro s dB dR Bcap R₀ D₀
  have hD₀ : 0 ≤ D₀ := add_nonneg hS₀ (mul_nonneg (by positivity) hS₁)
  have hBcap : 0 ≤ Bcap := by dsimp only [Bcap]; positivity
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hKcost : C₀*K₀ ≤ P^q :=
    (le_add_of_nonneg_left zero_le_one).trans (hq.le.trans (pow_le_pow_left₀ zero_le_two hP _))
  have hTwob : (2:ℝ)^(b+2)*A₀ ≤ P^s := calc
    _ ≤ P^(b+2)*P^a :=
      mul_le_mul (pow_le_pow_left₀ zero_le_two hP _) hA₀P hA₀.le (by positivity)
    _ = _ := (pow_add P (b+2) a).symm
  have hS : (2:ℝ)^(b+2)*A₀+1 ≤ P^(s+1) := calc
    _ ≤ P^s+P^s := add_le_add hTwob (one_le_pow₀ hP₁)
    _ = 2*P^s := (two_mul _).symm
    _ ≤ P*P^s := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := (pow_succ' _ _).symm
  have hCoeff : C₀*(K₀*((2:ℝ)^(b+2)*A₀+1)^2*A₀) ≤ P^(q+2*(s+1)+a) := calc
    _ = (C₀*K₀)*((2:ℝ)^(b+2)*A₀+1)^2*A₀ := by ring
    _ ≤ P^q*(P^(s+1))^2*P^a :=
      mul_le_mul (mul_le_mul hKcost (pow_le_pow_left₀ (by positivity) hS _) (by positivity)
        (by positivity)) hA₀P hA₀.le (by positivity)
    _ = _ := by rw [← pow_mul,← pow_add,← pow_add,Nat.mul_comm (s+1) 2]
  have hBpower : Bcap ≤ P^dB := calc
    _ ≤ P^(q+2*(s+1)+a)+P^(q+2*(s+1)+a) :=
      add_le_add (one_le_pow₀ hP₁) hCoeff
    _ = 2*P^(q+2*(s+1)+a) := (two_mul _).symm
    _ ≤ P*P^(q+2*(s+1)+a) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := (pow_succ' _ _).symm
  have hTwoM : (2:ℝ)^m ≤ P^b :=
    (pow_le_pow_left₀ zero_le_two hP _).trans (pow_le_pow_right₀ hP₁ hmb)
  have hR₀ : 0 ≤ R₀ := zero_le_two.trans (le_max_left _ _)
  have hRpow : R₀ ≤ P^dR := by
    dsimp only [R₀]
    apply max_le
    · exact hP.trans (by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ dR by dsimp only [dR]; omega))
    · rw [div_eq_mul_inv]
      calc
        _ ≤ P^a*P^b*P^dB*P^(5*a) :=
          mul_le_mul (mul_le_mul (mul_le_mul hTp hTwoM (by positivity) (by positivity)) hBpower
            hBcap (by positivity)) hInvMargin (inv_nonneg.mpr hMarginPos.le) (by positivity)
        _ ≤ P^dR := by
          rw [← pow_add,← pow_add,← pow_add]
          exact pow_le_pow_right₀ hP₁ (by omega)
  have hRexp : R₀^(1+2*m) ≤ P^(dR*(1+2*b)) := calc
    _ ≤ (P^dR)^(1+2*m) := pow_le_pow_left₀ hR₀ hRpow _
    _ = P^(dR*(1+2*m)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left _ (by omega))
  have hSource : D₀/margin ≤ P^(6*a)*(S₀+S₁) := calc
    _ = margin⁻¹*D₀ := by rw [div_eq_mul_inv,mul_comm]
    _ ≤ P^(5*a)*(P^a*(S₀+S₁)) := by
      refine mul_le_mul hInvMargin ?_ hD₀ (by positivity)
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hS₀ (one_le_pow₀ hP₁))
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans hTp) hS₁)
    _ = _ := by rw [← mul_assoc,← pow_add,show 5*a+a = 6*a by omega]
  calc
    (2:ℝ)^m*(R₀^(1+2*m)*(D₀/margin)) ≤ P^b*(P^(dR*(1+2*b))*(P^(6*a)*(S₀+S₁))) :=
      mul_le_mul hTwoM (mul_le_mul hRexp hSource (div_nonneg hD₀ hMarginPos.le) (by positivity))
        (mul_nonneg (pow_nonneg hR₀ _) (div_nonneg hD₀ hMarginPos.le)) (by positivity)
    _ = _ := by rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]

set_option maxHeartbeats 20000000 in
theorem OrdinaryJacobiSolution.exists_fixedPiolaLabelL2_of_physicalDoubleSourceC1
    (b a : ℕ) (hb : 4 ≤ b) :
    ∃ d : ℕ, ∀ {T P aₚ k κ C Cb Jmax : ℝ} (hT : 0 < T), 2 ≤ P →
    0 ≤ aₚ → 0 ≤ k → 0 < κ → 0 < C → 0 ≤ Cb → 0 ≤ Jmax →
    C ≤ P^a → κ⁻¹ ≤ P^a → 1+aₚ*Jmax ≤ P^a →
    1+T/Real.pi ≤ P^a →
    ∀ {m : ℕ}, m ≤ b →
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ∀ {X v : SpaceTime → Space} {ρ β βseed : SpaceTime → ℝ} {F : MassSlabL2 T ρ},
    ∀ (S : OrdinaryJacobiSolution X v ρ βseed F),
    (∀ t ∈ I, ∀ x, 0 < lagrangianMass X ρ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      let y := flowLift X (t,x)
      jacobiCurvature ρ v y = relativeMassResidual ρ v y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y)) →
    ∀ (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ),
    (∀ t ∈ I, ∀ x, IsUnit (velocityJacobian X (t,x))) →
    (∀ t ∈ I, ∀ x, ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ C) →
    ∀ (K B : SlabEndomorphism T),
    ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) →
    (∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2) →
    ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖β (flowLift X (t,x)) • velocityJacobian v (flowLift X (t,x))‖ ≤ Cb) →
    (∀ z : Graph T SpatialL2, z ∈ H10 T → ‖S.massScaling z.fst‖ ≤ aₚ*‖S.massScaling z.snd‖) →
    κ ≤ 1-k*aₚ^2-‖B‖*aₚ-Cb*aₚ^2 →
    let M := massScaledFlowJacobian X ρ
    let A := velocityJacobian v ∘ flowLift X
    let L (z : SpaceTime) := A z-(A z).adjoint+β (flowLift X z) • 1
    let HG (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let HR (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (A z) (β (flowLift X z))
    (∀ t : I, ContDiff ℝ ∞ (fun x => M (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => L (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => HG (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => HR (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) HG) (slabInterior T)) →
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) HR) (slabInterior T)) →
    MemLp M ∞ (labelSlabMeasure T) → MemLp A ∞ (labelSlabMeasure T) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖A (t,x)‖ ≤ Jmax) →
    ∀ {G₀ G₁ : SpaceTime → Space} (g₀ g₁ : TimeL2 T SpatialL2),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, g₀ t x = pullNormalised X ρ G₀ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, g₁ t x = pullNormalised X ρ G₁ (t,x)) →
    solvesJacobiLabel X v ρ β G₀ G₁ S.displacement →
    ∀ (d₀ d₁ : List Space → spaceFirstL2 T),
    HasSpatialWeakDerivativesTo m d₀ → HasSpatialWeakDerivativesTo m d₁ →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₀ []) t x = (velocityJacobian X (t,x)).adjoint (G₁ (flowLift X (t,x)))) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₁ []) t x = (velocityJacobian X (t,x)).adjoint
        ((velocityJacobian v (flowLift X (t,x))).adjoint (G₁ (flowLift X (t,x)))-G₀ (flowLift X (t,x)))) →
    ∀ {A₀ : ℝ}, 0 < A₀ → A₀ ≤ P^a →
    (∀ t : I, CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) (b+2) A₀ ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) (b+2) A₀) →
    ∃ (U J : SlabEndomorphism T) (p : List Space → spaceFirstL2 T),
      ActsAsSlabCoefficient U M ∧ ActsAsSlabCoefficient J A ∧
      (∀ q : TimeL2 T SpatialL2, ‖q‖ ≤ C*‖U q‖) ∧
      HasSpatialWeakDerivativesTo m p ∧ (∀ l, l.length ≤ m → p l ∈ slabSpatialPiolaSubspace hT) ∧
      U ((slabSpatialSlices T).symm (p [])) =
        S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst) ∧
      labelTimeSobolevNorm p m ≤ P^d*(labelTimeSobolevNorm d₀ m+labelTimeSobolevNorm d₁ m) := by
  obtain ⟨K₀,C₀,hK₀,hC₀,hCoefficients⟩ := exists_piolaCoefficient_traceInputs_of_primitive_spatialSlices
  obtain ⟨Kc,hKc,coordinateBounds⟩ := exists_piolaCoefficient_coordinateL2_bounds_of_primitive_spatialSlices
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (1+C₀*K₀) (by norm_num : (1:ℝ)<2)
  let s := b+2+a
  let dB := q+2*(s+1)+a+1
  let dR := 6*a+b+dB+1
  refine ⟨b+dR*(1+2*b)+6*a,?_⟩
  intro T P aₚ k κ C Cb Jmax hT hP ha hk hκ hC hCb hJmax hCP hκP hJP hTp m hmb I τ
    X v ρ β βseed F S hw hCurvature flow mass hInv hInvB K B hK hKB hB hBD hPoincare hMargin
    M A L HG HR hMs hLs hGs hRs hGw hRw hMm hAm hAmax
    G₀ G₁ g₀ g₁ hg₀ hg₁ hTwo d₀ d₁ hd₀ hd₁ hd₀base hd₁base A₀ hA₀ hA₀P hLow
  let Bcap := 1+C₀*(K₀*((2:ℝ)^(b+2)*A₀+1)^2*A₀)
  let cap := Kc*((2:ℝ)^(b+2)*A₀+1)^2*A₀
  have hcap : 0 ≤ cap := by dsimp only [cap]; positivity
  have hCoords := coordinateBounds hb (show b ≤ b+2 by omega) hA₀ hw hMs hLs hLow hLow
  have hHG : ∀ᵐ t ∂τ, CoordinateL2Bound (fun x => spatialOperatorEntries (HG (t,x)-1)) (b+2) cap :=
    (ae_timeInterior T).mono fun t ht => (hCoords ⟨t,Ioo_subset_Icc_self ht⟩).2.1
  have hHR : ∀ᵐ t ∂τ, CoordinateL2Bound (fun x => spatialOperatorEntries (HR (t,x))) (b+2) cap :=
    (ae_timeInterior T).mono fun t ht => (hCoords ⟨t,Ioo_subset_Icc_self ht⟩).2.2
  obtain ⟨U,J,hU,hJ,hLower,hMarginPos,_,G,D,hG,hD,hGform,hDform,p,hIdentity,hp,hProjected⟩ :=
    S.exists_finitePiolaLabelDerivatives_from_physicalSourcesC1_to hT m (b+2) (by omega) (by omega)
      ha hk hκ hC hCb hCurvature hw flow mass hInv hInvB K B
      hK hKB hB hBD hPoincare hMargin hMm hAm g₀ g₁ hg₀ hg₁ hTwo d₀ d₁ hd₀ hd₁ hd₀base hd₁base
      (fun t ht => hGs ⟨t,Ioo_subset_Icc_self ht⟩) (fun t ht => hRs ⟨t,Ioo_subset_Icc_self ht⟩)
      hGw hRw hcap hcap hHG hHR
  have hGbase : ∀ l : List Space, l.length ≤ b → MemLp (G l) ∞ (labelSlabMeasure T) :=
    fun l hl => hG.bounded l (by omega)
  have hDbase : ∀ l : List Space, l.length ≤ b → MemLp (D l) ∞ (labelSlabMeasure T) :=
    fun l hl => hD.bounded l (by omega)
  obtain ⟨_,_,hGcap,hDcap,_⟩ := hCoefficients hb le_rfl hA₀ hw hMs hLs hLow
    (fun t => ⟨fun l hl => (hLow t).1 l (by omega),fun l hl => (hLow t).2 l (by omega)⟩)
    G D hGbase hDbase hGs hRs hGw hRw hGform hDform
  let margin := κ/(C^2*(1+aₚ*‖J‖)^2)
  have hJB := slabCoefficient_norm_le hJmax hJ hAmax
  have hJcost : 1+aₚ*‖J‖ ≤ P^a :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJB ha)).trans hJP
  have hκ₁ : κ ≤ 1 := by
    linarith only [hMargin,mul_nonneg hk (sq_nonneg aₚ),mul_nonneg (norm_nonneg B) ha,
      mul_nonneg hCb (sq_nonneg aₚ)]
  have hInvMargin : margin⁻¹ ≤ P^(5*a) :=
    (piolaTrace_margin_of_inverseFlow a hP hC hκ hκ₁ ha (norm_nonneg J) hCP hκP hJcost).2.2
  let S₀ := labelTimeSobolevNorm d₀ m
  let S₁ := labelTimeSobolevNorm d₁ m
  let D₀ := S₀+(T/Real.pi)*S₁
  have hS₀ : 0 ≤ S₀ := labelTimeSobolevNorm_nonneg _ _
  have hS₁ : 0 ≤ S₁ := labelTimeSobolevNorm_nonneg _ _
  have hD₀ : 0 ≤ D₀ := add_nonneg hS₀ (mul_nonneg (by positivity) hS₁)
  have hBcap : 0 ≤ Bcap := by dsimp only [Bcap]; positivity
  let R₀ := max 2 ((1+T/Real.pi)*(2:ℝ)^m*Bcap/margin)
  have hWords : ∀ j ≤ m, spatialWordMaximum p j ≤ R₀^(1+2*m)*(D₀/margin) := by
    apply piolaFixedBase_wordMaximum_bound hT.le hMarginPos hBcap hD₀ hmb hGbase hDbase p d₀ d₁
      (fun l _ hl => hGcap l (hl.trans hmb)) (fun l _ hl => hDcap l (hl.trans hmb))
    · intro j hj
      exact add_le_add (spatialWordMaximum_le_labelTimeSobolevNorm d₀ hj)
        (mul_le_mul_of_nonneg_left (spatialWordMaximum_le_labelTimeSobolevNorm d₁ hj) (by positivity))
    · intro l hl
      rw [← spatialProductCommutator_eq_bounded hGbase p l (hl.trans hmb),
        ← spatialProductCommutator_eq_bounded hDbase p l (hl.trans hmb)]
      exact (hProjected l hl).2.2
  refine ⟨U,J,p,hU,hJ,hLower,hp,fun l hl => (hProjected l hl).1,hIdentity,?_⟩
  have hR₀ : 0 ≤ R₀ := zero_le_two.trans (le_max_left _ _)
  have hpNorm := labelTimeSobolevNorm_le_of_wordMaximum p m
    (mul_nonneg (pow_nonneg hR₀ _) (div_nonneg hD₀ hMarginPos.le)) hWords
  exact hpNorm.trans (fixedPiolaLabel_powerBudget hP hT hMarginPos hA₀ hC₀ hK₀ hS₀ hS₁
    hmb hq hA₀P hTp hInvMargin)

end ChaplyginBlowup.Acoustic
