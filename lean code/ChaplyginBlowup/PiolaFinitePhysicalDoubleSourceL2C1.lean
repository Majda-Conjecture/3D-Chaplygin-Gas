import ChaplyginBlowup.PiolaFiniteJacobiPhysicalDerivativesC1
import ChaplyginBlowup.PiolaVelocityTraceFromSources
import ChaplyginBlowup.PiolaFiniteLabelCubicBoundC1
import ChaplyginBlowup.PiolaPrimitiveCoordinateBoundsC1
import ChaplyginBlowup.PiolaCoefficientTraceInputsC1

/-! The fixed-coordinate estimate for the time derivative of the given Jacobi
displacement. Both label sources have only square integrability in time. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 20000000 in
theorem OrdinaryJacobiSolution.exists_finitePiolaLabelL2_of_physicalDoubleSourceC1
    (b a : ℕ) (hb : 4 ≤ b) :
    ∃ dFixed d : ℕ, ∀ {T P aₚ k κ C Cb Jmax : ℝ} (hT : 0 < T), 2 ≤ P →
    0 ≤ aₚ → 0 ≤ k → 0 < κ → 0 < C → 0 ≤ Cb → 0 ≤ Jmax →
    C ≤ P^a → κ⁻¹ ≤ P^a → 1+aₚ*Jmax ≤ P^a →
    1+T/Real.pi ≤ P^a →
    ∀ {m : ℕ}, b < m →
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
    ∀ {A₀ A₁ Bkg F₀ F₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ → 1 ≤ Bkg → 0 ≤ F₀ → 0 ≤ F₁ →
    let Z (j : ℕ) := P^(j*(m+1))*Real.exp ((j:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))
    A₀ ≤ P^a → A₁ ≤ Z a*Bkg →
    let Raw (t : I) (j : ℕ) (A' : ℝ) :=
      CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) j A' ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) j A'
    (∀ t, Raw t (b+2) A₀) → (∀ t, Raw t m A₁) →
    labelTimeSobolevNorm d₀ b+labelTimeSobolevNorm d₁ b ≤ P^a*F₀ →
    labelTimeSobolevNorm d₀ m+labelTimeSobolevNorm d₁ m ≤ Z a*(F₁+Bkg*F₀) →
    ∃ (U J : SlabEndomorphism T) (p : List Space → spaceFirstL2 T),
      ActsAsSlabCoefficient U M ∧ ActsAsSlabCoefficient J A ∧
      (∀ q : TimeL2 T SpatialL2, ‖q‖ ≤ C*‖U q‖) ∧
      HasSpatialWeakDerivativesTo m p ∧ (∀ l, l.length ≤ m → p l ∈ slabSpatialPiolaSubspace hT) ∧
      U ((slabSpatialSlices T).symm (p [])) =
        S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst) ∧
      labelTimeSobolevNorm p b ≤ P^dFixed*F₀ ∧
      labelTimeSobolevNorm p m ≤ Z d*(F₁+Bkg*F₀) := by
  obtain ⟨K₀,C₀,hK₀,hC₀,hCoefficients⟩ := exists_piolaCoefficient_traceInputs_of_primitive_spatialSlices
  obtain ⟨Kc,hKc,coordinateBounds⟩ := exists_piolaCoefficient_coordinateL2_bounds_of_primitive_spatialSlices
  obtain ⟨k₀,hk₀⟩ := pow_unbounded_of_one_lt K₀ (by norm_num : (1:ℝ) < 2)
  obtain ⟨c₀,hc₀⟩ := pow_unbounded_of_one_lt C₀ (by norm_num : (1:ℝ) < 2)
  let r := k₀+2*(b+3+a)+a
  let e := max (c₀+r+1) (5*a)
  obtain ⟨dFixed,d,hLabel⟩ := exists_piolaFiniteLabelSobolev_twoOrders_cubicLog_of_spatialSlices b e hb
  refine ⟨dFixed,d,?_⟩
  intro T P aₚ k κ C Cb Jmax hT hP ha hk hκ hC hCb hJmax hCP hκP hJP hTp m hbm I τ
    X v ρ β βseed F S hw hCurvature flow mass hInv hInvB
    K B hK hKB hB hBD hPoincare hMargin M A L HG HR hMs hLs hGs hRs hGw hRw hMm hAm hAmax
    G₀ G₁ g₀ g₁ hg₀ hg₁ hTwo d₀ d₁ hd₀ hd₁ hd₀base hd₁base
    A₀ A₁ Bkg F₀ F₁ hA₀ hA₁ hBg hF₀ hF₁ Z hA₀P hA₁P Raw hLow hHigh hD₀ hD₁
  have hCoords := coordinateBounds hb hbm.le hA₀ hw hMs hLs hLow hHigh
  have hHsl (t : ℝ) (ht : t ∈ Ioo 0 T) := hGs ⟨t,Ioo_subset_Icc_self ht⟩
  have hRsl (t : ℝ) (ht : t ∈ Ioo 0 T) := hRs ⟨t,Ioo_subset_Icc_self ht⟩
  let cap (j : ℕ) (N : ℝ) := Kc*((2:ℝ)^j*A₀+1)^2*N
  have hCap₀ : 0 ≤ cap (b+2) A₀ := by dsimp only [cap]; positivity
  have hCap₁ : 0 ≤ cap m A₁ := by dsimp only [cap]; positivity
  have hHighG : ∀ᵐ t ∂τ, CoordinateL2Bound (fun x => spatialOperatorEntries
      (piolaKinetic (lagrangianMass X ρ (t,x)) (velocityJacobian X (t,x))-1)) m (cap m A₁) :=
    (ae_timeInterior T).mono (fun t ht => (hCoords ⟨t,Ioo_subset_Icc_self ht⟩).2.1)
  have hHighD : ∀ᵐ t ∂τ, CoordinateL2Bound (fun x => spatialOperatorEntries
      (piolaVelocityCoefficient (lagrangianMass X ρ (t,x)) (velocityJacobian X (t,x))
        (velocityJacobian v (flowLift X (t,x))) (β (flowLift X (t,x))))) m (cap m A₁) :=
    (ae_timeInterior T).mono (fun t ht => (hCoords ⟨t,Ioo_subset_Icc_self ht⟩).2.2)
  have hLabels := S.exists_finitePiolaLabelDerivatives_from_physicalSourcesC1 hT m (hb.trans hbm.le)
    ha hk hκ hC hCb hCurvature hw flow mass hInv hInvB K B
    hK hKB hB hBD hPoincare hMargin hMm hAm
    g₀ g₁ hg₀ hg₁ hTwo d₀ d₁ hd₀ hd₁ hd₀base hd₁base hHsl hRsl hGw hRw hCap₁ hCap₁ hHighG hHighD
  obtain ⟨U,J,hU,hJ,hLower,hMarginPos,hMarginUpper,G,D,hG,hD,hGform,hDform,p,hIdentity,hp,hProjected⟩ :=
    hLabels
  have hGbase := boundedPiolaSpatialCoefficients_of_spatialSlices (show 1 ≤ b by omega)
    hHsl hGw (1 : Space →L[ℝ] Space) hCap₀
    ((ae_timeInterior T).mono (fun t ht => (hCoords ⟨t,Ioo_subset_Icc_self ht⟩).1.1)) G hGform
  have hDbase := boundedPiolaSpatialCoefficients_of_spatialSlices (show 1 ≤ b by omega)
    hRsl hRw (0 : Space →L[ℝ] Space) hCap₀
    (by
      filter_upwards [ae_timeInterior T] with t ht
      simpa only [sub_zero] using (hCoords ⟨t,Ioo_subset_Icc_self ht⟩).1.2) D hDform
  let margin := κ/(C^2*(1+aₚ*‖J‖)^2)
  have hJB := slabCoefficient_norm_le hJmax hJ hAmax
  have hJcost : 1+aₚ*‖J‖ ≤ P^a :=
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hJB ha)).trans hJP
  have hκ₁ : κ ≤ 1 := by
    linarith only [hMargin,mul_nonneg hk (sq_nonneg aₚ),mul_nonneg (norm_nonneg B) ha,
      mul_nonneg hCb (sq_nonneg aₚ)]
  have hInverseMargin : margin⁻¹ ≤ P^(5*a) :=
    (piolaTrace_margin_of_inverseFlow a hP hC hκ hκ₁ ha (norm_nonneg J) hCP hκP hJcost).2.2
  obtain ⟨_,_,hGcap,hDcap,_⟩ :=
    hCoefficients hb le_rfl hA₀ hw hMs hLs hLow
      (fun t => ⟨fun l hl => (hLow t).1 l (by omega),fun l hl => (hLow t).2 l (by omega)⟩)
      G D hGbase hDbase hGs hRs hGw hRw hGform hDform
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hKa : K₀ ≤ P^k₀ := hk₀.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hCa : C₀ ≤ P^c₀ := hc₀.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hPower {x y : ℝ} (hx : 1 ≤ x) (hy : 2 ≤ y) : x+1 ≤ y*x := calc
    _ ≤ x+x := add_le_add le_rfl hx
    _ = 2*x := (two_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hy (zero_le_one.trans hx)
  have hPfixed {n : ℕ} (hn : n ≤ b+2) : K₀*((2:ℝ)^n*A₀+1)^2*A₀ ≤ P^r := by
    let j := b+2+a
    have hj : 1 ≤ P^j := one_le_pow₀ hP₁
    have hMul : (2:ℝ)^n*A₀ ≤ P^j := by
      rw [show j = b+2+a from rfl,pow_add]
      exact mul_le_mul ((pow_le_pow_left₀ zero_le_two hP _).trans (pow_le_pow_right₀ hP₁ hn))
        hA₀P hA₀.le (by positivity)
    have hSum : (2:ℝ)^n*A₀+1 ≤ P^(j+1) :=
      (add_le_add hMul (le_refl (1:ℝ))).trans ((hPower hj hP).trans_eq (pow_succ' P j).symm)
    calc
      _ ≤ P^k₀*(P^(j+1))^2*P^a :=
        mul_le_mul (mul_le_mul hKa (pow_le_pow_left₀ (by positivity) hSum _) (by positivity)
          (by positivity)) hA₀P hA₀.le (by positivity)
      _ = _ := by
        rw [← pow_mul,← pow_add,← pow_add]
        exact congrArg (fun i : ℕ => P^i) (by dsimp only [r,j]; omega)
  have hOperator : 1+C₀*(K₀*((2:ℝ)^(b+2)*A₀+1)^2*A₀) ≤ P^e := by
    have hProduct : C₀*(K₀*((2:ℝ)^(b+2)*A₀+1)^2*A₀) ≤ P^(c₀+r) := by
      rw [pow_add P c₀ r]
      exact mul_le_mul hCa (hPfixed le_rfl) (by positivity) (by positivity)
    calc
      _ ≤ P^(c₀+r)+1 := by simpa only [add_comm (1:ℝ)] using (add_le_add (le_refl (1:ℝ)) hProduct)
      _ ≤ P^(c₀+r+1) := (hPower (one_le_pow₀ hP₁) hP).trans_eq (pow_succ' P (c₀+r)).symm
      _ ≤ P^e := pow_le_pow_right₀ hP₁ (le_max_left _ _)
  have hRaw : ∀ᵐ t ∂timeMeasure T,
      let Bound (j : ℕ) (A : ℝ) := ∀ l : List (Fin 3), l.length ≤ j →
        let U := orderedDerivative (l.map axis) (fun x => spatialOperatorEntries (M (t,x)-1))
        let W := orderedDerivative (l.map axis) (fun x => spatialOperatorEntries (L (t,x)))
        MemLp U 2 (volume : Measure Space) ∧ MemLp W 2 (volume : Measure Space) ∧
          lpNorm U 2 volume ≤ A ∧ lpNorm W 2 volume ≤ A
      Bound b A₀ ∧ Bound m A₁ := by
    filter_upwards [ae_timeInterior T] with t ht
    let t₀ : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have hBoth {n : ℕ} {A : ℝ} (h : Raw t₀ n A) (l : List (Fin 3)) (hl : l.length ≤ n) :
        let U := orderedDerivative (l.map axis) (fun x => spatialOperatorEntries (M (t,x)-1))
        let W := orderedDerivative (l.map axis) (fun x => spatialOperatorEntries (L (t,x)))
        MemLp U 2 (volume : Measure Space) ∧ MemLp W 2 (volume : Measure Space) ∧
          lpNorm U 2 volume ≤ A ∧ lpNorm W 2 volume ≤ A :=
      ⟨(h.1 l hl).1,(h.2 l hl).1,(h.1 l hl).2,(h.2 l hl).2⟩
    exact ⟨fun l hl => hBoth (hLow t₀) l (by omega),hBoth (hHigh t₀)⟩
  have hPow5 : 5*a ≤ e := le_max_right _ _
  have hae : a ≤ e := le_trans (by omega : a ≤ 5*a) hPow5
  have hWide : P^a ≤ P^e := pow_le_pow_right₀ hP₁ hae
  have hLog : 0 ≤ Real.log ((m:ℝ)+2) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m])
  have hZ : Z a ≤ Z e := by
    apply mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ hae)) _
      (Real.exp_pos _).le (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hae) (by positivity))
  have hEst := hLabel (T := T) (P := P) (κ := margin) hT hP hMarginPos
    (hInverseMargin.trans (pow_le_pow_right₀ hP₁ hPow5)) (hTp.trans hWide)
    (fun z hz => hw z.1 (Ioo_subset_Icc_self hz.1) z.2)
    (fun t ht => spatialOperatorEntries.contDiff.comp ((hMs ⟨t,Ioo_subset_Icc_self ht⟩).sub contDiff_const))
    (fun t ht => spatialOperatorEntries.contDiff.comp (hLs ⟨t,Ioo_subset_Icc_self ht⟩))
    hHsl hRsl hGw hRw (m := m) hbm.le
    (B₀ := A₀) (B₁ := A₁) (Bsup := P^e) (B := Bkg) hA₀ hA₁ (by positivity) hBg
    (hA₀P.trans hWide) le_rfl (hA₁P.trans (mul_le_mul_of_nonneg_right hZ (zero_le_one.trans hBg)))
    hRaw G D hG hD hGbase hDbase hGform hDform
    (fun l _ hl => (hGcap l hl).mono fun _ h => h.trans hOperator)
    (fun l _ hl => (hDcap l hl).mono fun _ h => h.trans hOperator)
    p d₀ d₁ hp (fun l hl => (hProjected l hl).2.2) hF₀ hF₁
    (hD₀.trans (mul_le_mul_of_nonneg_right hWide hF₀))
    (hD₁.trans (mul_le_mul_of_nonneg_right hZ (add_nonneg hF₁ (mul_nonneg (zero_le_one.trans hBg) hF₀))))
  exact ⟨U,J,p,hU,hJ,hLower,hp,fun l hl => (hProjected l hl).1,hIdentity,hEst⟩

end ChaplyginBlowup.Acoustic
