import ChaplyginBlowup.JacobiCorrectedMaterialClosedRates
import ChaplyginBlowup.CorrectedVelocityMaterialSobolev
import ChaplyginBlowup.CorrectedMaterialOriginalForcing
import ChaplyginBlowup.JacobiVelocityMap
import ChaplyginBlowup.JacobiOrdinaryExistence

/-! The actual double-source displacement yields the physical derivative and the
Sobolev estimate for the same z in the first Dz inequality on page 30. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
theorem exists_displacement_corrected_material_sobolev_closedRates (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d p₀ : ℕ, ∀ {T P a R : ℝ}, 0 < T → 2 ≤ P → |a| ≤ 2 → 1 ≤ R → ∀ m : ℕ, b ≤ m →
    ∀ (v : SpaceTime → Space) (c : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    let ρ (y : SpaceTime) := (c y)⁻¹
    let γ := relativeMassResidual ρ v
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (X Y : SpaceTime → Space),
    ContinuousOn X (slabInterior T) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => X (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => Y (t,x))) → Measurable Y →
    ContDiffOn ℝ 2 v (slabInterior T) → ContDiffOn ℝ 2 ρ (slabInterior T) →
    (∀ y ∈ (slabInterior T : Set SpaceTime), 0 < ρ y) →
    ContinuousOn γ (slabInterior T) → ContinuousOn (lagrangianMass X ρ) (slabInterior T) →
    (∀ (t : I) a, HasDerivWithinAt (fun s => X (s,a)) (v (flowLift X (t,a))) I (t:ℝ)) →
    (∀ (t : I) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) I (t:ℝ)) →
    (∀ y ∈ (slabInterior T : Set SpaceTime), flowLift Y (flowLift X y) = y) →
    (∀ y ∈ (slabInterior T : Set SpaceTime), flowLift X (flowLift Y y) = y) →
    (∀ t ∈ I, ∀ a, 0 < lagrangianMass X ρ (t,a)) →
    (∀ t ∈ I, ∀ y, IsUnit (velocityJacobian X (t,y))) →
    ∀ {C₀ : ℝ}, 0 < C₀ → (∀ t ∈ I, ∀ y, ‖Real.sqrt (lagrangianMass X ρ (t,y)) • inverseFlowJacobian X (t,y)‖ ≤ C₀) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ) →
    ∀ (f : FlowSpatialFamily T X v) (p : MassSpatialFamily T X v ρ) (K B₀ : SlabEndomorphism T),
    let β (y : SpaceTime) := ⟪v y,conjugatingLogGradient a R y.2⟫
    ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) →
    ActsAsSlabCoefficient B₀ (fun y => β (flowLift X y) • 1) →
    ∀ (hA : MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ))
      (hw : MemLp (fun y => β y • (1:Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ))
      (hg : MemLp (fun y => γ y / 2) ∞ (slabMassMeasure T ρ))
      (g₀ g₁ gOrd : MassSlabL2 T ρ) {βseed : SpaceTime → ℝ} (sol : OrdinaryJacobiSolution X v ρ βseed gOrd),
    solvesJacobiLabel X v ρ β g₀ g₁ sol.displacement →
    ∃ (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2) (M J : SlabEndomorphism T)
      (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (F : MassSlabL2 T ρ)
      (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2),
      (∀ g : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ y ∂(volume : Measure Space),
        L g t y = pullNormalised X ρ g (t,y)) ∧
      ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ) ∧ ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      L sol.velocity = M sol.displacement.snd-J (M sol.displacement.fst) ∧ IsSliceSolenoidalProjection ρ Q ∧ Q sol.velocity = sol.velocity ∧
      (∀ g : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N g t x = g (t,x)) ∧
      (∀ g : MassSlabL2 T ρ, IsPhysicalSlabProjection ρ false (N g) (N (Q g))) ∧
      let z := sol.velocity-Q g₁
      let μ := slabMassMeasure T ρ
      let A := operatorFieldOnL2 μ (hA.toLp _)
      let W := operatorFieldOnL2 μ (hw.toLp _)
      let C : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
      let Jγ := operatorFieldOnL2 μ ((C.comp_memLp' hg).toLp _)
      let H := (A-Jγ-Jγ) z
      F = Q (g₀-A.adjoint (g₁-Q g₁)-(A-W) (z+Q g₁))+(H-Q H) ∧
      IsWeakMassMaterialDerivative ρ v z F ∧
      (∀ (V₀ V₁ Z : List Space → spaceFirstL2 T),
      V₀ [] = slabSpatialSlices T (N g₀) → V₁ [] = slabSpatialSlices T (N g₁) → Z [] = slabSpatialSlices T (N z) →
      HasSpatialWeakDerivativesTo m V₀ → HasSpatialWeakDerivativesTo m V₁ → HasSpatialWeakDerivativesTo m Z →
      let g (k : ℕ) := labelTimeSobolevNorm V₀ k+labelTimeSobolevNorm Z k+labelTimeSobolevNorm V₁ k
      HasSlabSobolevBounds b m (N F) (P^d*g b)
        (P^(d*(m+1))*Real.exp (66*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))*(g m+B m*g b))) ∧
      ∀ (a₁ : ℕ) (src : List Space → TimeL2 T EnergySpace) (V : List Space → Trace T SpatialL2)
        (W' : List Space → Trace T EnergySpace) (rate disp : List Space → spaceFirstL2 T),
        let x := ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)
        let C (n : ℕ) := P^(n*(m+1))*Real.exp ((n:ℝ)*x)
        let l := weightedInverseSourceSobolevNorm src b
        let r := ∫ t, lpNorm (fun x => γ (t,x)) ∞ (volume : Measure Space) ∂timeMeasure T
        let h := weightedInverseSourceSobolevNorm src m+weightedInversePhysicalSobolevNorm (m-1) r V W' rate disp+B m*l
        HasSlabSobolevBounds b m (N g₀) (P^a₁*l) (C a₁*h) →
        HasSlabSobolevBounds b m (N g₁) (P^a₁*l) (C a₁*h) →
        HasSlabSobolevBounds b m (N sol.velocity) (P^a₁*l) (C a₁*h) →
        let e := p₀+d+a₁+b+70
        HasSlabSobolevBounds b m (N z) (P^(3*e)*l) (C (4*e)*h) ∧
          HasSlabSobolevBounds b m (N F) (P^(5*e)*l) (C (6*e)*h) := by
  obtain ⟨d,hEst⟩ := exists_correctedVelocity_material_sobolev_bound b a₀ hb
  obtain ⟨p₀,hProjBd⟩ := exists_massProjection_slab_of_sound_background b a₀ (by omega)
  refine ⟨d,p₀,?_⟩
  intro T P a R hT hP ha hR m hbm v c I ρ γ hRan U G E hU hG hU₀ hG₀ hv hc hγ B hlow
    X Y hX hXs hYs hYm hv' hρ hρpos hγc hWc hPath hRate hXY hYX hw' hinv C₀ hC₀ hCbd hpres
    f p K B₀ β hK hB hA hw hg g₀ g₁ gOrd βseed sol hwk
  have hP₀ := zero_lt_two.trans_le hP
  have hRan' (y : SpaceTime) (hy : y ∈ Ioo 0 T ×ˢ (univ : Set Space)) : P⁻¹ ≤ ρ y ∧ ρ y ≤ P := by
    have h := hRan ⟨y.1,Ioo_subset_Icc_self hy.1⟩ y.2
    have hp := (inv_pos.mpr hP₀).trans_le h.1
    exact ⟨(inv_le_inv₀ hP₀ hp).mpr h.2,by simpa only [ρ,inv_inv] using (inv_le_inv₀ hp (inv_pos.mpr hP₀)).mpr h.1⟩
  obtain ⟨L,M,J,Q,u,hL,hM,hJ,hu,hQ,hs,hEq⟩ :=
    exists_correctedMaterialEquation_of_displacement_closedRates hT hX hXs hYs hYm hv' hρ hρpos hγc hWc
      hPath hRate hXY hYX hw' hinv hC₀ hCbd hpres (inv_pos.mpr hP₀) hRan'
      f p K B₀ hK hB hA hw hg g₀ g₁ sol.displacement hwk
  have hSm : MeasurableSet (slabInterior T : Set SpaceTime) := (slabInterior T).isOpen.measurableSet
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) := hWc.aemeasurable hSm
  have hwp : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y :=
    (ae_restrict_mem hSm).mono fun y hy => hw' y.1 (Ioo_subset_Icc_self hy.1) y.2
  have hScaling := slabCoefficient_unique hM sol.massScaling_rep
  obtain ⟨kin⟩ := nonempty_physicalJacobiKinematics hpres hwm hwp L hL hJ hA hu
  rw [hScaling] at kin
  have hSame := kin.velocity_unique sol.kinematics L hL
  rw [hSame] at hu hs hEq
  obtain ⟨N,hN,hProj,hBd⟩ := hEst hT hP ha hR m hbm v c hRan U G E hU hG hU₀ hG₀ hv hc hγ hlow Q hQ hA hw hg
  let z := sol.velocity-Q g₁
  let μ := slabMassMeasure T ρ
  let A := operatorFieldOnL2 μ (hA.toLp _)
  let W := operatorFieldOnL2 μ (hw.toLp _)
  let S : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  let Rγ := operatorFieldOnL2 μ ((S.comp_memLp' hg).toLp _)
  let H := (A-Rγ-Rγ) z
  let F := Q (g₀-A.adjoint (g₁-Q g₁)-(A-W) (z+Q g₁))+(H-Q H)
  change IsWeakMassMaterialDerivative ρ v z F at hEq
  refine ⟨L,M,J,Q,F,N,hL,hM,hJ,hu,hQ,hs,hN,hProj,rfl,hEq,hBd g₀ g₁ sol.velocity,?_⟩
  intro a₁ src V W' rate disp x C l r h hg₀ hg₁ hvₛ e
  have hBₘ : 0 ≤ B m := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hPest := hProjBd hT hP m hbm c γ v hRan U G E hU hG hU₀ hG₀ hv hc hγ hlow
  have hpG {l' h' : ℝ} (hG₁ : HasSlabSobolevBounds b m (N g₁) l' h') :
      HasSlabSobolevBounds b m (N (Q g₁)) (P^p₀*l') (P^(p₀*(m+1))*Real.exp (11*x)*(h'+B m*l')) := by
    obtain ⟨Y',hY₀,hY,hl,hh⟩ := hG₁
    have hp' : IsPhysicalSlabProjection ρ false ((slabSpatialSlices T).symm (Y' [])) (N (Q g₁)) := by
      rw [hY₀,LinearIsometryEquiv.symm_apply_apply]
      exact hProj g₁
    obtain ⟨J',hJ₀,hJ',hb',hm'⟩ := hPest Y' hY _ false hp'
    refine ⟨J',hJ₀,hJ',hb'.trans (mul_le_mul_of_nonneg_left hl (pow_nonneg hP₀.le _)),hm'.trans ?_⟩
    rw [show 11*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2) = 11*x by dsimp only [x]; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hh (mul_le_mul_of_nonneg_left hl hBₘ)) (by positivity)
  have hF₁ := hBd g₀ g₁ sol.velocity
  have hBound := correctedMaterial_original_forcing_bound (p := p₀) (d := d) (a := a₁) hT hP hBₘ
    (N g₀) (N g₁) (N sol.velocity) (N (Q g₁)) (N F) src r V W' rate disp hpG
    (fun V₀ V₁ Z h₀ h₁ hz hV₀ hV₁ hZ => by
      have hz' : Z [] = slabSpatialSlices T (N (sol.velocity-Q g₁)) := by
        rw [map_sub N sol.velocity (Q g₁)]
        exact hz
      have hk := hF₁ V₀ V₁ Z h₀ h₁ hz' hV₀ hV₁ hZ
      simpa only [mul_assoc] using hk) hg₀ hg₁ hvₛ
  rw [map_sub N sol.velocity (Q g₁)]
  exact hBound

end ChaplyginBlowup.Acoustic
