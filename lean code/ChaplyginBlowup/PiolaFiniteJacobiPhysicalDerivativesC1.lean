import ChaplyginBlowup.PiolaPhysicalSourceReadout
import ChaplyginBlowup.FinitePiolaCoefficientSpatialSlices
import ChaplyginBlowup.PiolaFiniteProjectedEquation
import ChaplyginBlowup.SlabOrderedSpatialCoefficients
import ChaplyginBlowup.LagrangianCoefficientSmoothness
import ChaplyginBlowup.JacobiLabelFixedEquationClosedRates
import ChaplyginBlowup.JacobiOrdinaryExistence
import ChaplyginBlowup.PiolaKineticTimeBounds

/-! Use the physical right hand sides directly in the fixed projection.
The labels d₀ and d₁ represent f₁ and f₀, respectively. In particular the
same source derivatives that are estimated enter the coercive equation
for the given label velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 16000000 in
theorem exists_finitePiolaJacobiDerivatives_of_physicalSourcesC1_to {T κ : ℝ} (hT : 0 < T)
    (n N : ℕ) (hN : 4 ≤ N) (hn : n ≤ N)
    {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ}
    (U J B : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2) (G₀ G₁ : SpaceTime → Space)
    (hU : ActsAsSlabCoefficient U.adjoint (fun z => (massScaledFlowJacobian X ρ z).adjoint))
    (hJ : ActsAsSlabCoefficient (U.adjoint.comp J.adjoint) (fun z =>
      (massScaledFlowJacobian X ρ z).adjoint.comp (velocityJacobian v (flowLift X z)).adjoint))
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, g₀ t x = pullNormalised X ρ G₀ (t,x))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, g₁ t x = pullNormalised X ρ G₁ (t,x))
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, 0 < lagrangianMass X ρ (t,x))
    (hκ : 0 < κ)
    (hCo : ∀ y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal,
      κ*‖y‖^2 ≤ ⟪piolaJacobiOperator hT.le U J B y,y⟫)
    {y : TimeL2 T SpatialL2} (hy : y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal)
    (hEq : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection
      (piolaJacobiOperator hT.le U J B y) =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection
        (piolaJacobiSource hT.le U J g₀ g₁))
    (d₀ d₁ : List Space → spaceFirstL2 T)
    (hd₀ : HasSpatialWeakDerivativesTo n d₀) (hd₁ : HasSpatialWeakDerivativesTo n d₁)
    (hBase₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₀ []) t x =
        (velocityJacobian X (t,x)).adjoint (G₁ (flowLift X (t,x))))
    (hBase₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₁ []) t x = (velocityJacobian X (t,x)).adjoint
        ((velocityJacobian v (flowLift X (t,x))).adjoint (G₁ (flowLift X (t,x)))-
          G₀ (flowLift X (t,x)))) :
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let R (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (velocityJacobian v (flowLift X z)) (β (flowLift X z))
    let dj (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    ActsAsSlabCoefficient (U.adjoint.comp U) H →
    ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint-J+B).comp U)) R →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => H (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => R (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (dj H l) (slabInterior T)) →
    (∀ l, ContDiffOn ℝ 1 (dj R l) (slabInterior T)) →
    ∀ {NG ND : ℝ}, 0 ≤ NG → 0 ≤ ND →
    (∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (fun x => spatialOperatorEntries (H (t,x)-1)) N NG) →
    (∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (fun x => spatialOperatorEntries (R (t,x))) N ND) →
    let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
    let W := slabSpatialPiolaSubspace hT
    ∃ (G D : List Space → SpaceTime → Space →L[ℝ] Space),
      FinitePiolaSpatialCoefficients T N G ∧ FinitePiolaSpatialCoefficients T N D ∧
      (∀ l, EqOn (G l) (dj H l) (slabInterior T : Set SpaceTime)) ∧
      (∀ l, EqOn (D l) (dj R l) (slabInterior T : Set SpaceTime)) ∧
      let A := piolaSpatialProductOperator hT.le G D
      ∃ p : List Space → spaceFirstL2 T,
        p [] = slabSpatialSlices T y ∧ HasSpatialWeakDerivativesTo n p ∧
        ∀ l : List Space, l.length ≤ n →
          p l ∈ W ∧
          W.starProjection (A [] (p l)) =
            W.starProjection (d₀ l+I (d₁ l)-spatialProductCommutator A p l) ∧
          κ*‖p l‖ ≤
            ‖d₀ l-spatialProductCommutator (fun j => piolaSlabProduct (G j)) p l‖+
              (T/Real.pi)*‖d₁ l-spatialProductCommutator (fun j => piolaSlabProduct (D j)) p l‖ := by
  intro H R dj hGram hDrift hHs hRs hHw hRw NG ND hNG hND hNormG hNormD I W
  have gFields := exists_finitePiolaSpatialCoefficients_of_spatialSlices (by omega : 3 ≤ N)
    hHs hHw (1 : Space →L[ℝ] Space) hNG hNormG
  obtain ⟨G,hGform,hG⟩ := gFields
  have dFields := exists_finitePiolaSpatialCoefficients_of_spatialSlices (by omega : 3 ≤ N)
    hRs hRw (0 : Space →L[ℝ] Space) hND (by simpa only [sub_zero] using hNormD)
  obtain ⟨D,hDform,hD⟩ := dFields
  have hGram' := actsAsSlabCoefficient_of_eqOn_slabInterior hGram (hGform [])
  have hDrift' := actsAsSlabCoefficient_of_eqOn_slabInterior hDrift (hDform [])
  let S := slabSpatialSlices T
  obtain ⟨hF₀,hF₁⟩ := piolaJacobiSources_ae_original U J g₀ g₁ G₀ G₁ hU hJ hg₀ hg₁ hMass
  have hRead {F : SpaceTime → Space} {a : spaceFirstL2 T} {b : TimeL2 T SpatialL2}
      (ha : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, S.symm a t x = F (t,x))
      (hb : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, b t x = F (t,x)) :
      a = S b := by
    apply S.symm.injective
    rw [S.symm_apply_apply]
    apply Lp.ext
    filter_upwards [ha,hb] with t ht ht'
    apply Lp.ext
    filter_upwards [ht,ht'] with x hx hx'
    exact hx.trans hx'.symm
  have h₀ : d₀ [] = S (U.adjoint g₁) :=
    hRead (F := fun z => (velocityJacobian X z).adjoint (G₁ (flowLift X z))) hBase₀ hF₀
  have h₁ : d₁ [] = S ((U.adjoint.comp J.adjoint) g₁-U.adjoint g₀) :=
    hRead (F := fun z => (velocityJacobian X z).adjoint
      ((velocityJacobian v (flowLift X z)).adjoint (G₁ (flowLift X z))-G₀ (flowLift X z))) hBase₁ hF₁
  let d (l : List Space) := d₀ l+I (d₁ l)
  have hd : HasSpatialWeakDerivativesTo n d := by
    intro l e hl
    exact (hd₀ l e hl).add ((hd₁ l e hl).compLpL (timeBackwardIntegral (E := Space) hT.le))
  have hdBase : d [] = S (piolaJacobiSource hT.le U J g₀ g₁) := by
    let f := U.adjoint (J.adjoint g₁-g₀)
    have hf : f = (U.adjoint.comp J.adjoint) g₁-U.adjoint g₀ :=
      map_sub U.adjoint (J.adjoint g₁) g₀
    have hInt : S ((timeBackwardIntegral (E := SpatialL2) hT.le) f) = I (S f) :=
      slabSpatialSlices_timeBackwardIntegral hT.le f
    have hd₁base : d₁ [] = S f := h₁.trans (congrArg S hf.symm)
    calc
      d [] = S (U.adjoint g₁)+I (S f) := by
        change d₀ []+I (d₁ []) = _
        exact congrArg₂ (fun a b : spaceFirstL2 T => a+b) h₀ (congrArg I hd₁base)
      _ = S (U.adjoint g₁+(timeBackwardIntegral (E := SpatialL2) hT.le) f) :=
        (congrArg (fun w : spaceFirstL2 T => S (U.adjoint g₁)+w) hInt.symm).trans
          (map_add S (U.adjoint g₁) ((timeBackwardIntegral (E := SpatialL2) hT.le) f)).symm
      _ = _ := rfl
  have sol := exists_piolaJacobiDerivatives_of_finite_coefficients_to hT U J B g₀ g₁ n N hN hn
    G D hG hD hGram' hDrift' hκ hCo hy hEq d hd hdBase
  obtain ⟨p,hp₀,hp,hP⟩ := sol
  refine ⟨G,D,hG,hD,hGform,hDform,p,hp₀,hp,?_⟩
  intro l hl
  obtain ⟨hm,hProj,hBound⟩ := hP l hl
  exact ⟨hm,hProj,piolaProjectedLocalProductDerivative_le hT G D p l (d₀ l) (d₁ l) hBound⟩

/-- Use the coefficient bounds through the requested solution order. -/
theorem exists_finitePiolaJacobiDerivatives_of_physicalSourcesC1 {T κ : ℝ} (hT : 0 < T)
    (n : ℕ) (hn : 4 ≤ n)
    {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ}
    (U J B : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2) (G₀ G₁ : SpaceTime → Space)
    (hU : ActsAsSlabCoefficient U.adjoint (fun z => (massScaledFlowJacobian X ρ z).adjoint))
    (hJ : ActsAsSlabCoefficient (U.adjoint.comp J.adjoint) (fun z =>
      (massScaledFlowJacobian X ρ z).adjoint.comp (velocityJacobian v (flowLift X z)).adjoint))
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, g₀ t x = pullNormalised X ρ G₀ (t,x))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, g₁ t x = pullNormalised X ρ G₁ (t,x))
    (hMass : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, 0 < lagrangianMass X ρ (t,x))
    (hκ : 0 < κ)
    (hCo : ∀ y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal,
      κ*‖y‖^2 ≤ ⟪piolaJacobiOperator hT.le U J B y,y⟫)
    {y : TimeL2 T SpatialL2} (hy : y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal)
    (hEq : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection
      (piolaJacobiOperator hT.le U J B y) =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection
        (piolaJacobiSource hT.le U J g₀ g₁))
    (d₀ d₁ : List Space → spaceFirstL2 T)
    (hd₀ : HasSpatialWeakDerivativesTo n d₀) (hd₁ : HasSpatialWeakDerivativesTo n d₁)
    (hBase₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₀ []) t x =
        (velocityJacobian X (t,x)).adjoint (G₁ (flowLift X (t,x))))
    (hBase₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₁ []) t x = (velocityJacobian X (t,x)).adjoint
        ((velocityJacobian v (flowLift X (t,x))).adjoint (G₁ (flowLift X (t,x)))-
          G₀ (flowLift X (t,x)))) :
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let R (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (velocityJacobian v (flowLift X z)) (β (flowLift X z))
    let dj (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    ActsAsSlabCoefficient (U.adjoint.comp U) H →
    ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint-J+B).comp U)) R →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => H (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => R (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (dj H l) (slabInterior T)) →
    (∀ l, ContDiffOn ℝ 1 (dj R l) (slabInterior T)) →
    ∀ {NG ND : ℝ}, 0 ≤ NG → 0 ≤ ND →
    (∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (fun x => spatialOperatorEntries (H (t,x)-1)) n NG) →
    (∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (fun x => spatialOperatorEntries (R (t,x))) n ND) →
    let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
    let W := slabSpatialPiolaSubspace hT
    ∃ (G D : List Space → SpaceTime → Space →L[ℝ] Space),
      FinitePiolaSpatialCoefficients T n G ∧ FinitePiolaSpatialCoefficients T n D ∧
      (∀ l, EqOn (G l) (dj H l) (slabInterior T : Set SpaceTime)) ∧
      (∀ l, EqOn (D l) (dj R l) (slabInterior T : Set SpaceTime)) ∧
      let A := piolaSpatialProductOperator hT.le G D
      ∃ p : List Space → spaceFirstL2 T,
        p [] = slabSpatialSlices T y ∧ HasSpatialWeakDerivativesTo n p ∧
        ∀ l : List Space, l.length ≤ n →
          p l ∈ W ∧
          W.starProjection (A [] (p l)) =
            W.starProjection (d₀ l+I (d₁ l)-spatialProductCommutator A p l) ∧
          κ*‖p l‖ ≤
            ‖d₀ l-spatialProductCommutator (fun j => piolaSlabProduct (G j)) p l‖+
              (T/Real.pi)*‖d₁ l-spatialProductCommutator (fun j => piolaSlabProduct (D j)) p l‖ :=
  exists_finitePiolaJacobiDerivatives_of_physicalSourcesC1_to hT n n hn le_rfl U J B g₀ g₁ G₀ G₁ hU hJ hg₀ hg₁ hMass
    hκ hCo hy hEq d₀ d₁ hd₀ hd₁ hBase₀ hBase₁

set_option maxHeartbeats 11000000 in
/-- The fixed-space derivatives and the bounds use the velocity of the
given Jacobi solution. The identity at order zero is the one needed to
take the same label trace back to physical coordinates. -/
theorem OrdinaryJacobiSolution.exists_finitePiolaLabelDerivatives_from_physicalSourcesC1_to
    {T a k κ C Cb : ℝ} (hT : 0 < T) (n N : ℕ) (hN : 4 ≤ N) (hn : n ≤ N)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hκ : 0 < κ) (hC : 0 < C) (hCb : 0 ≤ Cb)
    {X v : SpaceTime → Space} {ρ β βseed : SpaceTime → ℝ}
    {F : MassSlabL2 T ρ} (S : OrdinaryJacobiSolution X v ρ βseed F)
    (hCurvature : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t,a)
      jacobiCurvature ρ v y = relativeMassResidual ρ v y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y))
    (hwClosed : ∀ t ∈ Icc 0 T, ∀ x, 0 < lagrangianMass X ρ (t,x))
    (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ)
    (hInv : ∀ t ∈ Icc 0 T, ∀ x, IsUnit (velocityJacobian X (t,x)))
    (hCbd : ∀ t ∈ Icc 0 T, ∀ x,
      ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ C)
    (K B : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hKbd : ∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2)
    (hB : ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1))
    (hBdrift : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      ‖β (flowLift X (t,x)) • velocityJacobian v (flowLift X (t,x))‖ ≤ Cb)
    (hP : ∀ z : Graph T SpatialL2, z ∈ H10 T →
      ‖S.massScaling z.fst‖ ≤ a*‖S.massScaling z.snd‖)
    (hMargin : κ ≤ 1-k*a^2-‖B‖*a-Cb*a^2)
    (hUm : MemLp (massScaledFlowJacobian X ρ) ∞ (labelSlabMeasure T))
    (hJm : MemLp (velocityJacobian v ∘ flowLift X) ∞ (labelSlabMeasure T))
    (g₀ g₁ : TimeL2 T SpatialL2) {G₀ G₁ : SpaceTime → Space}
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, g₀ t x = pullNormalised X ρ G₀ (t,x))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, g₁ t x = pullNormalised X ρ G₁ (t,x))
    (hTwo : solvesJacobiLabel X v ρ β G₀ G₁ S.displacement)
    (d₀ d₁ : List Space → spaceFirstL2 T)
    (hd₀ : HasSpatialWeakDerivativesTo n d₀) (hd₁ : HasSpatialWeakDerivativesTo n d₁)
    (hBase₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₀ []) t x =
        (velocityJacobian X (t,x)).adjoint (G₁ (flowLift X (t,x))))
    (hBase₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₁ []) t x = (velocityJacobian X (t,x)).adjoint
        ((velocityJacobian v (flowLift X (t,x))).adjoint (G₁ (flowLift X (t,x)))-
          G₀ (flowLift X (t,x)))) :
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let R (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (velocityJacobian v (flowLift X z)) (β (flowLift X z))
    let dj (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => H (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => R (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (dj H l) (slabInterior T)) →
    (∀ l, ContDiffOn ℝ 1 (dj R l) (slabInterior T)) →
    ∀ {NG ND : ℝ}, 0 ≤ NG → 0 ≤ ND →
    (∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (fun x => spatialOperatorEntries (H (t,x)-1)) N NG) →
    (∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (fun x => spatialOperatorEntries (R (t,x))) N ND) →
    let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
    let W := slabSpatialPiolaSubspace hT
    ∃ U J : SlabEndomorphism T,
      ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      (∀ p : TimeL2 T SpatialL2, ‖p‖ ≤ C*‖U p‖) ∧
      let margin := κ/(C^2*(1+a*‖J‖)^2)
      0 < margin ∧ margin ≤ (C^2)⁻¹ ∧
      ∃ (G D : List Space → SpaceTime → Space →L[ℝ] Space),
        FinitePiolaSpatialCoefficients T N G ∧ FinitePiolaSpatialCoefficients T N D ∧
        (∀ l, EqOn (G l) (dj H l) (slabInterior T : Set SpaceTime)) ∧
        (∀ l, EqOn (D l) (dj R l) (slabInterior T : Set SpaceTime)) ∧
        let A := piolaSpatialProductOperator hT.le G D
        ∃ p : List Space → spaceFirstL2 T,
          U ((slabSpatialSlices T).symm (p [])) =
            S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst) ∧
          HasSpatialWeakDerivativesTo n p ∧
          ∀ l : List Space, l.length ≤ n →
            p l ∈ W ∧
            W.starProjection (A [] (p l)) =
              W.starProjection (d₀ l+I (d₁ l)-spatialProductCommutator A p l) ∧
            margin*‖p l‖ ≤
              ‖d₀ l-spatialProductCommutator (fun j => piolaSlabProduct (G j)) p l‖+
                (T/Real.pi)*‖d₁ l-spatialProductCommutator (fun j => piolaSlabProduct (D j)) p l‖ := by
  intro H R dj hHs hRs hHw hRw NG ND hNG hND hNormG hNormD I W
  have hMass : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, 0 < lagrangianMass X ρ (t,x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact Eventually.of_forall (hwClosed t (Ioc_subset_Icc_self ht))
  obtain ⟨U,J,hU,hJ,hUadj,hUJadj,hGram,hDrift,hCo,η,_,hy,hEq,hVelocity⟩ :=
    exists_jacobiLabelFixedEquation_of_curvature hT ha hk hκ hC hCb hCurvature flow mass
      hwClosed hInv hCbd K B S.massScaling hK hKbd hB hBdrift S.massScaling_rep
      hP hMargin hUm hJm g₀ g₁ hg₀ hg₁ S.displacement hTwo
  let y := (mapGraph T PiolaSolenoidal.subtypeL η).snd
  let margin := κ/(C^2*(1+a*‖J‖)^2)
  have hOne : 1 ≤ 1+a*‖J‖ := le_add_of_nonneg_right (mul_nonneg ha (norm_nonneg J))
  have hC₂ : 0 < C^2 := pow_pos hC 2
  have hDenom : 0 < C^2*(1+a*‖J‖)^2 :=
    mul_pos hC₂ (pow_pos (zero_lt_one.trans_le hOne) 2)
  have hMarginPos : 0 < margin := div_pos hκ hDenom
  have hκ₁ : κ ≤ 1 := by
    linarith only [hMargin,mul_nonneg hk (sq_nonneg a),mul_nonneg (norm_nonneg B) ha,
      mul_nonneg hCb (sq_nonneg a)]
  have hMarginUpper : margin ≤ (C^2)⁻¹ := calc
    _ ≤ 1/(C^2*(1+a*‖J‖)^2) := div_le_div_of_nonneg_right hκ₁ hDenom.le
    _ ≤ 1/C^2 := one_div_le_one_div_of_le hC₂
      (le_mul_of_one_le_right hC₂.le (one_le_pow₀ hOne))
    _ = _ := one_div _
  have hLower := piolaMassFlow_norm_lower U hU hwClosed hInv hCbd
  obtain ⟨G,D,hG,hD,hGform,hDform,p,hp₀,hp,hProjected⟩ :=
    exists_finitePiolaJacobiDerivatives_of_physicalSourcesC1_to hT n N hN hn U J B g₀ g₁ G₀ G₁ hUadj hUJadj hg₀ hg₁ hMass
      hMarginPos hCo (y := y) hy hEq d₀ d₁ hd₀ hd₁ hBase₀ hBase₁ hGram hDrift hHs hRs hHw hRw hNG hND hNormG hNormD
  refine ⟨U,J,hU,hJ,hLower,hMarginPos,hMarginUpper,G,D,hG,hD,hGform,hDform,p,?_,hp,hProjected⟩
  rw [hp₀,(slabSpatialSlices T).symm_apply_apply]
  exact hVelocity

/-- Use the coefficient bounds through the requested velocity order. -/
theorem OrdinaryJacobiSolution.exists_finitePiolaLabelDerivatives_from_physicalSourcesC1
    {T a k κ C Cb : ℝ} (hT : 0 < T) (n : ℕ) (hn : 4 ≤ n)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hκ : 0 < κ) (hC : 0 < C) (hCb : 0 ≤ Cb)
    {X v : SpaceTime → Space} {ρ β βseed : SpaceTime → ℝ}
    {F : MassSlabL2 T ρ} (S : OrdinaryJacobiSolution X v ρ βseed F)
    (hCurvature : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t,a)
      jacobiCurvature ρ v y = relativeMassResidual ρ v y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y))
    (hwClosed : ∀ t ∈ Icc 0 T, ∀ x, 0 < lagrangianMass X ρ (t,x))
    (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ)
    (hInv : ∀ t ∈ Icc 0 T, ∀ x, IsUnit (velocityJacobian X (t,x)))
    (hCbd : ∀ t ∈ Icc 0 T, ∀ x,
      ‖Real.sqrt (lagrangianMass X ρ (t,x)) • inverseFlowJacobian X (t,x)‖ ≤ C)
    (K B : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hKbd : ∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2)
    (hB : ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1))
    (hBdrift : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      ‖β (flowLift X (t,x)) • velocityJacobian v (flowLift X (t,x))‖ ≤ Cb)
    (hP : ∀ z : Graph T SpatialL2, z ∈ H10 T →
      ‖S.massScaling z.fst‖ ≤ a*‖S.massScaling z.snd‖)
    (hMargin : κ ≤ 1-k*a^2-‖B‖*a-Cb*a^2)
    (hUm : MemLp (massScaledFlowJacobian X ρ) ∞ (labelSlabMeasure T))
    (hJm : MemLp (velocityJacobian v ∘ flowLift X) ∞ (labelSlabMeasure T))
    (g₀ g₁ : TimeL2 T SpatialL2) {G₀ G₁ : SpaceTime → Space}
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, g₀ t x = pullNormalised X ρ G₀ (t,x))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, g₁ t x = pullNormalised X ρ G₁ (t,x))
    (hTwo : solvesJacobiLabel X v ρ β G₀ G₁ S.displacement)
    (d₀ d₁ : List Space → spaceFirstL2 T)
    (hd₀ : HasSpatialWeakDerivativesTo n d₀) (hd₁ : HasSpatialWeakDerivativesTo n d₁)
    (hBase₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₀ []) t x =
        (velocityJacobian X (t,x)).adjoint (G₁ (flowLift X (t,x))))
    (hBase₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      (slabSpatialSlices T).symm (d₁ []) t x = (velocityJacobian X (t,x)).adjoint
        ((velocityJacobian v (flowLift X (t,x))).adjoint (G₁ (flowLift X (t,x)))-
          G₀ (flowLift X (t,x)))) :
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let R (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (velocityJacobian v (flowLift X z)) (β (flowLift X z))
    let dj (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => H (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => R (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (dj H l) (slabInterior T)) →
    (∀ l, ContDiffOn ℝ 1 (dj R l) (slabInterior T)) →
    ∀ {NG ND : ℝ}, 0 ≤ NG → 0 ≤ ND →
    (∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (fun x => spatialOperatorEntries (H (t,x)-1)) n NG) →
    (∀ᵐ t ∂timeMeasure T, CoordinateL2Bound (fun x => spatialOperatorEntries (R (t,x))) n ND) →
    let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
    let W := slabSpatialPiolaSubspace hT
    ∃ U J : SlabEndomorphism T,
      ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      (∀ p : TimeL2 T SpatialL2, ‖p‖ ≤ C*‖U p‖) ∧
      let margin := κ/(C^2*(1+a*‖J‖)^2)
      0 < margin ∧ margin ≤ (C^2)⁻¹ ∧
      ∃ (G D : List Space → SpaceTime → Space →L[ℝ] Space),
        FinitePiolaSpatialCoefficients T n G ∧ FinitePiolaSpatialCoefficients T n D ∧
        (∀ l, EqOn (G l) (dj H l) (slabInterior T : Set SpaceTime)) ∧
        (∀ l, EqOn (D l) (dj R l) (slabInterior T : Set SpaceTime)) ∧
        let A := piolaSpatialProductOperator hT.le G D
        ∃ p : List Space → spaceFirstL2 T,
          U ((slabSpatialSlices T).symm (p [])) =
            S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst) ∧
          HasSpatialWeakDerivativesTo n p ∧
          ∀ l : List Space, l.length ≤ n →
            p l ∈ W ∧
            W.starProjection (A [] (p l)) =
              W.starProjection (d₀ l+I (d₁ l)-spatialProductCommutator A p l) ∧
            margin*‖p l‖ ≤
              ‖d₀ l-spatialProductCommutator (fun j => piolaSlabProduct (G j)) p l‖+
                (T/Real.pi)*‖d₁ l-spatialProductCommutator (fun j => piolaSlabProduct (D j)) p l‖ :=
  S.exists_finitePiolaLabelDerivatives_from_physicalSourcesC1_to hT n n hn le_rfl ha hk hκ hC hCb hCurvature
    hwClosed flow mass hInv hCbd K B hK hKbd hB hBdrift hP hMargin hUm hJm
    g₀ g₁ hg₀ hg₁ hTwo d₀ d₁ hd₀ hd₁ hBase₀ hBase₁

end ChaplyginBlowup.Acoustic
