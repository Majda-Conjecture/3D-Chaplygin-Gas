import ChaplyginBlowup.PiolaPhysicalSourceReadout
import ChaplyginBlowup.PiolaCommutatorTrace

/-! Recover the continuous velocity trace from the projected equation
with the physical value source. Its integrable source remains the
second right hand side of that same equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 14000000 in
theorem exists_piolaVelocity_traceJets_of_physicalValueSource
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (n : ℕ)
    {X v G₀ G₁ : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (U J : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2)
    (hU : ActsAsSlabCoefficient U.adjoint (fun z => (massScaledFlowJacobian X ρ z).adjoint))
    (hJ : ActsAsSlabCoefficient (U.adjoint.comp J.adjoint) (fun z =>
      (massScaledFlowJacobian X ρ z).adjoint.comp (velocityJacobian v (flowLift X z)).adjoint))
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₀ t a = pullNormalised X ρ G₀ (t,a))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₁ t a = pullNormalised X ρ G₁ (t,a))
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    {G D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (K : ℝ → List Space → SpatialL2 →L[ℝ] SpatialL2)
    (hK : ∀ l : List Space, l.length ≤ n → ContinuousOn (fun t => K t l) (Icc 0 T))
    (hPhys : ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂timeMeasure T,
      ∀ y : SpatialL2, ∀ᵐ a ∂(volume : Measure Space), K t l y a = G l (t,a) (y a))
    (hCo : ∀ t ∈ Icc 0 T, ∀ y ∈ PiolaSolenoidal, κ*‖y‖^2 ≤ ⟪K t [] y,y⟫)
    (p d₀ d₁ : List Space → spaceFirstL2 T) (hp : HasSpatialWeakDerivativesTo n p)
    (hd₀ : HasSpatialWeakDerivativesTo n d₀)
    (hD₀ : d₀ [] = slabSpatialSlices T (U.adjoint g₁))
    (hEq : ∀ l : List Space, l.length ≤ n →
      let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
      let W := slabSpatialPiolaSubspace hT
      let A := piolaSpatialOperatorsTo hT.le n hG hD
      p l ∈ W ∧ W.starProjection (A [] (p l)) =
        W.starProjection (d₀ l+I (d₁ l)-spatialWeakCommutator A p l))
    (S : List Space → Trace T SpatialL2)
    (hS : ∀ t, HasSpatialWeakDerivativesTo n (fun l => S l t))
    (hS₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      traceExtension hT.le (S []) t a = G₁ (flowLift X (t,a))) :
    let C (t : Icc (0:ℝ) T) (a : Space) := (velocityJacobian X (t,a)).adjoint
    let N := piolaSlabMultiplierTo n hG
    let M := piolaSlabMultiplierTo n hD
    ∀ (hC : ∀ t, ContDiff ℝ ∞ (C t)) (c : List Space → ℝ)
      (hc : ∀ t l a, ‖orderedDerivative l (C t) a‖ ≤ c l),
    (∀ l : List Space, l.length ≤ n → Continuous (fun t =>
      spatialOrderedMultiplier (hC t) c (hc t) l)) →
    ∃ Q Y : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => Q l t) ∧
        HasSpatialWeakDerivativesTo n (fun l => Y l t)) ∧
      ∀ l : List Space, l.length ≤ n →
        ‖d₀ l‖ ≤ Real.sqrt T*‖Q l‖ ∧
        (∀ t, let A := spatialOrderedMultiplier (hC t) c (hc t)
          Q l t = A [] (S l t)+spatialWeakCommutator A (fun j => S j t) l) ∧
        slabSpatialSlices T (traceToLp hT.le (Y l)) = p l ∧
        ∃ R : Trace T SpatialL2,
          (∀ t : Icc (0:ℝ) T, R t = spatialWeakCommutator (K t) (fun j => Y j t) l) ∧
          κ*‖Y l‖ ≤
            2*(‖Q l‖+‖R‖+Real.sqrt T*(‖d₁ l‖+‖spatialWeakCommutator M p l‖+
              ‖M []‖*‖p l‖))+(T⁻¹*Real.sqrt T)*(‖N []‖*‖p l‖) := by
  intro C N M hC c hc hCont
  have hMass : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      0 < lagrangianMass X ρ (t,a) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact Eventually.of_forall (hw t (Ioc_subset_Icc_self ht))
  have hBase : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (d₀ []) t a =
        (velocityJacobian X (t,a)).adjoint (G₁ (flowLift X (t,a))) := by
    rw [hD₀,(slabSpatialSlices T).symm_apply_apply]
    exact (piolaJacobiSources_ae_original U J g₀ g₁ G₀ G₁ hU hJ hg₀ hg₁ hMass).1
  obtain ⟨Q,hQ,hQeq,hQform⟩ := exists_piolaJacobiSource_valueTraceJets_of_pullback
    hT n S hS hS₀ d₀ hd₀ hBase hC c hc hCont
  obtain ⟨Y,hY,hYeq⟩ := exists_piolaSpatialKineticTrace_with_commutators hT hκ n hG hD
    K hK hPhys hCo p d₀ d₁ Q hp (fun l hl => (hQeq l hl).1) hEq
  refine ⟨Q,Y,fun t => ⟨hQ t,hY t⟩,?_⟩
  intro l hl
  exact ⟨(hQeq l hl).2,hQform l hl,(hYeq l hl).1,(hYeq l hl).2⟩

end ChaplyginBlowup.Acoustic
