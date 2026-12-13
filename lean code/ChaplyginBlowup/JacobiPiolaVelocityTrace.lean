import ChaplyginBlowup.PiolaKineticCoefficientTrace
import ChaplyginBlowup.JacobiSlabProductTrace

/-! The two-source Jacobi velocity is continuous in the actual finite
Sobolev derivative family. The recovery acts on the same solution of the
projected equation, with precisely the two differentiated sources. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 20500000 in
theorem exists_jacobiPiolaVelocity_traceJets_of_spatialEquation {T C : ℝ}
    (hT : 0 < T) (hC : 0 < C) (n : ℕ)
    {O V : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hρ : ContDiffOn ℝ ∞ ρ V)
    (hMap : MapsTo (flowLift X) O V) (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    (hBound : ∀ t ∈ Icc 0 T, ∀ a,
      ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C)
    {G D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (U : SlabEndomorphism T)
    (g₁ y : TimeL2 T SpatialL2) (p u d₀ d₁ : List Space → spaceFirstL2 T)
    (Q : List Space → Trace T SpatialL2)
    (hp : HasSpatialWeakDerivativesTo n p) (hu : HasSpatialWeakDerivativesTo n u)
    (hd₀ : HasSpatialWeakDerivativesTo n d₀)
    (hQ : ∀ t, HasSpatialWeakDerivativesTo n (fun l => Q l t))
    (hQ₀ : traceToLp hT.le (Q []) = g₁)
    (hp₀ : p [] = slabSpatialSlices T y) (hu₀ : u [] = slabSpatialSlices T (U y))
    (hSource : d₀ [] = slabSpatialSlices T (U.adjoint g₁)) :
    let M := massScaledFlowJacobian X ρ
    let B (z : SpaceTime) := (M z).adjoint
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let der (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    ActsAsSlabCoefficient U M → ActsAsSlabCoefficient U.adjoint B →
    (∀ l : List Space, l.length ≤ n → EqOn (G l) (der H l) (slabInterior T : Set SpaceTime)) →
    (∀ F ∈ ({M,H} : Set (SpaceTime → Space →L[ℝ] Space)),
      ∀ l : List Space, l.length ≤ n → ∃ C' D' : ℝ, 0 ≤ D' ∧
        (∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖der F l z‖ ≤ C') ∧
        ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1,0) (der F l) z‖ ≤ D') →
    (∀ l : List Space, l.length ≤ n →
      let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
      let W := slabSpatialPiolaSubspace hT
      let A := piolaSpatialOperatorsTo hT.le n hG hD
      p l ∈ W ∧ W.starProjection (A [] (p l)) =
        W.starProjection (d₀ l+I (d₁ l)-spatialWeakCommutator A p l)) →
    ∃ Z : List Space → Trace T SpatialL2,
      traceToLp hT.le (Z []) = U y ∧
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => Z l t)) ∧
      ∀ l : List Space, l.length ≤ n → slabSpatialSlices T (traceToLp hT.le (Z l)) = u l := by
  intro M B H der hUM hUB hG' hReg hEq
  let e := slabSpatialSlices T
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hM : ContDiffOn ℝ ∞ M O := massScaledFlowJacobian_contDiffOn hO hX hρ hMap hw
  have hB : ContDiffOn ℝ ∞ B O := adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn hM
  have hMReg := hReg M (by simp)
  have hBReg (l : List Space) (hl : l.length ≤ n) :
      ∃ C' D' : ℝ, 0 ≤ D' ∧
        (∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖der B l z‖ ≤ C') ∧
        ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1,0) (der B l) z‖ ≤ D' := by
    obtain ⟨C',D',hD',hC',hTime⟩ := hMReg l hl
    let L := adj.toLinearIsometry.toContinuousLinearMap
    have he : EqOn (der B l) (L ∘ der M l) O := orderedDerivative_map hO _ L hM
    refine ⟨C',D',hD',?_,?_⟩
    · intro z hz
      rw [he (hSlab hz)]
      exact (adj.norm_map _).trans_le (hC' z hz)
    · intro z hz
      have hSm := orderedDerivative_contDiffOn hO (l.map fun a => ((0,a) : SpaceTime)) hM
      have hDer := (hSm.contDiffAt (hO.mem_nhds (hSlab hz))).differentiableAt (by simp)
      rw [directional_congr hO (1,0) he (hSlab hz),directional_map L _ hDer]
      exact (adj.norm_map _).trans_le (hTime z hz)
  obtain ⟨MB,hMB,hMBder⟩ := exists_orderedSlabCoefficient_traceOperators n hO hSlab hB hBReg
  obtain ⟨R,hR,hRepR,_⟩ := exists_jacobiSlabProduct_traceJets hT n U.adjoint hUB MB
    (fun t => hMB t [] (Nat.zero_le n)) hMBder Q hQ d₀ hd₀ (by rw [hQ₀,hSource])
  obtain ⟨K,hK,hPhys,hCo⟩ := exists_piolaKinetic_coefficientTraces hT hC n hO hSlab hX hρ hMap hw
    f m hInv hBound G hG' (hReg H (by simp))
  have hκ : 0 < (C^2)⁻¹ := inv_pos.mpr (pow_pos hC 2)
  obtain ⟨Y,hY,hYrep⟩ := exists_piolaSpatialKineticTrace hT hκ n hG hD K hK hPhys hCo p d₀ d₁ R hp hRepR hEq
  have hY₀ : traceToLp hT.le (Y []) = y := e.injective ((hYrep [] (Nat.zero_le n)).1.trans hp₀)
  obtain ⟨MA,hMA,hMAder⟩ := exists_orderedSlabCoefficient_traceOperators n hO hSlab hM hMReg
  obtain ⟨Z,hZ,hRepZ,_⟩ := exists_jacobiSlabProduct_traceJets hT n U hUM MA
    (fun t => hMA t [] (Nat.zero_le n)) hMAder Y hY u hu (by rw [hY₀,hu₀])
  exact ⟨Z,e.injective ((hRepZ [] (Nat.zero_le n)).trans hu₀),hZ,hRepZ⟩

end ChaplyginBlowup.Acoustic
