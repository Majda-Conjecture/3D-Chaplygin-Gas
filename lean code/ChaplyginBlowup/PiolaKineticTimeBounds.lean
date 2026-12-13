import ChaplyginBlowup.PiolaKineticCoefficientTrace
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.PiolaCoefficientSpatialAlgebra

/-! The time bounds required by the kinetic trace come from spatial
derivatives of the flow differential and the physical background. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

def spacetimeSpatialWord (l : List Space) : List SpaceTime :=
  l.map fun e => (0,e)

abbrev BoundedOperatorSpatialWords (n : ℕ) (S : Set SpaceTime)
    (F : SpaceTime → Space →L[ℝ] Space) : Prop :=
  ∀ l : List Space, l.length ≤ n →
    ∃ C : ℝ, ∀ z ∈ S, ‖orderedDerivative (spacetimeSpatialWord l) F z‖ ≤ C

private def operatorAdjoint : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) :=
  ContinuousLinearMap.adjoint

private theorem adjoint_comp_contDiffOn {O : Set SpaceTime} {F : SpaceTime → Space →L[ℝ] Space}
    (hF : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (fun z => (F z).adjoint) O :=
  operatorAdjoint.toContinuousLinearEquiv.contDiff.comp_contDiffOn hF

private theorem boundedOperatorSpatialWords_adjoint {O S : Set SpaceTime} {n : ℕ}
    (hO : IsOpen O) (hS : S ⊆ O) {F : SpaceTime → Space →L[ℝ] Space}
    (hF : ContDiffOn ℝ ∞ F O) (hFbound : BoundedOperatorSpatialWords n S F) :
    BoundedOperatorSpatialWords n S (fun z => (F z).adjoint) := by
  intro l hl
  obtain ⟨C,hC⟩ := hFbound l hl
  refine ⟨C,fun z hz => ?_⟩
  let A := operatorAdjoint.toContinuousLinearEquiv.toContinuousLinearMap
  change ‖orderedDerivative (spacetimeSpatialWord l) (A ∘ F) z‖ ≤ C
  rw [orderedDerivative_map hO (spacetimeSpatialWord l) A hF (hS hz)]
  change ‖operatorAdjoint (orderedDerivative (spacetimeSpatialWord l) F z)‖ ≤ C
  rw [operatorAdjoint.norm_map]
  exact hC z hz

set_option maxHeartbeats 4500000 in
theorem boundedOperatorSpatialWords_mul {O S : Set SpaceTime} {n : ℕ}
    (hO : IsOpen O) (hS : S ⊆ O) {F G : SpaceTime → Space →L[ℝ] Space}
    (hF : ContDiffOn ℝ ∞ F O) (hG : ContDiffOn ℝ ∞ G O)
    (hFbound : BoundedOperatorSpatialWords n S F)
    (hGbound : BoundedOperatorSpatialWords n S G) :
    BoundedOperatorSpatialWords n S (fun z => F z * G z) := by
  intro l hl
  let P := ContinuousLinearMap.compL ℝ Space Space Space
  let B (p : List Space × List Space) (z : SpaceTime) :=
    orderedDerivative (spacetimeSpatialWord p.1) F z * orderedDerivative (spacetimeSpatialWord p.2) G z
  have hEq (z : SpaceTime) (hz : z ∈ S) :
      orderedDerivative (spacetimeSpatialWord l) (fun z => F z * G z) z =
        ((derivativePartitions l).map (fun p => B p z)).sum := by
    have h := orderedDerivative_clm_apply hO (spacetimeSpatialWord l) (P.contDiff.comp_contDiffOn hF)
      hG (hS hz)
    change orderedDerivative (spacetimeSpatialWord l) (fun z => F z * G z) z = _ at h
    rw [h]
    simp only [spacetimeSpatialWord,derivativePartitions_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    exact congrArg
      (fun L : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) =>
        L (orderedDerivative (spacetimeSpatialWord p.2) G z))
      (orderedDerivative_map hO (spacetimeSpatialWord p.1) P hF (hS hz))
  have hSum (s : List (List Space × List Space))
      (hs : ∀ p ∈ s, p.1.length ≤ n ∧ p.2.length ≤ n) :
      ∃ C : ℝ, ∀ z ∈ S, ‖(s.map (fun p => B p z)).sum‖ ≤ C := by
    induction s with
    | nil => exact ⟨0,by simp⟩
    | cons p s ih =>
      have hp := hs p (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨C₁,hC₁⟩ := hFbound p.1 hp.1
      obtain ⟨C₂,hC₂⟩ := hGbound p.2 hp.2
      obtain ⟨C,hC⟩ := ih (fun q hq => hs q (List.mem_cons.mpr (Or.inr hq)))
      refine ⟨max C₁ 0 * max C₂ 0 + C,fun z hz => ?_⟩
      simp only [List.map_cons,List.sum_cons]
      have hB : ‖B p z‖ ≤ max C₁ 0 * max C₂ 0 :=
        (norm_mul_le _ _).trans (mul_le_mul ((hC₁ z hz).trans (le_max_left _ _))
          ((hC₂ z hz).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      exact (norm_add_le _ _).trans (add_le_add hB (hC z hz))
  obtain ⟨C,hC⟩ := hSum (derivativePartitions l) (fun p hp => by
    have hLen := derivativePartitions_length hp
    omega)
  exact ⟨C,fun z hz => (congrArg norm (hEq z hz)).le.trans (hC z hz)⟩

set_option maxHeartbeats 7600000 in
/-- From finite derivative bounds on the two primitive fields, obtain
the regularity needed for the two actual spatial coefficient multipliers. -/
theorem piolaCoefficients_spatialBounds_of_primitive {n : ℕ}
    {O V S : Set SpaceTime} (hO : IsOpen O) (hV : IsOpen V) (hS : S ⊆ O)
    {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v V)
    (hρ : ContDiffOn ℝ ∞ ρ V) (hβ : ContDiffOn ℝ ∞ β V)
    (hMap : MapsTo (flowLift X) O V) (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z) :
    let M := massScaledFlowJacobian X ρ
    let A := velocityJacobian v ∘ flowLift X
    let L (z : SpaceTime) := A z - (A z).adjoint + β (flowLift X z) • 1
    let J (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    (∀ l : List Space, l.length ≤ n → ∃ C : ℝ, ∀ z ∈ S, ‖J M l z‖ ≤ C) →
    (∀ l : List Space, l.length ≤ n → ∃ C : ℝ, ∀ z ∈ S, ‖J L l z‖ ≤ C) →
    let G (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let D (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (A z) (β (flowLift X z))
    ∀ F ∈ ({G,D} : Set (SpaceTime → Space →L[ℝ] Space)),
      (∀ l : List Space, l.length ≤ n → ∃ C : ℝ≥0, ∀ z ∈ S, ‖J F l z‖ ≤ C) ∧
      (∀ l : List Space, l.length < n → ∃ C : ℝ≥0, ∀ z ∈ S,
        ‖(fderiv ℝ (J F l) z).comp (inr ℝ ℝ Space)‖ ≤ C) := by
  intro M A L J hMb hLb G D F hF
  have hM := massScaledFlowJacobian_contDiffOn hO hX hρ hMap hw
  have hLift : ContDiffOn ℝ ∞ (flowLift X) O := contDiff_fst.contDiffOn.prodMk hX
  have hA : ContDiffOn ℝ ∞ A O :=
    (velocityJacobian_contDiffOn hV hv).comp hLift hMap
  have hL : ContDiffOn ℝ ∞ L O :=
    (hA.sub (adjoint_comp_contDiffOn hA)).add ((hβ.comp hLift hMap).smul contDiffOn_const)
  have hMAdj := adjoint_comp_contDiffOn hM
  have hMAdjBound := boundedOperatorSpatialWords_adjoint hO hS hM hMb
  have hGram : EqOn (fun z => (M z).adjoint * M z) G O := fun z hz =>
    (piolaKinetic_eq_massScaledGram (hw z hz).le (velocityJacobian X z)).symm
  have hDrift : EqOn (fun z => ((M z).adjoint * L z * M z).adjoint) D O := fun z hz =>
    (piolaVelocityCoefficient_eq_massScaled (hw z hz).le (velocityJacobian X z)
      (A z) (β (flowLift X z))).symm
  have hTransfer {F₁ F₂ : SpaceTime → Space →L[ℝ] Space}
      (h : EqOn F₁ F₂ O) (hB : BoundedOperatorSpatialWords n S F₁) :
      BoundedOperatorSpatialWords n S F₂ := by
    intro l hl
    obtain ⟨C,hC⟩ := hB l hl
    refine ⟨C,fun z hz => ?_⟩
    rw [← orderedDerivative_congr hO _ h (hS hz)]
    exact hC z hz
  have hBound : BoundedOperatorSpatialWords n S F := by
    rcases mem_insert_iff.mp hF with rfl | hD
    · exact hTransfer hGram (boundedOperatorSpatialWords_mul hO hS hMAdj hM hMAdjBound hMb)
    · rw [mem_singleton_iff.mp hD]
      have hFirst := boundedOperatorSpatialWords_mul hO hS hMAdj hL hMAdjBound hLb
      have hProduct := boundedOperatorSpatialWords_mul hO hS (hMAdj.mul hL) hM hFirst hMb
      exact hTransfer hDrift (boundedOperatorSpatialWords_adjoint hO hS ((hMAdj.mul hL).mul hM) hProduct)
  refine ⟨?_,?_⟩
  · intro l hl
    obtain ⟨C,hC⟩ := hBound l hl
    exact ⟨⟨max C 0,le_max_right _ _⟩,fun z hz => (hC z hz).trans (le_max_left _ _)⟩
  · intro l hl
    have hLen (i : Fin 3) : (axis i::l).length ≤ n := hl
    choose C hC using fun i : Fin 3 => hBound (axis i::l) (hLen i)
    refine ⟨⟨∑ i, max (C i) 0,Finset.sum_nonneg fun i _ => le_max_right _ _⟩,?_⟩
    intro z hz
    change ‖(fderiv ℝ (J F l) z).comp (inr ℝ ℝ Space)‖ ≤ ∑ i : Fin 3, max (C i) 0
    refine (opNorm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => ?_)
    change ‖J F (axis i::l) z‖ ≤ max (C i) 0
    exact (hC i z hz).trans (le_max_left _ _)

set_option maxHeartbeats 7600000 in
theorem exists_piolaKinetic_time_bounds_from_spatial_jets {T : ℝ} (n : ℕ)
    {O V : Set SpaceTime} (hO : IsOpen O) (hV : IsOpen V)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v V) (hρ : ContDiffOn ℝ ∞ ρ V)
    (hMap : MapsTo (flowLift X) O V) (hPos : ∀ z ∈ V, 0 < ρ z)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    let M := massScaledFlowJacobian X ρ
    let A (z : SpaceTime) := halfResidualVelocityJacobian v (relativeMassResidual ρ v) (flowLift X z)
    let w (l : List Space) := l.map fun e => ((0,e) : SpaceTime)
    let Bounds (F : SpaceTime → Space →L[ℝ] Space) := ∀ l : List Space, l.length ≤ n →
      ∃ B : ℝ, ∀ z ∈ S, ‖orderedDerivative (w l) F z‖ ≤ B
    Bounds M → Bounds A →
    let H (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    ∀ l : List Space, l.length ≤ n → ∃ B D : ℝ, 0 ≤ D ∧
      (∀ z ∈ S, ‖orderedDerivative (w l) H z‖ ≤ B) ∧
      ∀ z ∈ S, ‖directional (1,0) (orderedDerivative (w l) H) z‖ ≤ D := by
  intro S M A w Bounds hMb hAb H
  have hM : ContDiffOn ℝ ∞ M O := massScaledFlowJacobian_contDiffOn hO hX hρ hMap hw
  have hLift : ContDiffOn ℝ ∞ (flowLift X) O := contDiff_fst.contDiffOn.prodMk hX
  let γ := relativeMassResidual ρ v
  have hγ : ContDiffOn ℝ ∞ γ V := relativeMassResidual_contDiffOn hV hρ hv (fun z hz => (hPos z hz).ne')
  have hA : ContDiffOn ℝ ∞ A O := by
    have hj := velocityJacobian_contDiffOn hV hv
    have hg := (hγ.div_const 2).smul
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceTime => (1 : Space →L[ℝ] Space)) V)
    exact (hj.sub hg).comp hLift hMap
  let L (z : SpaceTime) := A z*M z
  let G₁ (z : SpaceTime) := (L z).adjoint*M z
  let G₂ (z : SpaceTime) := (M z).adjoint*L z
  have hL : ContDiffOn ℝ ∞ L O := hA.mul hM
  have hLb : Bounds L := boundedOperatorSpatialWords_mul hO hSlab hA hM hAb hMb
  have hAdjM := adjoint_comp_contDiffOn hM
  have hAdjL := adjoint_comp_contDiffOn hL
  have hMbAdj := boundedOperatorSpatialWords_adjoint hO hSlab hM hMb
  have hLbAdj := boundedOperatorSpatialWords_adjoint hO hSlab hL hLb
  have hG₁ : ContDiffOn ℝ ∞ G₁ O := hAdjL.mul hM
  have hG₂ : ContDiffOn ℝ ∞ G₂ O := hAdjM.mul hL
  have hG₁b : Bounds G₁ := boundedOperatorSpatialWords_mul hO hSlab hAdjL hM hLbAdj hMb
  have hG₂b : Bounds G₂ := boundedOperatorSpatialWords_mul hO hSlab hAdjM hL hMbAdj hLb
  have hGram : EqOn (fun z => (M z).adjoint*M z) H O := fun z hz =>
    piolaKinetic_eq_scaledGram (hw z hz).le (velocityJacobian X z)
  have hMass : EqOn (materialDerivative v ρ) (fun z => (γ z-spatialDivergence v z)*ρ z) V :=
    fun z hz => materialDerivative_eq_of_relativeMassResidual (hPos z hz).ne'
  intro l hl
  obtain ⟨B,hB⟩ := boundedOperatorSpatialWords_mul hO hSlab hAdjM hM hMbAdj hMb l hl
  obtain ⟨D₁,hD₁⟩ := hG₁b l hl
  obtain ⟨D₂,hD₂⟩ := hG₂b l hl
  have hTime := (piolaKinetic_spatialJets_timeDerivative hO hV hX hv hρ hMap hw hFlow hMass l).2
  refine ⟨B,max D₁ 0+max D₂ 0,add_nonneg (le_max_right _ _) (le_max_right _ _),?_,?_⟩
  · intro z hz
    rw [← orderedDerivative_congr hO (w l) hGram (hSlab hz)]
    exact hB z hz
  · intro z hz
    have he := hTime (hSlab hz)
    change directional (1,0) (orderedDerivative (w l) H) z =
      orderedDerivative (w l) (fun z => G₁ z+G₂ z) z at he
    rw [he,orderedDerivative_add hO (w l) hG₁ hG₂ (hSlab hz)]
    exact (norm_add_le _ _).trans (add_le_add
      ((hD₁ z hz).trans (le_max_left _ _)) ((hD₂ z hz).trans (le_max_left _ _)))

end ChaplyginBlowup.Acoustic
