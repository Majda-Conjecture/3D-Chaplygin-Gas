import ChaplyginBlowup.PiolaPhysicalLabelReadoutL2
import ChaplyginBlowup.NormalisedSlabEquivalence
import ChaplyginBlowup.PiolaFixedSlabProduct
import ChaplyginBlowup.FixedFlowSlabSobolevC1

/-! Return the derivative of the original displacement and its time
primitive to physical space at the fixed orders of the supplement. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz

set_option maxHeartbeats 9000000 in
theorem OrdinaryJacobiSolution.exists_fixed_physicalL2_pair_of_piola_C1
    {T C B : ℝ} (hT : 0 < T) {m N : ℕ} (hm : 1 ≤ m) (hN : 4 ≤ N) (hmN : m+2 ≤ N)
    (Φ : ℝ → Space ≃ₜ Space)
    {v : SpaceTime → Space} {ρ β βseed : SpaceTime → ℝ} {G : MassSlabL2 T ρ}
    (sol : OrdinaryJacobiSolution (fun y => Φ y.1 y.2) v ρ βseed G) :
    let X (y : SpaceTime) := Φ y.1 y.2
    let Y (t : ℝ) := (Φ t).symm
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let S := slabSpatialSlices T
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ) →
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) →
    (∀ t ∈ I, ∀ x, 0 < lagrangianMass X ρ (t,x)) →
    ∀ (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ)
      {U J : SlabEndomorphism T},
    ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ) →
    ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) →
    (∀ p : TimeL2 T SpatialL2, ‖p‖ ≤ C*‖U p‖) →
    MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ) →
    ∀ {G₀ G₁ : SpaceTime → Space}, solvesJacobiLabel X v ρ β G₀ G₁ sol.displacement →
    ∀ (p : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m p →
    (∀ l, l.length ≤ m → p l ∈ slabSpatialPiolaSubspace hT) →
    U (S.symm (p [])) = sol.massScaling sol.displacement.snd-J (sol.massScaling sol.displacement.fst) →
    ∀ (A : List Space → SpaceTime → Space →L[ℝ] Space), FinitePiolaSpatialCoefficients T N A →
    (∀ z ∈ (slabInterior T : Set SpaceTime),
      A [] z = (lagrangianMass X ρ z)⁻¹ • velocityJacobian X z) →
    0 ≤ B → (∀ I : List (Fin 3), I.length ≤ m → ∀ᵐ z ∂labelSlabMeasure T, ‖A (I.map axis) z‖ ≤ B) →
    Measurable (fun z : SpaceTime => Y z.1 z.2) →
    (∀ k, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ k (Y z.1 : Space → Space) z.2)
      (slabInterior T)) →
    ∀ {d Jmap L : ℝ}, 0 < d → 0 ≤ Jmap →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (Y t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (Y t : Space → Space) x).det) ∧
      (volume : Measure Space).map (Y t) ≤ ENNReal.ofReal Jmap • volume ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (Y t : Space → Space) x‖ ≤ L^i) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ∀ x, 0 < (fderiv ℝ (Φ t : Space → Space) x).det) →
    let M := (2:ℝ)^m*(1+(2:ℝ)^m)*B
    let K := (2:ℝ)^m*(((m.factorial:ℝ)*(max 1 L)^m)*Jmap^(1/2:ℝ)*((m+1:ℝ)*(3:ℝ)^m))*(3:ℝ)^(m+1)
    ∃ V Z : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m V ∧ HasSpatialWeakDerivativesTo m Z ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (V []) t x = sol.velocity (t,x)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (Z []) t x = sol.kinematics.ξ (t,x)) ∧
      labelTimeSobolevNorm V m ≤ K*(M*labelTimeSobolevNorm p m) ∧
      labelTimeSobolevNorm Z m ≤ (T/Real.pi)*(K*(M*labelTimeSobolevNorm p m)) := by
  intro X Y I τ S hPres hWm hWp hw flow mass U J hU hJ hLower hv G₀ G₁ hSol p hp hFix hp₀
    A hA hRead hB hCap hYm hY d Jmap L hd hJmap hGeom hInv M K
  have hBack : ∀ z ∈ (slabInterior T : Set SpaceTime),
      flowLift X (flowLift (fun z : SpaceTime => Y z.1 z.2) z) = z :=
    fun z _ => Prod.ext rfl ((Φ z.1).apply_symm_apply z.2)
  have hForward : ∀ z ∈ (slabInterior T : Set SpaceTime),
      flowLift (fun z : SpaceTime => Y z.1 z.2) (flowLift X z) = z :=
    fun z _ => Prod.ext rfl ((Φ z.1).symm_apply_apply z.2)
  obtain ⟨lift,hLift⟩ := exists_normalisedSlabL2Equiv hPres hYm hForward hWm hWp
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hVel := sol.piolaVelocity_pullback_eq hPres hWm hWp hw lift hLift hU hJ hv _ hp₀
  obtain ⟨q,W,hq,_,hId,hTrace,hPrim⟩ := sol.exists_piolaDisplacement_labelJets hT flow mass hw U J
    hU hJ hLower hSol m p hp hFix hp₀
  have hDisp : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ((lagrangianMass X ρ (t,x))⁻¹ • velocityJacobian X (t,x))
      (S.symm (q []) t x) = sol.kinematics.ξ (flowLift X (t,x)) := by
    rw [← (hTrace []).1,S.symm_apply_apply]
    filter_upwards [hId,ae_timeInterior T] with t ht hin
    have hs : (projIcc 0 T hT.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self hin))
    simpa only [hs] using ht
  have hReadout (f : SpaceTime → Space) (u : List Space → spaceFirstL2 T)
      (hu : HasSpatialWeakDerivativesTo m u)
      (hId : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ((lagrangianMass X ρ (t,x))⁻¹ • velocityJacobian X (t,x))
        (S.symm (u []) t x) = f (flowLift X (t,x))) :
      ∃ w : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m w ∧
        (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (w []) t x = f (t,x)) ∧
        labelTimeSobolevNorm w m ≤ K*(M*labelTimeSobolevNorm u m) := by
    have hVel := hA.fixedSlabProduct hN hmN hB hCap u hu
    obtain ⟨hProduct,hProductRep,hProductBound⟩ := hVel
    let uL := piolaOrderedProduct A u
    obtain ⟨w,hw,hwRep,hwBound⟩ :=
      exists_finite_slabPullback_fixedSobolev_of_C1 m hm Y hYm hY hd hJmap hGeom hInv uL hProduct
    have hLabel : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S.symm (uL []) t x = f (flowLift X (t,x)) := by
      filter_upwards [hProductRep,hId,ae_timeInterior T] with t ht hId htI
      filter_upwards [ht,hId] with x h₁ h₂
      exact (h₁.trans (by rw [hRead (t,x) ⟨htI,mem_univ x⟩]; exact h₂))
    refine ⟨w,hw,?_,hwBound.trans (mul_le_mul_of_nonneg_left hProductBound hK)⟩
    filter_upwards [hwRep,hLabel,ae_timeInterior T] with t hw huf ht
    have hQMP : Measure.QuasiMeasurePreserving (Y t : Space → Space) volume volume :=
      ⟨(Y t).continuous.measurable,Measure.absolutelyContinuous_of_le_smul (hGeom t ht).2.2.1⟩
    filter_upwards [hw,hQMP.ae_eq_comp huf] with x hw hux
    refine hw.trans (hux.trans ?_)
    change f (flowLift X (flowLift (fun z : SpaceTime => Y z.1 z.2) (t,x))) = f (t,x)
    rw [hBack (t,x) ⟨ht,mem_univ x⟩]
  obtain ⟨V,hV,hV₀,hVbound⟩ := hReadout _ p hp hVel
  obtain ⟨Z,hZ,hZ₀,hZbound⟩ := hReadout _ q hq hDisp
  have hQ := labelTimeSobolevNorm_le_of_scaled_words (div_nonneg hT.le Real.pi_pos.le) m q p hPrim
  refine ⟨V,Z,hV,hZ,hV₀,hZ₀,hVbound,hZbound.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hM) hK).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
