import ChaplyginBlowup.JacobiLabelPiolaTests
import ChaplyginBlowup.NormalisedMaterialEquation
import ChaplyginBlowup.PiolaSlabCoefficients
import ChaplyginBlowup.PiolaSourceCoefficientJets
import ChaplyginBlowup.PiolaLabelCoercivity
import ChaplyginBlowup.SlabCoefficientBounds

/-! The fixed projected equation uses the very same double-endpoint
displacement, actual mass and velocity multipliers, and coercivity margin. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 2900000 in
private theorem slabCoefficient_adjoint_of_memLp {T : ℝ}
    {A : SpaceTime → Space →L[ℝ] Space} (hA : MemLp A ⊤ (labelSlabMeasure T))
    {M : SlabEndomorphism T} (hM : ActsAsSlabCoefficient M A) :
    ActsAsSlabCoefficient M.adjoint (fun q => (A q).adjoint) := by
  let C := lpNorm A ⊤ (labelSlabMeasure T)
  let D (q : SpaceTime) := (A q).adjoint
  have hB : ∀ᵐ q ∂labelSlabMeasure T, ‖D q‖ ≤ C := by
    filter_upwards [ae_le_lpNorm_exponent_top hA] with q h
    simpa only [D,LinearIsometryEquiv.norm_map] using h
  have hD : MemLp D ⊤ (labelSlabMeasure T) :=
    memLp_top_of_bound (adjoint.continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable) C hB
  obtain ⟨N,_,hN⟩ := exists_slabOperator_of_memLp (lpNorm_nonneg : 0 ≤ C) hD hB
  have hAdj := slabCoefficient_adjoint_eq hM (N := N) hN
  rw [hAdj]
  exact hN

set_option maxHeartbeats 23500000 in
theorem exists_jacobiLabelFixedEquation {T a k κ C Cb : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hκ : 0 < κ) (hC : 0 < C) (hCb : 0 ≤ Cb)
    {O V : Set SpaceTime} (hV : IsOpen V) {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v V) (hρ : ContDiffOn ℝ ∞ ρ V) (hPos : ∀ y ∈ V, 0 < ρ y)
    (hMap : MapsTo (flowLift X) O V) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    (hCbd : ∀ t ∈ Icc 0 T, ∀ a,
      ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C)
    (K B M : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hKbd : ∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2)
    (hB : ActsAsSlabCoefficient B (fun q => b (flowLift X q) • 1))
    (hBdrift : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      ‖b (flowLift X (t,a)) • velocityJacobian v (flowLift X (t,a))‖ ≤ Cb)
    (hM : ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ))
    (hP : ∀ z : Graph T SpatialL2, z ∈ H10 T → ‖M z.fst‖ ≤ a*‖M z.snd‖)
    (hMargin : κ ≤ 1-k*a^2-‖B‖*a-Cb*a^2)
    (hUm : MemLp (massScaledFlowJacobian X ρ) ⊤ (labelSlabMeasure T))
    (hJm : MemLp (velocityJacobian v ∘ flowLift X) ⊤ (labelSlabMeasure T))
    (g₀ g₁ : TimeL2 T SpatialL2) {G₀ G₁ : SpaceTime → Space}
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₀ t a = pullNormalised X ρ G₀ (t,a))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₁ t a = pullNormalised X ρ G₁ (t,a))
    (z : Graph T SpatialL2) (hz : solvesJacobiLabel X v ρ b G₀ G₁ z) :
    ∃ U J : SlabEndomorphism T,
      ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      ActsAsSlabCoefficient U.adjoint (fun q => (massScaledFlowJacobian X ρ q).adjoint) ∧
      ActsAsSlabCoefficient (U.adjoint.comp J.adjoint) (fun q =>
        (massScaledFlowJacobian X ρ q).adjoint.comp (velocityJacobian v (flowLift X q)).adjoint) ∧
      ActsAsSlabCoefficient (U.adjoint.comp U) (fun q =>
        piolaKinetic (lagrangianMass X ρ q) (velocityJacobian X q)) ∧
      ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint-J+B).comp U)) (fun q =>
        piolaVelocityCoefficient (lagrangianMass X ρ q) (velocityJacobian X q)
          (velocityJacobian v (flowLift X q)) (b (flowLift X q))) ∧
      let W := meanZeroTimeSubspace hT.le PiolaSolenoidal
      let L := piolaJacobiOperator hT.le U J B
      (∀ y ∈ W, (κ/(C^2*(1+a*‖J‖)^2))*‖y‖^2 ≤ ⟪L y,y⟫) ∧
      ∃ η : Graph T PiolaSolenoidal, η ∈ H10 T ∧
        let q := (mapGraph T PiolaSolenoidal.subtypeL η).snd
        q ∈ W ∧ W.starProjection (L q) = W.starProjection (piolaJacobiSource hT.le U J g₀ g₁) ∧
        U q = M z.snd-J (M z.fst) := by
  have hTests := exists_jacobiLabelPiolaTests hT hV hv hρ hPos hMap hSlab f m K B hK hB
    g₀ g₁ hg₀ hg₁ z hz
  rcases hTests with ⟨M',J,Γ,hM',hJ,hΓ,hJact,hΓact,W,hW,η,hη,hVel,hWeak⟩
  have hId : M' = M := slabCoefficient_unique hM' hM
  have hAmbient := exists_ambientPiolaMassFlow f m
  rcases hAmbient with ⟨U,hU,hUact⟩
  have hW' : W = U.comp (PiolaSolenoidal.subtypeL.compLpL 2 (timeMeasure T)) :=
    ambientPiolaMassFlow_comp_subtype f m U W hUact hW
  have hProjected := restrictedPiolaTests_give_ambientEquation hT U J B W hW' g₀ g₁ η hη hWeak
  have hq := hProjected.1
  have hEq := hProjected.2
  let q := (mapGraph T PiolaSolenoidal.subtypeL η).snd
  have hUq : U q = M z.snd-J (M z.fst) := by
    rw [hId,hW',comp_apply] at hVel
    simpa only [q,mapGraph_snd] using hVel
  have hUt := slabCoefficient_adjoint_of_memLp hUm hU
  have hJt := slabCoefficient_adjoint_of_memLp hJm hJ
  have hwp : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), 0 ≤ lagrangianMass X ρ (t,a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Eventually.of_forall fun a => (hw t (Ioc_subset_Icc_self ht) a).le
  have hSlabCoefficients := piolaJacobiSlabCoefficients U J B hU hUt hJ hJt hB hwp
  have hGram := hSlabCoefficients.1
  have hDrift := hSlabCoefficients.2
  have hNormalisation := exists_timeOperator_action m.normalise m.normalise_continuous
  rcases hNormalisation with ⟨M₀,hMact⟩
  have hM₀ : ActsAsSlabCoefficient M₀ (massNormalisationCoefficient X ρ) :=
    actsAsSlabCoefficient_of_timeAction hMact m.normalise_ae
  rw [slabCoefficient_unique hM₀ hM] at hMact
  have hUL := piolaMassFlow_norm_lower U hU hw hInv hCbd
  refine ⟨U,J,hU,hJ,hUt,piolaJacobiSourceSlabCoefficients U J hUt hJt,hGram,hDrift,?_,
    η,hη,hq,hEq,hUq⟩
  have hTimeDerivative := exists_timeOperator_action f.gradientTimeDerivative
    f.gradientTimeDerivative_continuous
  rcases hTimeDerivative with ⟨J',hJ'act⟩
  have hJ' := actsAsSlabCoefficient_of_timeAction
    (A := materialDerivative v (velocityJacobian v) ∘ flowLift X) hJ'act f.gradientTimeDerivative_ae
  have hCurv := slabJacobiCurvature_eq hV hv hρ hPos hMap hSlab hK hΓ hJ hJ'
  have hSym (p q : TimeL2 T SpatialL2) : ⟪p,Γ q⟫ = ⟪Γ p,q⟫ := by
    rw [← adjoint_inner_left,halfMassResidual_slab_adjoint hΓ]
  have hb : ‖B.comp J‖ ≤ Cb := by
    apply slabCoefficient_norm_le hCb (slabCoefficient_comp hB hJ)
    filter_upwards [hBdrift] with t ht
    filter_upwards [ht] with x hx
    let w := flowLift X (t,x)
    let A := velocityJacobian v w
    change ‖(b w • (1 : Space →L[ℝ] Space)).comp A‖ ≤ Cb
    rw [ContinuousLinearMap.smul_comp]
    change ‖b w • ((1 : Space →L[ℝ] Space)*A)‖ ≤ Cb
    rwa [one_mul]
  have hMargin' : κ ≤ 1-k*a^2-‖B‖*a-‖B.comp J‖*a^2 :=
    hMargin.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) _)
  exact piolaJacobiOperator_coercive_of_labelForm hT ha hk hκ hC f m U M J J' Γ K B
    hUact hMact hJact hJ'act hΓact hCurv (halfMassResidual_slab_commutes hΓ hJ) hSym
    hUL hKbd hP hMargin'

end ChaplyginBlowup.Acoustic
