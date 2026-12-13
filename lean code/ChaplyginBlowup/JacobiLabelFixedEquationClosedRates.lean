import ChaplyginBlowup.JacobiLabelFixedEquation
import ChaplyginBlowup.JacobiSlabCurvaturePointwise

/-! The fixed-space tests and coercivity use the actual curvature
and the original label solution on the entire slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

private def slabTimeAction {T : ℝ} (C : ℝ → SpatialL2 →L[ℝ] SpatialL2)
    (hC : ContinuousOn C (Icc 0 T)) : SlabEndomorphism T :=
  Classical.choose (exists_timeOperator_action (T := T) (G := SpatialL2) (H := SpatialL2) C hC)

private theorem slabTimeAction_ae {T : ℝ} (C : ℝ → SpatialL2 →L[ℝ] SpatialL2)
    (hC : ContinuousOn C (Icc 0 T)) (q : TimeL2 T SpatialL2) :
    (slabTimeAction C hC q : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => C t (q t) :=
  Classical.choose_spec (exists_timeOperator_action (T := T) (G := SpatialL2) (H := SpatialL2) C hC) q

set_option maxHeartbeats 14000000 in
/-- The actual label solution gives the fixed-space velocity tests and the same Piola derivative. -/
theorem exists_jacobiLabelPiolaTests_of_curvature {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hCurvature : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t,a)
      jacobiCurvature ρ v y = relativeMassResidual ρ v y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y))
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (K B : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hB : ActsAsSlabCoefficient B (fun q => b (flowLift X q) • 1))
    (g₀ g₁ : TimeL2 T SpatialL2) {G₀ G₁ : SpaceTime → Space}
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₀ t a = Real.sqrt (lagrangianMass X ρ (t,a)) • G₀ (flowLift X (t,a)))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₁ t a = Real.sqrt (lagrangianMass X ρ (t,a)) • G₁ (flowLift X (t,a)))
    (z : Graph T SpatialL2) (hz : solvesJacobiLabel X v ρ b G₀ G₁ z) :
    ∃ M J Γ : SlabEndomorphism T,
      ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ) ∧
      (∀ q : TimeL2 T SpatialL2, (J q : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => f.gradient t (q t)) ∧
      (∀ q : TimeL2 T SpatialL2, (Γ q : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => m.halfResidual t (q t)) ∧
      ∃ W : TimeL2 T PiolaSolenoidal →L[ℝ] TimeL2 T SpatialL2,
      (∀ q : TimeL2 T PiolaSolenoidal, (W q : ℝ → SpatialL2) =ᵐ[timeMeasure T]
        fun t => movingVelocityRange f m t (q t)) ∧
      ∃ η : Graph T PiolaSolenoidal, η ∈ H10 (E := PiolaSolenoidal) T ∧
      W η.snd = M z.snd - J (M z.fst) ∧
      let velocity := W η.snd
      let F := g₀ - J.adjoint g₁ - (J - J.adjoint - B) velocity
      ∀ θ : Graph T PiolaSolenoidal, θ ∈ H10 (E := PiolaSolenoidal) T →
        ⟪velocity - g₁,W θ.snd⟫ + ⟪F,W θ.fst⟫ = 0 := by
  let M := slabTimeAction (T := T) m.normalise m.normalise_continuous
  let Γ := slabTimeAction (T := T) m.halfResidual m.halfResidual_continuous
  let J := slabTimeAction (T := T) f.gradient f.gradient_continuous
  let J' := slabTimeAction (T := T) f.gradientTimeDerivative f.gradientTimeDerivative_continuous
  have hM := slabTimeAction_ae (T := T) m.normalise m.normalise_continuous
  have hΓ := slabTimeAction_ae (T := T) m.halfResidual m.halfResidual_continuous
  have hJ := slabTimeAction_ae (T := T) f.gradient f.gradient_continuous
  have hJ' := slabTimeAction_ae (T := T) f.gradientTimeDerivative f.gradientTimeDerivative_continuous
  have hMa := actsAsSlabCoefficient_of_timeAction hM m.normalise_ae
  have hΓa := actsAsSlabCoefficient_of_timeAction hΓ m.halfResidual_ae
  have hJa := actsAsSlabCoefficient_of_timeAction (A := velocityJacobian v ∘ flowLift X) hJ f.gradient_ae
  have hJ'a := actsAsSlabCoefficient_of_timeAction
    (A := materialDerivative v (velocityJacobian v) ∘ flowLift X) hJ' f.gradientTimeDerivative_ae
  have hΓadj := halfMassResidual_slab_adjoint hΓa
  have hΓip (x y : TimeL2 T SpatialL2) : ⟪x,Γ y⟫ = ⟪Γ x,y⟫ := by
    calc
      _ = ⟪Γ.adjoint x,y⟫ := (adjoint_inner_left Γ y x).symm
      _ = _ := by rw [hΓadj]
  have hComm := halfMassResidual_slab_commutes hΓa hJa
  have hCurv := slabJacobiCurvature_eq_of_pointwise hCurvature hK hΓa hJa hJ'a
  have hZ : ∀ᵐ t ∂timeMeasure T, f.inverse t (z.fst t) ∈ PiolaSolenoidal :=
    (f.piolaSolenoidal_iff z.fst).mpr hz.1.2
  have hMscale (u : TimeL2 T SpatialL2) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), M u t a = massScaleLabelPath X ρ u t a := by
    simpa only [massScaleLabelPath, massNormalisationCoefficient, smul_apply, one_apply_eq_self] using hMa u
  have hCoeff (u : TimeL2 T SpatialL2) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        let y := flowLift X (t,a)
        K u t a = jacobiCurvature ρ v y (u t a) ∧
        B u t a = b y • u t a ∧ (B.comp J) u t a = b y • velocityJacobian v y (u t a) := by
    filter_upwards [hK u, hB u, (slabCoefficient_comp hB hJa) u] with t htK htB htC
    filter_upwards [htK, htB, htC] with a haK haB haC
    exact ⟨haK, by simpa only [smul_apply, one_apply_eq_self] using haB,
      by simpa only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, Function.comp_apply] using haC⟩
  have hEq (w : Graph T SpatialL2) (hw : w ∈ H10 (E := SpatialL2) T)
      (hV : ∀ᵐ t ∂timeMeasure T, f.inverse t (w.fst t) ∈ PiolaSolenoidal) :
      ⟪M z.snd, M w.snd⟫ - ⟪K (M z.fst), M w.fst⟫ + ⟪B (M z.snd), M w.fst⟫ -
        ⟪B (J (M z.fst)), M w.fst⟫ = -⟪g₀, M w.fst⟫ + ⟪g₁, M w.snd⟫ := by
    let V : Submodule ℝ (Graph T SpatialL2) := ⊤
    have h := hz.2 w ⟨hw,(f.piolaSolenoidal_iff w.fst).mp hV⟩
    rw [jacobiLabelForm_eq V M K B (B.comp J) hMscale hCoeff (⟨z,Submodule.mem_top⟩ : V)
      (⟨w,Submodule.mem_top⟩ : V), jacobiForm_apply] at h
    simpa only [massValue_apply, massDerivative_apply, comp_apply, jacobiLabelSources,
      labelPairing_eq_inner hg₀ (hMscale w.fst), labelPairing_eq_inner hg₁ (hMscale w.snd)] using h
  obtain ⟨W,hW,η,hη,hVel,hWeak⟩ :=
    exists_projectedJacobiTests (E := SpatialL2) hT PiolaSolenoidal f.forward f.inverse f.gradient f.gradientTimeDerivative
      m.normalise f.forward_continuous f.inverse_continuous f.gradient_continuous
      f.gradientTimeDerivative_continuous m.normalise_continuous f.forward_derivative f.inverse_derivative
      f.gradient_derivative f.inverse_mul_forward f.forward_mul_inverse (fun _ ht => m.normalise_commutes f ht)
      M J J' K Γ B hM hJ hJ' (fun _ hw => massNormalisedGraph_mem_H10 hT m M Γ hM hΓ hw)
      hCurv hComm hΓip z hz.1.1 hZ g₀ g₁ hEq
  exact ⟨M,J,Γ,hMa,hJa,hΓa,hJ,hΓ,W,hW,η,hη,hVel,hWeak⟩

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
theorem exists_jacobiLabelFixedEquation_of_curvature {T a k κ C Cb : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hκ : 0 < κ) (hC : 0 < C) (hCb : 0 ≤ Cb)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hCurvature : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t,a)
      jacobiCurvature ρ v y = relativeMassResidual ρ v y • velocityJacobian v y -
        (materialDerivative v (velocityJacobian v) y+velocityJacobian v y*velocityJacobian v y))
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
  have hTests := exists_jacobiLabelPiolaTests_of_curvature hT hCurvature f m K B hK hB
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
  have hCurv := slabJacobiCurvature_eq_of_pointwise hCurvature hK hΓ hJ hJ'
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
