import ChaplyginBlowup.JacobiLabelExistence
import ChaplyginBlowup.JacobiProjectedTest
import ChaplyginBlowup.JacobiSlabKinematics
import ChaplyginBlowup.LagrangianMovingProjection
import ChaplyginBlowup.TimeVelocityReflection

/-! Velocity recovery from the actual two-source displacement form in labels. -/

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

private theorem slabGram_fixes_range {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : SlabEndomorphism T) (U : ℝ → E →L[ℝ] SpatialL2)
    (W : TimeL2 T E →L[ℝ] TimeL2 T SpatialL2)
    (hP : ∀ q : TimeL2 T SpatialL2, (P q : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => gramProjection (U t) (q t))
    (hW : ∀ w : TimeL2 T E, (W w : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => U t (w t))
    (hGram : ∀ t ∈ Icc 0 T, IsUnit (gramOperator (U t)))
    (w : TimeL2 T E) : P (W w) = W w := by
  apply Lp.ext
  filter_upwards [hP (W w),hW w,ae_restrict_mem measurableSet_Ioc] with t hp hw ht
  change (P (W w)) t = (W w) t
  change (P (W w)) t = gramProjection (U t) ((W w) t) at hp
  change (W w) t = U t (w t) at hw
  exact hp.trans ((congrArg (gramProjection (U t)) hw).trans
    ((gramProjection_eq_self_of_range (U t) (hGram t (Ioc_subset_Icc_self ht)) (w t)).trans hw.symm))

set_option maxHeartbeats 7000000 in
/-- The physical two-source Jacobi variational solution gives the full
normalised velocity remainder graph with the original reflection sign. -/
theorem exists_jacobiLabelVelocityGraph_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    {C : ℝ} (hC : 0 < C)
    (hCbd : ∀ t ∈ Icc 0 T, ∀ a, ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C)
    (K B : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hB : ActsAsSlabCoefficient B (fun q => b (flowLift X q) • 1))
    (g₀ g₁ : TimeL2 T SpatialL2) {G₀ G₁ : SpaceTime → Space}
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₀ t a = Real.sqrt (lagrangianMass X ρ (t,a)) • G₀ (flowLift X (t,a)))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₁ t a = Real.sqrt (lagrangianMass X ρ (t,a)) • G₁ (flowLift X (t,a)))
    (z : Graph T SpatialL2) (hz : solvesJacobiLabel X v ρ b G₀ G₁ z) :
    ∃ M J Γ P : SlabEndomorphism T, ∃ r : H1 (E := SpatialL2) T,
      ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ) ∧
      ‖P‖ ≤ 1 ∧ (∀ q : TimeL2 T SpatialL2, ‖q - (2 : ℝ) • P q‖ = ‖q‖) ∧
      (∀ q : TimeL2 T SpatialL2, (P q : ℝ → SpatialL2) =ᵐ[timeMeasure T]
        fun t => gramProjection (movingVelocityRange f m t) (q t)) ∧
      let velocity := M z.snd - J (M z.fst)
      let remainder := (r : Graph T SpatialL2).fst
      let solenoidalG₁ := P g₁
      let gradientG₁ := g₁ - solenoidalG₁
      P velocity = velocity ∧
      remainder = velocity - solenoidalG₁ ∧
      (r : Graph T SpatialL2).snd = P (g₀ - J.adjoint gradientG₁ - (J - B) solenoidalG₁) +
        ((J - Γ) remainder - (2 : ℝ) • P ((J - Γ) remainder)) + P (B remainder) := by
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
  have hCurv := slabJacobiCurvature_eq_of_contDiffTwo hU hv hρ hρpos hmap hSlab hK hΓa hJa hJ'a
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
  obtain ⟨W,hW,η,_,hVel,hWeak⟩ :=
    exists_projectedJacobiTests (E := SpatialL2) hT PiolaSolenoidal f.forward f.inverse f.gradient f.gradientTimeDerivative
      m.normalise f.forward_continuous f.inverse_continuous f.gradient_continuous
      f.gradientTimeDerivative_continuous m.normalise_continuous f.forward_derivative f.inverse_derivative
      f.gradient_derivative f.inverse_mul_forward f.forward_mul_inverse (fun _ ht => m.normalise_commutes f ht)
      M J J' K Γ B hM hJ hJ' (fun _ hw => massNormalisedGraph_mem_H10 hT m M Γ hM hΓ hw)
      hCurv hComm hΓip z hz.1.1 hZ g₀ g₁ hEq
  let D (t : ℝ) := f.gradient t - m.halfResidual t
  have hD : ContinuousOn D (Icc 0 T) := f.gradient_continuous.sub m.halfResidual_continuous
  have hDae (u : TimeL2 T SpatialL2) :
      ((J - Γ) u : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => D t (u t) := by
    filter_upwards [hJ u, hΓ u, Lp.coeFn_sub (J u) (Γ u)] with t hj hγ hd
    change (J u - Γ u) t = J u t - Γ u t at hd
    change (J u - Γ u) t = f.gradient t (u t) - m.halfResidual t (u t)
    rw [hd,hj,hγ]
  have hGram (t : ℝ) (ht : t ∈ Icc 0 T) : IsUnit (gramOperator (movingVelocityRange f m t)) :=
    movingVelocityRange_gram_isUnit f m ht (hw t ht) (hInv t ht) hC (hCbd t ht)
  obtain ⟨P,r,hPn,hPr,hP,hr,hr'⟩ :=
    exists_gramVelocity_reflectedGraph (E := PiolaSolenoidal) (F := SpatialL2) (T := T) hT (movingVelocityRange f m) D
      (movingVelocityRange_continuousOn f m) hD (fun _ ht => movingVelocityRange_hasDerivAt f m ht)
      hGram W hW J Γ B hΓadj hDae η.snd g₀ g₁ hWeak
  have hsol : P (W η.snd) = W η.snd :=
    slabGram_fixes_range P (movingVelocityRange f m) W hP hW hGram η.snd
  have hs : P (M z.snd - J (M z.fst)) = M z.snd - J (M z.fst) :=
    (congrArg P hVel).symm.trans (hsol.trans hVel)
  exact ⟨M,J,Γ,P,r,hMa,hJa,hΓa,hPn,hPr,hP,hs,hr.trans (congrArg (· - P g₁) hVel),hr'⟩

theorem exists_jacobiLabelVelocityGraph {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    {C : ℝ} (hC : 0 < C)
    (hCbd : ∀ t ∈ Icc 0 T, ∀ a, ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C)
    (K B : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hB : ActsAsSlabCoefficient B (fun q => b (flowLift X q) • 1))
    (g₀ g₁ : TimeL2 T SpatialL2) {G₀ G₁ : SpaceTime → Space}
    (hg₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₀ t a = Real.sqrt (lagrangianMass X ρ (t,a)) • G₀ (flowLift X (t,a)))
    (hg₁ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      g₁ t a = Real.sqrt (lagrangianMass X ρ (t,a)) • G₁ (flowLift X (t,a)))
    (z : Graph T SpatialL2) (hz : solvesJacobiLabel X v ρ b G₀ G₁ z) :
    ∃ M J Γ P : SlabEndomorphism T, ∃ r : H1 (E := SpatialL2) T,
      ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ) ∧
      ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) ∧
      ActsAsSlabCoefficient Γ (halfMassResidualCoefficient X v ρ) ∧
      ‖P‖ ≤ 1 ∧ (∀ q : TimeL2 T SpatialL2, ‖q - (2 : ℝ) • P q‖ = ‖q‖) ∧
      (∀ q : TimeL2 T SpatialL2, (P q : ℝ → SpatialL2) =ᵐ[timeMeasure T]
        fun t => gramProjection (movingVelocityRange f m t) (q t)) ∧
      let velocity := M z.snd - J (M z.fst)
      let remainder := (r : Graph T SpatialL2).fst
      let solenoidalG₁ := P g₁
      let gradientG₁ := g₁ - solenoidalG₁
      P velocity = velocity ∧
      remainder = velocity - solenoidalG₁ ∧
      (r : Graph T SpatialL2).snd = P (g₀ - J.adjoint gradientG₁ - (J - B) solenoidalG₁) +
        ((J - Γ) remainder - (2 : ℝ) • P ((J - Γ) remainder)) + P (B remainder) :=
  exists_jacobiLabelVelocityGraph_of_contDiffTwo hT hU
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hρ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hρpos hmap hSlab f m hw hInv hC hCbd K B hK hB g₀ g₁ hg₀ hg₁ z hz

end ChaplyginBlowup.Acoustic
