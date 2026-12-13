import ChaplyginBlowup.LeadingProfileFrameWordCost
import ChaplyginBlowup.LeadingProfileActualGramTrace
import ChaplyginBlowup.LeadingProfileClosedAmplitudeRate
import ChaplyginBlowup.ProfileClosedGramUniformOfActualFlow
import ChaplyginBlowup.TransverseClosedFrameTraces
import ChaplyginBlowup.TransverseHistoryExactParticleFlow

/-! Obtain the first wave's actual Gram trace and its finite-order
coefficients from the initialized flow and the original amplitude equation. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational DerivativeWeight

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 27000000 in
/-- Select the actual leading-wave frame with the four costs from the
closed Gram calculation. -/
theorem exists_leadingProfile_frameData_of_actualFlow_with_cost :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T A r H L θ : ℝ} (hT : 0 < T) {O : Set Space} (_ : IsOpen O)
      (X Y v b a : SpaceTime → Space) (f : ℝ → ℝ) (N : ℕ) {m₀ : Space} (hm₀ : m₀ ≠ 0),
    0 ≤ A → 1 ≤ r → 0 ≤ H → 0 ≤ L → 0 < θ → θ ≤ 1 →
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let S₀ := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let D := O ×ˢ (univ : Set ℝ)
    let Ω := I ×ˢ D
    let R₀ := fixedTransverseFrame m₀ hm₀
    let K (j : ℕ) := H*profileTimeFactor L j
    let AΓ := A+θ*(1+A)
    let rΓ := 2*max r (2*r*(1+3*(1+H)^2*(‖R₀.toContinuousLinearMap‖*H)^2))
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S → ContDiff ℝ ∞ f →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ y ∈ O, ∀ t : I, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ z ∈ S, b z ≠ 0) → (∀ z ∈ S₀, ⟪b z,a z⟫_ℝ = 0) →
    (∀ z ∈ S₀, materialDerivative v a z = amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    ProfileTotalJetBound T (velocityJacobian X) N 0 A r K →
    ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 A r K →
    ProfileTotalJetBound T (v ∘ flowLift X) N 0 A r K →
    let cost := closedProfileFrameWordCosts Cs A r H L θ ‖R₀.toContinuousLinearMap‖ N
    let CQ := cost.frame
    let CP := cost.projection
    let CB := cost.generator
    let CV := cost.transport
    ∃ (Q : Space → Trace T (P₂ →L[ℝ] Space))
      (B : (Space × ℝ) → Trace T (P₂ →L[ℝ] P₂)) (W : (Space × ℝ) → Trace T P₂),
      let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
      let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
      let Bf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (B z.2) z.1
      let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
      let adv (z : ℝ × (Space × ℝ)) : Space × ℝ :=
        (velocityJacobian Y (z.1,X (z.1,z.2.1)) (v (z.1,X (z.1,z.2.1))),0)
      let κ (z : ℝ × (Space × ℝ)) := f z.2.2 • a (z.1,X (z.1,z.2.1))
      ContDiffOn ℝ ∞ Qf Ω ∧ ContDiffOn ℝ ∞ P Ω ∧ ContDiffOn ℝ ∞ Bf Ω ∧ ContDiffOn ℝ ∞ Wf Ω ∧
      EqOn Wf (fun z => P z (κ z)) Ω ∧
      (∀ y ∈ O, ∀ (t : I) β, κ (t,(y,β)) = Qf (t,(y,β)) (Wf (t,(y,β)))) ∧
      (∀ x ∈ D, ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W x)) (B x t (W x t)) I (t:ℝ)) ∧
      0 ≤ CQ ∧ 0 ≤ CP ∧ 0 ≤ CB ∧ 0 ≤ CV ∧
      ∀ (t : I) j, j ≤ N → ∀ x ∈ D, ∀ m,
        let jet := fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × (Space × ℝ) → E) =>
          ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F j t) x m‖
        jet Qf ≤ CQ*weight m AΓ rΓ ∧ jet P ≤ CP*weight m AΓ rΓ ∧
        jet Bf ≤ CB*weight m AΓ rΓ ∧ jet adv ≤ CV*weight m AΓ rΓ := by
  obtain ⟨Cs,hCs,hGram⟩ := exists_closedGram_uniformLabelAngle_of_actualFlow (E := P₂)
  refine ⟨Cs,hCs,?_⟩
  intro T A r H L θ hT O hO X Y v b a f N m₀ hm₀ hA hr hH hL hθ hθ₁
    I S S₀ D Ω R₀ K AΓ rΓ hFlow hX hY hv hb ha hf hYX hXY hPhase hBnonzero hPerp hEq hDX hDY hV cost CQ CP CB CV
  obtain ⟨Q,Q₁,V,_,_,_,_,_,hFrame⟩ := exists_transverseClosedFrameTraces_of_actualFlow
    hT hFlow R₀.toContinuousLinearMap hm₀ (range_fixedTransverseFrame m₀ hm₀) hX hv
  have hQ₁ (y : Space) (t : I) : Q₁ y t = (velocityJacobian v (t,X (t,y))).comp (Q y t) := by
    rw [(hFrame y t).2.2.2.1,(hFrame y t).2.2.1]
    rfl
  obtain ⟨hQf,hQ₁f,hPf,_,hFiber,hCQ,_,hCP,hCB,hCV,hBounds⟩ :=
    hGram hT hO X Y v R₀ N Q Q₁ hA hr hH hL hθ hθ₁ hX hY hv hFlow.path_rate hYX hXY
      hDX hDY hV (fun y _ t => (hFrame y t).1) (fun y _ t => hQ₁ y t)
  have hUnit (y : Space) (hy : y ∈ O) (t : I) : IsUnit (gramOperator (Q y t)) :=
    (gramOperator_isUnit_and_inverse_norm_le_of_frameBound (Q y t)
      (show 0 < 1+H by positivity) (hFiber y hy t)).1
  have hRange (y : Space) (hy : y ∈ O) (t : I) :
      b (t,X (t,y)) ≠ 0 ∧ Set.range (Q y t) = {z : Space | ⟪b (t,X (t,y)),z⟫_ℝ = 0} := by
    rw [hPhase y hy t]
    exact (hFrame y t).2.2.2.2.2
  have hTang : EqOn (fun z => ⟪b z,a z⟫_ℝ) 0 S := by
    refine EqOn.of_subset_closure hPerp (hb.continuousOn.inner ha.continuousOn) continuousOn_const
      (prod_mono Ioo_subset_Icc_self Set.Subset.rfl) ?_
    simp only [S,S₀,I,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
  let κ (z : ℝ × (Space × ℝ)) := f z.2.2 • a (z.1,X (z.1,z.2.1))
  have hκ : ContDiffOn ℝ ∞ κ Ω := by
    have hProj : ContDiff ℝ ∞ (fun z : ℝ × (Space × ℝ) => (z.1,z.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hFl : ContDiffOn ℝ ∞ (flowLift X) S := contDiff_fst.contDiffOn.prodMk hX
    have hFlowMap : MapsTo (flowLift X) S S := fun z hz => ⟨hz.1,mem_univ _⟩
    have hProjMap : MapsTo (fun z : ℝ × (Space × ℝ) => (z.1,z.2.1)) Ω S := fun z hz => ⟨hz.1,mem_univ _⟩
    have hAmp := (ha.comp hFl hFlowMap).comp hProj.contDiffOn hProjMap
    exact (hf.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.smul hAmp
  have hPer (y : Space) (_ : y ∈ O) (t : I) (β : ℝ) :
      ⟪b (t,X (t,y)),κ (t,(y,β))⟫_ℝ = 0 := by
    have he : ((t:ℝ),X (t,y)) ∈ S := ⟨t.property,mem_univ _⟩
    have hInner : ⟪b (t,X (t,y)),a (t,X (t,y))⟫_ℝ = 0 := hTang he
    change ⟪b (t,X (t,y)),f β • a (t,X (t,y))⟫_ℝ = 0
    rw [real_inner_smul_right,hInner,mul_zero]
  have hRate := leadingProfile_hasDerivWithinAt_of_amplitudeEquation hT X v b a f hFlow hv hb ha hBnonzero hEq
  obtain ⟨B,W,hB,hW,hBRead,hWRead,hRead,hODE⟩ := exists_leadingProfile_labelTrace_of_actualAmplitude
    (O := O) hT X v b a f Q Q₁ hQ₁f hPf hκ hUnit
    (fun y _ t => ⟨(hFrame y t).2.2.2.2.1,hQ₁ y t⟩) hRange hPer (fun y _ t β => hRate t y β)
  refine ⟨Q,B,W,hQf,hPf,hB,hW,hWRead,hRead,hODE,hCQ,hCP,hCB,hCV,?_⟩
  intro t j hj x hx m jet
  obtain ⟨hQ,_,hP,hBraw,hAdv⟩ := hBounds t j hj x hx.1 m
  let F := fun z : ℝ × (Space × ℝ) => traceExtension hT.le (B z.2) z.1
  let G := fun z : ℝ × (Space × ℝ) => -(2:ℝ) •
    ((Ring.inverse (gramOperator (traceExtension hT.le (Q z.2.1) z.1))).comp
      (traceExtension hT.le (Q z.2.1) z.1).adjoint).comp (traceExtension hT.le (Q₁ z.2.1) z.1)
  have hSl : EqOn (profileSlabTimeSlice T F j t) (profileSlabTimeSlice T G j t) D :=
    fun y hy => iteratedDerivWithin_congr (fun s hs => hBRead (show (s,y) ∈ Ω from ⟨hs,hy⟩)) t.property
  have hJet : orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F j t) x m =
      orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T G j t) x m := by
    apply PiLp.ext
    intro w
    exact orderedDerivative_congr (hO.prod isOpen_univ) _ hSl hx
  refine ⟨hQ,hP,?_,hAdv⟩
  change ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F j t) x m‖ ≤ _
  rw [hJet]
  exact hBraw


set_option maxHeartbeats 14000000 in
theorem exists_leadingProfile_frameData_of_actualFlow :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T A r H L θ : ℝ} (hT : 0 < T) {O : Set Space} (_ : IsOpen O)
      (X Y v b a : SpaceTime → Space) (f : ℝ → ℝ) (N : ℕ) {m₀ : Space} (hm₀ : m₀ ≠ 0),
    0 ≤ A → 1 ≤ r → 0 ≤ H → 0 ≤ L → 0 < θ → θ ≤ 1 →
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let S₀ := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let D := O ×ˢ (univ : Set ℝ)
    let Ω := I ×ˢ D
    let R₀ := fixedTransverseFrame m₀ hm₀
    let K (j : ℕ) := H*profileTimeFactor L j
    let AΓ := A+θ*(1+A)
    let rΓ := 2*max r (2*r*(1+3*(1+H)^2*(‖R₀.toContinuousLinearMap‖*H)^2))
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S → ContDiff ℝ ∞ f →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ y ∈ O, ∀ t : I, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ z ∈ S, b z ≠ 0) → (∀ z ∈ S₀, ⟪b z,a z⟫_ℝ = 0) →
    (∀ z ∈ S₀, materialDerivative v a z = amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    ProfileTotalJetBound T (velocityJacobian X) N 0 A r K →
    ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 A r K →
    ProfileTotalJetBound T (v ∘ flowLift X) N 0 A r K →
    ∃ (Q : Space → Trace T (P₂ →L[ℝ] Space))
      (B : (Space × ℝ) → Trace T (P₂ →L[ℝ] P₂)) (W : (Space × ℝ) → Trace T P₂)
      (CQ CP CB CV : ℝ),
      let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
      let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
      let Bf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (B z.2) z.1
      let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
      let adv (z : ℝ × (Space × ℝ)) : Space × ℝ :=
        (velocityJacobian Y (z.1,X (z.1,z.2.1)) (v (z.1,X (z.1,z.2.1))),0)
      let κ (z : ℝ × (Space × ℝ)) := f z.2.2 • a (z.1,X (z.1,z.2.1))
      ContDiffOn ℝ ∞ Qf Ω ∧ ContDiffOn ℝ ∞ P Ω ∧ ContDiffOn ℝ ∞ Bf Ω ∧ ContDiffOn ℝ ∞ Wf Ω ∧
      EqOn Wf (fun z => P z (κ z)) Ω ∧
      (∀ y ∈ O, ∀ (t : I) β, κ (t,(y,β)) = Qf (t,(y,β)) (Wf (t,(y,β)))) ∧
      (∀ x ∈ D, ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W x)) (B x t (W x t)) I (t:ℝ)) ∧
      0 ≤ CQ ∧ 0 ≤ CP ∧ 0 ≤ CB ∧ 0 ≤ CV ∧
      ∀ (t : I) j, j ≤ N → ∀ x ∈ D, ∀ m,
        let jet := fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × (Space × ℝ) → E) =>
          ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F j t) x m‖
        jet Qf ≤ CQ*weight m AΓ rΓ ∧ jet P ≤ CP*weight m AΓ rΓ ∧
        jet Bf ≤ CB*weight m AΓ rΓ ∧ jet adv ≤ CV*weight m AΓ rΓ := by
  obtain ⟨Cs,hCs,construct⟩ := exists_leadingProfile_frameData_of_actualFlow_with_cost
  refine ⟨Cs,hCs,?_⟩
  intro T A r H L θ hT O hO X Y v b a f N m₀ hm₀ hA hr hH hL hθ hθ₁
    I S S₀ D Ω R₀ K AΓ rΓ hFlow hX hY hv hb ha hf hYX hXY hPhase hBnonzero hPerp hEq hDX hDY hV
  obtain ⟨Q,B,W,h⟩ := construct hT hO X Y v b a f N hm₀ hA hr hH hL hθ hθ₁
    hFlow hX hY hv hb ha hf hYX hXY hPhase hBnonzero hPerp hEq hDX hDY hV
  exact ⟨Q,B,W,_,_,_,_,h⟩

end ChaplyginBlowup.Acoustic
