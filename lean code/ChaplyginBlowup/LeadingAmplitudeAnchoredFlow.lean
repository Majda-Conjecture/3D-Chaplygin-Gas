import ChaplyginBlowup.LeadingAmplitudeAnchoredSmooth
import ChaplyginBlowup.LeadingHistoryCoordinatesRate
import ChaplyginBlowup.TransverseClosedFrameTraces
import ChaplyginBlowup.ClosedSlabFlowRates

/-! Continue the actual homogeneous ray on the whole closed slab.
Only its actual activation value is needed for the label regularity step. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Ray Variational

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 25000000 in
/-- Read the coordinates and normalized rate from the same physical ray,
before proving any label regularity of its activation value. -/
theorem exists_leadingAmplitude_frameTrace_of_actualFlow
    {T Kf : ℝ} (hT : 0 < T) (hKf : 0 < Kf)
    {O : Set Space}
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (hX : ContDiffOn ℝ ∞ X (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    {m₀ : Space} (hm₀ : m₀ ≠ 0) (Q₀ : E →ₗᵢ[ℝ] Space)
    (hRange : range Q₀ = {a : Space | ⟪m₀,a⟫ = 0})
    (u : Space → ℝ → Space)
    (hInv : ∀ a ∈ O, ∀ t ∈ Icc 0 T, ‖inverseFlowJacobian X (t,a)‖ ≤ Kf)
    (hu : ∀ a ∈ O, ∀ t ∈ Icc 0 T,
      let M := velocityJacobian v (flowLift X (t,a))
      let m := transportedPhaseCovector X m₀ (t,a)
      ⟪m,u a t⟫ = 0 ∧
        HasDerivWithinAt (u a) (amplitudeRhs M m (u a t)) (Icc 0 T) t) :
    ∃ (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (V : Space → Trace T (Space →L[ℝ] Space))
      (W : Space → Trace T E),
      ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Q₁ ∧
      ContDiffOn ℝ ∞ (fun p : SpaceTime => traceExtension hT.le (Q p.2) p.1) (Icc 0 T ×ˢ (univ : Set Space)) ∧
      ContDiffOn ℝ ∞ (fun p : SpaceTime => traceExtension hT.le (Q₁ p.2) p.1) (Icc 0 T ×ˢ (univ : Set Space)) ∧
      (∀ a (t : Icc (0:ℝ) T), Q a t = (velocityJacobian X (t,a)).comp Q₀.toContinuousLinearMap ∧
        V a t = velocityJacobian v (flowLift X (t,a)) ∧
        Q₁ a t = (V a t).comp (Q a t) ∧
        HasDerivWithinAt (traceExtension hT.le (Q a)) (Q₁ a t) (Icc 0 T) (t:ℝ)) ∧
      ∀ a ∈ O, ∀ t : Icc (0:ℝ) T,
        (∀ y : E, ‖y‖ ≤ Kf*‖Q a t y‖) ∧
        W a t = Q₀.toContinuousLinearMap.adjoint (inverseFlowJacobian X (t,a) (u a t)) ∧
        Q a t (W a t) = u a t ∧
        let P := (Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint
        HasDerivWithinAt (traceExtension hT.le (W a)) (-(2:ℝ) • P (Q₁ a t (W a t)))
          (Icc 0 T) (t:ℝ) := by
  let I := Icc (0:ℝ) T
  let R (a : Space) (t : ℝ) := Q₀.toContinuousLinearMap.adjoint.comp (inverseFlowJacobian X (t,a))
  obtain ⟨Q,Q₁,V,hQ,hQ₁,_,hQj,hQ₁j,hFrame⟩ := exists_transverseClosedFrameTraces_of_actualFlow
    hT hFlow Q₀.toContinuousLinearMap hm₀ hRange hX hv
  have hLeft (a : Space) (t : I) (y : E) : R a t (Q a t y) = y := by
    rw [(hFrame a t).1]
    have h := congrArg (fun A : Space →L[ℝ] Space => A (Q₀ y))
      (Ring.inverse_mul_cancel _ (hFlow.jacobian_isUnit t a))
    change inverseFlowJacobian X (t,a) (velocityJacobian X (t,a) (Q₀ y)) = Q₀ y at h
    change Q₀.toContinuousLinearMap.adjoint (inverseFlowJacobian X (t,a)
      (velocityJacobian X (t,a) (Q₀ y))) = y
    rw [h]
    exact congrArg (fun A : E →L[ℝ] E => A y) Q₀.adjoint_comp_self
  have hLow (a : Space) (ha : a ∈ O) (t : I) (y : E) : ‖y‖ ≤ Kf*‖Q a t y‖ := by
    have hRnorm : ‖R a t‖ ≤ Kf := calc
      _ ≤ ‖Q₀.toContinuousLinearMap.adjoint‖*‖inverseFlowJacobian X (t,a)‖ := opNorm_comp_le _ _
      _ ≤ 1*‖inverseFlowJacobian X (t,a)‖ := mul_le_mul_of_nonneg_right
        (by simpa only [LinearIsometryEquiv.norm_map] using Q₀.norm_toContinuousLinearMap_le) (norm_nonneg _)
      _ ≤ Kf := by simpa only [one_mul] using hInv a ha t t.property
    calc
      ‖y‖ = ‖R a t (Q a t y)‖ := congrArg norm (hLeft a t y).symm
      _ ≤ Kf*‖Q a t y‖ := (R a t).le_of_opNorm_le hRnorm _
  have hRrate (a : Space) (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (R a)
      (-(R a t).comp (velocityJacobian v (flowLift X (t,a)))) I t := by
    have h := inverseFlowJacobian_hasDerivWithinAt_of_jacobian
      (hFlow.jacobian_rate ⟨t,ht⟩ a) (hFlow.jacobian_isUnit ⟨t,ht⟩ a)
    have hComp := (hasDerivAt_const t Q₀.toContinuousLinearMap.adjoint).hasDerivWithinAt.clm_comp h
    simpa only [zero_comp,zero_add,comp_neg,mul_def,comp_assoc,R] using hComp
  let w (a : Space) (t : ℝ) := R a t (u a t)
  let W (a : Space) : Trace T E := ContinuousMap.mkD (fun t : I => w a t) 0
  have hW (a : Space) (ha : a ∈ O) (t : I) : W a t = w a t := by
    have hRc : ContinuousOn (R a) I := fun t ht => (hRrate a t ht).continuousWithinAt
    have huc : ContinuousOn (u a) I := fun t ht => (hu a ha t ht).2.continuousWithinAt
    have hwc : Continuous (fun t : I => w a t) := (hRc.clm_apply huc).domRestrict
    rw [show W a = ContinuousMap.mkD (fun t : I => w a t) 0 from rfl,
      ContinuousMap.mkD_of_continuous hwc]
    rfl
  have hRead (a : Space) (ha : a ∈ O) (t : I) : Q a t (W a t) = u a t := by
    have hMem : u a t ∈ range (Q a t) := by
      rw [(hFrame a t).2.2.2.2.2.2]
      exact (hu a ha t t.property).1
    obtain ⟨y,hy⟩ := hMem
    rw [hW a ha t]
    change Q a t (R a t (u a t)) = u a t
    rw [← hy,hLeft a t y]
  have hRate (a : Space) (ha : a ∈ O) (t : I) :
      let P := (Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint
      HasDerivWithinAt (traceExtension hT.le (W a))
        (-(2:ℝ) • P (Q₁ a t (W a t))) I (t:ℝ) := by
    intro P
    let M := velocityJacobian v (flowLift X (t,a))
    let m := transportedPhaseCovector X m₀ (t,a)
    have hUnit : IsUnit (gramOperator (Q a t)) := by
      apply gramOperator_isUnit (Q a t) (inv_pos.mpr hKf)
      intro y
      rw [inv_mul_le_iff₀ hKf]
      exact hLow a ha t y
    have hReconstruct : Q a t (R a t (u a t)) = u a t := by
      simpa only [hW a ha t,w] using hRead a ha t
    have hd := leadingHistory_coordinates_hasDerivWithinAt M m (hFrame a t).2.2.2.2.2.1
      (Q a t) hUnit (hFrame a t).2.2.2.2.2.2 (R a) (u a) (hLeft a t)
      hReconstruct (hRrate a t t.property) (hu a ha t t.property).2
    have hCoeff : Q₁ a t (W a t) = M (Q a t (R a t (u a t))) := by
      rw [(hFrame a t).2.2.2.1,(hFrame a t).2.2.1,hW a ha t]
      rfl
    rw [hCoeff]
    refine hd.congr_of_mem ?_ t.property
    intro r hr
    rw [traceExtension,projIcc_of_mem hT.le hr]
    exact hW a ha ⟨r,hr⟩
  refine ⟨Q,Q₁,V,W,hQ,hQ₁,hQj,hQ₁j,?_,fun a ha t => ⟨hLow a ha t,hW a ha t,hRead a ha t,hRate a ha t⟩⟩
  intro a t
  exact ⟨(hFrame a t).1,(hFrame a t).2.2.1,(hFrame a t).2.2.2.1,(hFrame a t).2.2.2.2.1⟩

set_option maxHeartbeats 25000000 in
theorem exists_leadingAmplitude_actualTrace_of_anchoredFlow
    {T Kf : ℝ} (hT : 0 < T) (hKf : 0 < Kf) (s : Icc (0:ℝ) T)
    {O : Set Space} (hO : IsOpen O)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (hX : ContDiffOn ℝ ∞ X (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    {m₀ : Space} (hm₀ : m₀ ≠ 0) (Q₀ : E →ₗᵢ[ℝ] Space)
    (hRange : range Q₀ = {a : Space | ⟪m₀,a⟫ = 0})
    (u : Space → ℝ → Space) (hInit : ContDiffOn ℝ ∞ (fun a => u a s) O)
    (hInv : ∀ a ∈ O, ∀ t ∈ Icc 0 T, ‖inverseFlowJacobian X (t,a)‖ ≤ Kf)
    (hu : ∀ a ∈ O, ∀ t ∈ Icc 0 T,
      let M := velocityJacobian v (flowLift X (t,a))
      let m := transportedPhaseCovector X m₀ (t,a)
      ⟪m,u a t⟫ = 0 ∧
        HasDerivWithinAt (u a) (amplitudeRhs M m (u a t)) (Icc 0 T) t) :
    ∃ (Q Q₁ : Space → Trace T (E →L[ℝ] Space))
      (A : Space → Trace T (E →L[ℝ] E)) (W : Space → Trace T E),
      ContDiffOn ℝ ∞ (fun a : SpaceTime => u a.2 a.1) (Icc 0 T ×ˢ O) ∧
      ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Q₁ ∧ ContDiffOn ℝ ∞ A O ∧ ContDiffOn ℝ ∞ W O ∧
      (∀ a (t : Icc (0:ℝ) T), Q a t = (velocityJacobian X (t,a)).comp Q₀.toContinuousLinearMap ∧
        Q₁ a t = (velocityJacobian v (flowLift X (t,a))).comp (Q a t)) ∧
      ∀ a ∈ O, ∀ t : Icc (0:ℝ) T,
        W a t = Q₀.toContinuousLinearMap.adjoint (inverseFlowJacobian X (t,a) (u a t)) ∧
        Q a t (W a t) = u a t ∧
        A a t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint).comp (Q₁ a t) ∧
        HasDerivWithinAt (traceExtension hT.le (W a)) (A a t (W a t)) (Icc 0 T) (t:ℝ) := by
  obtain ⟨Q,Q₁,V,W,hQ,hQ₁,hQj,hQ₁j,hFrame,hData⟩ :=
    exists_leadingAmplitude_frameTrace_of_actualFlow hT hKf hFlow hX hv hm₀ Q₀ hRange u hInv hu
  let R (a : Space) (t : ℝ) := Q₀.toContinuousLinearMap.adjoint.comp (inverseFlowJacobian X (t,a))
  have hLow := fun a ha t => (hData a ha t).1
  have hW := fun a ha t => (hData a ha t).2.1
  have hRead := fun a ha t => (hData a ha t).2.2.1
  have hRate := fun a ha t => (hData a ha t).2.2.2
  have hXJ := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hX 0).1
  have hSlice : ContDiffOn ℝ ∞ (fun a : Space => velocityJacobian X (s,a)) O :=
    hXJ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨s.property,mem_univ _⟩)
  have hInverse : ContDiffOn ℝ ∞ (fun a : Space => inverseFlowJacobian X (s,a)) O := by
    intro a ha
    obtain ⟨F,hF⟩ := hFlow.jacobian_isUnit s a
    have hi : ContDiffAt ℝ ∞ (Ring.inverse : (Space →L[ℝ] Space) → Space →L[ℝ] Space)
        (velocityJacobian X (s,a)) := hF ▸ contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) F
    exact hi.comp_contDiffWithinAt a (hSlice a ha)
  have hRS : ContDiffOn ℝ ∞ (fun a => R a s) O :=
    contDiffOn_const.clm_comp hInverse
  have hWS : ContDiffOn ℝ ∞ (fun a => W a s) O :=
    (hRS.clm_apply hInit).congr (fun a ha => hW a ha s)
  have hSmooth := leadingAmplitude_joint_contDiffOn_of_anchoredTrace hT hKf s hO Q Q₁ W u
    hQ.contDiffOn hQ₁.contDiffOn
    (hQj.mono (fun _ hz => ⟨hz.1,mem_univ _⟩)) (hQ₁j.mono (fun _ hz => ⟨hz.1,mem_univ _⟩))
    hWS hLow hRead hRate
  let f : Space → Trace T Space := fun _ => 0
  obtain ⟨A,_,hA,_,hData⟩ := exists_transverseHistory_normalizedTraceData hKf
    Q Q₁ f hQ.contDiffOn hQ₁.contDiffOn contDiffOn_const hLow
  refine ⟨Q,Q₁,A,W,hSmooth.2,hQ,hQ₁,hA,hSmooth.1,?_,?_⟩
  · intro a t
    exact ⟨(hFrame a t).1,(hFrame a t).2.2.1.trans (by rw [(hFrame a t).2.1])⟩
  · intro a ha t
    have hAeq := ((hData a ha).2.2 t).1
    refine ⟨hW a ha t,hRead a ha t,hAeq,?_⟩
    rw [hAeq]
    simpa only [smul_apply,comp_apply] using hRate a ha t

set_option maxHeartbeats 25000000 in
theorem leadingAmplitude_actual_contDiffOn_of_anchoredFlow
    {T Kf : ℝ} (hT : 0 < T) (hKf : 0 < Kf) (s : Icc (0:ℝ) T)
    {O : Set Space} (hO : IsOpen O)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (hX : ContDiffOn ℝ ∞ X (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    {m₀ : Space} (hm₀ : m₀ ≠ 0) (Q₀ : E →ₗᵢ[ℝ] Space)
    (hRange : range Q₀ = {a : Space | ⟪m₀,a⟫ = 0})
    (u : Space → ℝ → Space) (hInit : ContDiffOn ℝ ∞ (fun a => u a s) O)
    (hInv : ∀ a ∈ O, ∀ t ∈ Icc 0 T, ‖inverseFlowJacobian X (t,a)‖ ≤ Kf)
    (hu : ∀ a ∈ O, ∀ t ∈ Icc 0 T,
      let M := velocityJacobian v (flowLift X (t,a))
      let m := transportedPhaseCovector X m₀ (t,a)
      ⟪m,u a t⟫ = 0 ∧
        HasDerivWithinAt (u a) (amplitudeRhs M m (u a t)) (Icc 0 T) t) :
    ContDiffOn ℝ ∞ (fun a : SpaceTime => u a.2 a.1) (Icc 0 T ×ˢ O) := by
  obtain ⟨_,_,_,_,hSmooth,_⟩ := exists_leadingAmplitude_actualTrace_of_anchoredFlow
    hT hKf s hO hFlow hX hv hm₀ Q₀ hRange u hInit hInv hu
  exact hSmooth

/-- The activation evaluates the same positive-history ray at its right
face, or the original constant initial ray at time zero. -/
theorem leadingAmplitude_activation_contDiffOn {s : ℝ} {O : Set Space}
    (u : Space → ℝ → Space)
    (hActivation :
      (s = 0 ∧ ∃ q : Space, ∀ a ∈ O, u a 0 = q) ∨
      (0 < s ∧ ∃ past : Space → ℝ → Space,
        ContDiffOn ℝ ∞ (fun a : SpaceTime => past a.2 a.1) (Icc 0 s ×ˢ O) ∧
        ∀ a ∈ O, EqOn (u a) (past a) (Icc 0 s))) :
    ContDiffOn ℝ ∞ (fun a => u a s) O := by
  rcases hActivation with ⟨rfl,q,hq⟩ | ⟨hs,past,hSmooth,hSame⟩
  · exact contDiffOn_const.congr hq
  · have hComp : ContDiffOn ℝ ∞ (fun a : Space => past a s) O :=
      hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ha => ⟨⟨hs.le,le_rfl⟩,ha⟩)
    exact hComp.congr (fun a ha => hSame a ha ⟨hs.le,le_rfl⟩)

end ChaplyginBlowup.Acoustic
