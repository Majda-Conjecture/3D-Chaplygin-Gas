import ChaplyginBlowup.JacobiSpatialVelocityMap
import ChaplyginBlowup.NormalisedMaterialEquation
import ChaplyginBlowup.JacobiOrdinaryExistence
import ChaplyginBlowup.LagrangianWeakPiola

/-! Transfer the normalised Jacobi velocity trace to the physical
coordinates on the same closed slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 14700000 in
theorem exists_eulerianTrace_of_normalisedTrace {T m : ℝ}
    (hT : 0 < T) (hm : 0 < m) (X Y : SpaceTime → Space) (ρ : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let w := lagrangianMass X ρ
    ContinuousOn X S → ContinuousOn Y S → ContinuousOn ρ S → ContinuousOn w S →
    (∀ z ∈ S, m ≤ ρ z) → (∀ z ∈ S, 0 < w z) →
    ∀ e : I → (Space ≃ₜ Space),
    (∀ t : I, ∀ x, e t x = X (t,x)) →
    (∀ t : I, ∀ x, (e t).symm x = Y (t,x)) →
    (∀ t : I, MeasurePreserving (e t) (massMeasure (fun a => w (t,a)))
      (massMeasure (fun x => ρ (t,x)))) →
    ∀ (u : SpaceTime → Space) (Q : Trace T SpatialL2),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      traceExtension hT.le Q t a = pullNormalised X ρ u (t,a)) →
    ∃ U : Trace T SpatialL2,
      ‖U‖ ≤ (Real.sqrt m)⁻¹*‖Q‖ ∧
      (∀ t, ‖U t‖ ≤ (Real.sqrt m)⁻¹*‖Q t‖) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le U t x = u (t,x) := by
  classical
  intro I S w hX hY hρ hw hρ₀ hw₀ e hEX hEY hPres u Q hPull
  let a (z : SpaceTime) := (Real.sqrt (w (flowLift Y z)))⁻¹
  have hFlowY : MapsTo (flowLift Y) S S := fun z hz => ⟨hz.1,mem_univ _⟩
  have hFlowC : ContinuousOn (flowLift Y) S := continuous_fst.continuousOn.prodMk hY
  have ha : ContinuousOn a S :=
    (Real.continuous_sqrt.comp_continuousOn (hw.comp hFlowC hFlowY)).inv₀
      (fun z hz => (Real.sqrt_pos.2 (hw₀ _ (hFlowY hz))).ne')
  have hXinv (t : I) (x : Space) : X (t,Y (t,x)) = x := by
    rw [← hEY t x,← hEX t,(e t).apply_symm_apply]
  have hSliceρ (t : I) : Continuous (fun x : Space => ρ (t,x)) :=
    continuousOn_univ.mp (hρ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hSlicew (t : I) : Continuous (fun x : Space => w (t,x)) :=
    continuousOn_univ.mp (hw.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hP (t : I) := exists_eulerianSpatialVelocityMap (hPres t) (hSliceρ t)
    (hSlicew t).aemeasurable
    (Eventually.of_forall fun x => hw₀ (t,x) ⟨t.property,mem_univ _⟩)
    hm (fun x => hρ₀ (t,x) ⟨t.property,mem_univ _⟩)
  have hQ (t : I) : Measure.QuasiMeasurePreserving (fun x => Y (t,x))
      (volume : Measure Space) volume := by
    have hEq : (⇑(e t).symm : Space → Space) = fun x => Y (t,x) := funext (hEY t)
    rw [← hEq]
    exact (hP t).1
  have hE (t : I) := (hP t).2
  choose P hPN hPE using hE
  let P' (t : ℝ) : SpatialL2 →L[ℝ] SpatialL2 := if ht : t ∈ I then P ⟨t,ht⟩ else 0
  have hPN' (t : ℝ) (ht : t ∈ I) : ‖P' t‖ ≤ (Real.sqrt m)⁻¹ := by
    simpa only [P',dif_pos ht] using hPN ⟨t,ht⟩
  have hPE' (t : ℝ) (ht : t ∈ I) (q : SpatialL2) :
      (P' t q : Space → Space) =ᵐ[volume] fun x => a (t,x) • q (Y (t,x)) := by
    filter_upwards [hPE ⟨t,ht⟩ q] with x hx
    rw [hEY ⟨t,ht⟩ x] at hx
    simpa only [P',dif_pos ht,a,flowLift] using hx
  let Q' := traceExtension hT.le Q
  have hQc : ContinuousOn Q' I := (Q.continuous.comp continuous_projIcc).continuousOn
  have hC : 0 ≤ (Real.sqrt m)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCont : ContinuousOn (fun t => P' t (Q' t)) I :=
    continuousOn_eulerianVelocity_of_labelTrace X Y hX hY ha
      (fun t ht x => hXinv ⟨t,ht⟩ x) (fun t ht => hQ ⟨t,ht⟩)
      P' hC hPN' hPE' hQc
  let U : Trace T SpatialL2 := ⟨fun t => P' t (Q' t),hCont.domRestrict⟩
  have hPoint (t : I) : ‖U t‖ ≤ (Real.sqrt m)⁻¹*‖Q t‖ := by
    change ‖P' t (Q' t)‖ ≤ (Real.sqrt m)⁻¹*‖Q t‖
    have ht : Q' t = Q t := by
      dsimp only [Q',traceExtension]
      rw [projIcc_of_mem _ t.property]
    rw [ht]
    exact (P' t).le_of_opNorm_le (hPN' t t.property) (Q t)
  refine ⟨U,?_,hPoint,?_⟩
  · exact (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).mpr
      (fun t => (hPoint t).trans (mul_le_mul_of_nonneg_left (Q.norm_coe_le_norm t) hC))
  · filter_upwards [hPull,ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := T))] with t hQt htm
    have ht : t ∈ I := Ioc_subset_Icc_self htm
    have he : traceExtension hT.le U t = P' t (Q' t) := by
      rw [traceExtension,projIcc_of_mem _ ht]
      rfl
    have hQt' := (hQ ⟨t,ht⟩).ae hQt
    filter_upwards [hPE' t ht (Q' t),hQt'] with x hx hy
    change P' t (Q' t) x = a (t,x) • Q' t (Y (t,x)) at hx
    change Q' t (Y (t,x)) =
      Real.sqrt (w (t,Y (t,x))) • u (t,X (t,Y (t,x))) at hy
    rw [hXinv ⟨t,ht⟩ x] at hy
    rw [he,hx,hy]
    change (Real.sqrt (w (t,Y (t,x))))⁻¹ • (Real.sqrt (w (t,Y (t,x))) • u (t,x)) = _
    rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.2
      (hw₀ (t,Y (t,x)) ⟨ht,mem_univ _⟩)).ne',one_smul]

set_option maxHeartbeats 9500000 in
/-- The actual normalised Jacobi traces give the Eulerian trace bound needed
by the coupled energy inverse, using the same velocity for every forcing. -/
theorem ordinaryJacobiFamily_physicalTrace_of_contDiffTwo {T m C : ℝ} (hT : 0 < T) (hm : 0 < m)
    {O : Set SpaceTime} (hO : IsOpen O) {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    S ⊆ O → (∀ t : I, ContDiff ℝ ∞ (fun x : Space => X (t,x))) →
    ContinuousOn Y S → ContinuousOn ρ S →
    (∀ z ∈ S, m ≤ ρ z) →
    (∀ z ∈ S, 0 < (velocityJacobian X z).det) →
    (∀ t ∈ I, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
    ∀ (J : (g : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ b g),
      (∀ g, ‖trace hT (J g).velocityGraph‖ ≤ C*‖g‖) →
      ∀ g, ∃ U : Trace T SpatialL2, ‖U‖ ≤ ((Real.sqrt m)⁻¹*C)*‖g‖ ∧
        ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
          traceExtension hT.le U t x = (J g).velocity (t,x) := by
  intro I S hS hXslice hY hρ hLower hDet hInv J hNorm
  let w := lagrangianMass X ρ
  have hCX : ContinuousOn X S := hX.continuousOn.mono hS
  have hLift : MapsTo (flowLift X) S S := fun z hz => ⟨hz.1,mem_univ _⟩
  have hρX : ContinuousOn (ρ ∘ flowLift X) S :=
    hρ.comp (continuous_fst.continuousOn.prodMk hCX) hLift
  have hW (z : SpaceTime) (hz : z ∈ S) :
      w z = ρ (flowLift X z)*(velocityJacobian X z).det := by
    have hs := (hXslice ⟨z.1,hz.1⟩).differentiable (by simp) z.2
    unfold w lagrangianMass
    rw [Piola.jacobian_eq_matrix hs,LinearMap.det_toMatrix]
    rfl
  have hWC : ContinuousOn w S := (hρX.mul (ContinuousLinearMap.continuous_det.comp_continuousOn
    ((jacobian_contDiffOn_one_of_two hO hX).continuousOn.mono hS))).congr hW
  have hW₀ (z : SpaceTime) (hz : z ∈ S) : 0 < w z := by
    rw [hW z hz]
    exact mul_pos (hm.trans_le (hLower _ (hLift hz))) (hDet z hz)
  let E (t : I) : Space ≃ₜ Space :=
    { toFun := fun x => X (t,x)
      invFun := fun x => Y (t,x)
      left_inv := fun x => (hInv t t.property x).2
      right_inv := fun x => (hInv t t.property x).1
      continuous_toFun := (hXslice t).continuous
      continuous_invFun := continuousOn_univ.mp
        (hY.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x _ => ⟨t.property,mem_univ x⟩)) }
  have hρt (t : I) : Continuous (fun x : Space => ρ (t,x)) :=
    continuousOn_univ.mp (hρ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have hPres (t : I) : MeasurePreserving (E t)
      (massMeasure (fun a => w (t,a))) (massMeasure (fun x => ρ (t,x))) := by
    have he := measurePreserving_spatial_mass (X := E t) (hXslice t) (hρt t).measurable
      (fun x => hm.le.trans (hLower (t,x) ⟨t.property,mem_univ x⟩))
      (fun a => (hDet (t,a) ⟨t.property,mem_univ a⟩).le)
    have hw : (fun a => w (t,a)) = fun a =>
        ρ (t,E t a)*(fderiv ℝ (E t : Space → Space) a).det := by
      funext a
      exact hW (t,a) ⟨t.property,mem_univ a⟩
    rw [hw]
    exact he
  intro g
  let Q := trace hT (J g).velocityGraph
  have hQ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      traceExtension hT.le Q t a = pullNormalised X ρ (J g).velocity (t,a) := by
    filter_upwards [trace_ae_eq hT (J g).velocityGraph,(J g).velocity_pullback] with t ht hv
    change ((J g).velocityGraph : Graph T SpatialL2).fst t = traceExtension hT.le Q t at ht
    rw [← ht]
    exact hv
  obtain ⟨U,hU,_,hRep⟩ := exists_eulerianTrace_of_normalisedTrace hT hm X Y ρ hCX hY hρ hWC
    hLower hW₀ E (fun _ _ => rfl) (fun _ _ => rfl) hPres
      ((J g).velocity : SpaceTime → Space) Q hQ
  refine ⟨U,hU.trans ?_,hRep⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hNorm g) (inv_nonneg.mpr (Real.sqrt_nonneg m))

theorem ordinaryJacobiFamily_physicalTrace {T m C : ℝ} (hT : 0 < T) (hm : 0 < m)
    {O : Set SpaceTime} (hO : IsOpen O) {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    S ⊆ O → ContinuousOn Y S → ContinuousOn ρ S →
    (∀ z ∈ S, m ≤ ρ z) →
    (∀ z ∈ S, 0 < (velocityJacobian X z).det) →
    (∀ t ∈ I, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) →
    ∀ (J : (g : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ b g),
      (∀ g, ‖trace hT (J g).velocityGraph‖ ≤ C*‖g‖) →
      ∀ g, ∃ U : Trace T SpatialL2, ‖U‖ ≤ ((Real.sqrt m)⁻¹*C)*‖g‖ ∧
        ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
          traceExtension hT.le U t x = (J g).velocity (t,x) := by
  intro I S hS hY hρ hLower hDet hInv J hNorm
  have hXslice (t : I) : ContDiff ℝ ∞ (fun x : Space => X (t,x)) :=
    contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hS ⟨t.property,mem_univ x⟩))
  exact ordinaryJacobiFamily_physicalTrace_of_contDiffTwo hT hm hO (hX.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    hS hXslice hY hρ hLower hDet hInv J hNorm

end ChaplyginBlowup.Acoustic
