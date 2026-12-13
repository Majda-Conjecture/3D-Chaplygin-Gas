import ChaplyginBlowup.SpatialCoefficientTraceFromClosedRates
import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.SmoothParticleFlowJets
import ChaplyginBlowup.ClosedFlowVelocityCompositionBounds

/-! The spatial traces of the actual initialized particle displacement
are continuous in the uniform norm, using the time rates of those paths. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff NNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 17000000 in
theorem closedFlow_displacement_spatialTraces_of_uniformJets {T : ℝ} (hT : 0 < T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {X v : SpaceTime → Space} {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P) (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hAv : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (A.superposition (P x))) :
    let I := Icc (0:ℝ) T
    let u (t : ℝ) (x : Space) := X (t,x)-x
    let Y (t : ℝ) (x : Space) := v (t,X (t,x))
    (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ m, ∃ B : ℝ≥0, ∀ (t : I) x, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ B) →
    (∀ m, 1 ≤ m → ∃ B : ℝ≥0, ∀ (t : I) x, ‖iteratedFDeriv ℝ m (fun y => X (t,y)) x‖ ≤ B) →
    (∀ m, ∃ B : ℝ≥0, ∀ (t : I) x, ‖iteratedFDeriv ℝ m (fun y => v (t,y)) x‖ ≤ B) →
    ∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => X (t,x)-x) := by
  intro I u Y hXs hVs hU hXCaps hVCaps n
  have hY := exists_closedFlowVelocityComposition_uniformJets (T := T) X v hXs hVs hXCaps hVCaps
  let Xe (t : ℝ) (x : Space) := traceExtension hT.le (P x) t
  let Ye (t : ℝ) (x : Space) := A.field (projIcc 0 T hT.le t) (Xe t x)
  have hXe (t : I) : Xe t = fun x => X (t,x) := by
    funext x
    simpa only [Xe,traceExtension,projIcc_of_mem hT.le t.property] using hPX x t
  have hYe (t : I) : Ye t = Y t := by
    funext x
    dsimp only [Ye]
    rw [projIcc_of_mem hT.le t.property,congrFun (hXe t) x,hAv]
  have hu (t : I) : ContDiff ℝ ∞ (u t) := (hXs t).sub contDiff_id
  have hYs (t : I) : ContDiff ℝ ∞ (Y t) := (hVs t).comp (hXs t)
  apply hasContinuousBoundedSpatialDerivativesTo_of_closed_word_rates n u hu
  intro l hl
  let m := l.length
  let C : ℝ≥0 := ∏ i : Fin m, ‖l.get i‖₊
  obtain ⟨B₀,hB₀⟩ := hU m
  obtain ⟨B₁,hB₁⟩ := hY m
  let r (t : ℝ) (x : Space) := orderedDerivative l (Y t) x
  refine ⟨(B₀*C:ℝ≥0),B₁*C,r,?_,?_,?_⟩
  · intro t x
    have h := (iteratedFDeriv ℝ m (u t) x).le_opNorm l.get
    rw [show iteratedFDeriv ℝ m (u t) x l.get = orderedDerivative l (u t) x by
      simpa only [List.ofFn_get] using iteratedFDeriv_apply_directionWord m l.get (hu t) x] at h
    exact h.trans (by simpa only [C,NNReal.coe_mul,NNReal.coe_prod,coe_nnnorm] using
      mul_le_mul_of_nonneg_right (hB₀ t x) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  · intro t x
    have h := (iteratedFDeriv ℝ m (Y t) x).le_opNorm l.get
    rw [show iteratedFDeriv ℝ m (Y t) x l.get = r t x by
      simpa only [r,List.ofFn_get] using iteratedFDeriv_apply_directionWord m l.get (hYs t) x] at h
    exact h.trans (by simpa only [C,NNReal.coe_mul,NNReal.coe_prod,coe_nnnorm] using
      mul_le_mul_of_nonneg_right (hB₁ t x) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  · intro t x
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Space) Space l.get
    have hRate := (particleFlowSpatialJets_hasDerivWithinAt hT.le A hP hEq m).2.2 t t.property x
    have h := E.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hRate
    change HasDerivWithinAt (fun s => iteratedFDeriv ℝ m (Xe s) x l.get)
      (iteratedFDeriv ℝ m (Ye t) x l.get) I (t:ℝ) at h
    rw [hYe t,show iteratedFDeriv ℝ m (Y t) x l.get = r t x by
      simpa only [r,List.ofFn_get] using iteratedFDeriv_apply_directionWord m l.get (hYs t) x] at h
    apply (h.sub_const (orderedDerivative l id x)).congr_of_mem _ t.property
    intro s hs
    let s' : I := ⟨s,hs⟩
    have hSX : Xe s = fun x => X (s,x) := hXe s'
    rw [hSX,show iteratedFDeriv ℝ m (fun y => X (s,y)) x l.get =
      orderedDerivative l (fun y => X (s,y)) x by
        simpa only [List.ofFn_get] using iteratedFDeriv_apply_directionWord m l.get (hXs s') x]
    exact orderedDerivative_sub isOpen_univ l (hXs s').contDiffOn contDiffOn_id (mem_univ x)

end ChaplyginBlowup.Acoustic
