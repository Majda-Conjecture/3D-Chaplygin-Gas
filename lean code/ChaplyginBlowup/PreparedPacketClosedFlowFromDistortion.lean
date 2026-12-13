import ChaplyginBlowup.PreparedPacketNewtonNeighborhood
import ChaplyginBlowup.ClosedSlabActualFlowGeometry
import ChaplyginBlowup.ClosedSlabFlowVariation
import ChaplyginBlowup.ClosedFlowDisplacementSpatialTraces
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema
import ChaplyginBlowup.OuterClosedFlowJacobianLipschitz
import ChaplyginBlowup.ParticleFlowContDiffTwo
import ChaplyginBlowup.SeedParticleFlowDisplacement

/-! Recover the closed flow data of the velocity represented by the packet
graph. This also applies when the angular mean has a spatial tail. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem exists_preparedPacket_closedFlow_of_distortion {T : ℝ} (hT : 0 < T)
    (v : SpaceTime → Space) (Φ : ℝ → Space ≃ₜ Space) (V L K H : ℝ≥0)
    (hv : ContDiff ℝ 2 v) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (cap : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖v (t,x)‖ ≤ V ∧ ‖velocityJacobian v (t,x)‖ ≤ L)
    (grad : ∀ t ∈ Icc (0:ℝ) T, LipschitzWith H (fun x => velocityJacobian v (t,x)))
    (start : ∀ x, Φ 0 x = x)
    (ode : ∀ t ∈ Icc (0:ℝ) T, ∀ x,
      HasDerivWithinAt (fun s => Φ s x) (v (t,Φ t x)) (Icc 0 T) t)
    (distortion : ∀ t ∈ Icc (0:ℝ) T,
      LipschitzWith K (Φ t : Space → Space) ∧ LipschitzWith K ((Φ t).symm : Space → Space)) :
    ∃ flow : PreparedPacketClosedFlow T v K (T*(H:ℝ)*(K:ℝ)^4), flow.maps = Φ := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let X (z : SpaceTime) := Φ z.1 z.2
  have cv := Pv.physical_coefficients isOpen_univ hv.contDiffOn (subset_univ S)
  have sv : ∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x)) := cv.1
  have words : ∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => v (t,x)) :=
    cv.2.2.2.1
  have first (t : I) (x : Space) : ‖velocityJacobian v (t,x)‖ ≤ L := (cap t t.property x).2
  obtain ⟨_,path,hPath,_,hPX,_⟩ := exists_particle_paths_of_closed_flow (X := X) (v := v)
    hT.le L.coe_nonneg ode start sv words first
  have sf (t : I) : ContDiff ℝ ∞ (Φ t : Space → Space) := by
    let ev : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ t
    have eq : ev ∘ path = (Φ t : Space → Space) := funext fun x => hPX x t
    rw [← eq]
    exact ev.contDiff.comp hPath
  have anti (t : I) : AntilipschitzWith K (Φ t : Space → Space) := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro x y
    simpa only [Homeomorph.symm_apply_apply] using
      (distortion t t.property).2.dist_le_mul (Φ t x) (Φ t y)
  have jGeom (t : I) (x : Space) :
      IsUnit (velocityJacobian X (t,x)) ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K :=
    jacobian_isUnit_of_antilipschitz ((sf t).differentiable (by simp) x) (anti t)
  have det (t : I) (x : Space) : (Piola.jacobian (fun y => X (t,y)) x).det ≠ 0 := by
    rw [Piola.jacobian_eq_matrix ((sf t).differentiable (by simp) x), LinearMap.det_toMatrix,
      ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
    exact ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp (jGeom t x).1
  have bounds (t : I) (x : Space) :
      ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K :=
    ⟨norm_fderiv_le_of_lipschitz ℝ (distortion t t.property).1, (jGeom t x).2⟩
  obtain ⟨A,P,hP,hAv,hRep,hEq,flow,_,_,hFwd,hInv,hJets,_⟩ :=
    exists_closedSlabActualFlowGeometry hT Φ v L K start (fun t => ode t t.property)
      hv.continuous.continuousOn sv words first det (fun t x => (bounds t x).2)
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let d (n : ℕ) (t : I) := dist (A.jet n t) 0
  have hd (n : ℕ) : Continuous (d n) := (A.jet n).continuous.dist continuous_const
  choose C hC using fun n : ℕ => (isCompact_range (hd n)).bddAbove
  have hCN (n : ℕ) (t : I) : ‖A.jet n t‖ ≤ C n := by
    rw [BoundedContinuousFunction.norm_def]
    exact hC n (mem_range_self t)
  let capV (n : ℕ) := max 0 (C n)
  have hCapV (n : ℕ) (t : I) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y => v (t,y)) x‖ ≤ capV n := by
    rw [show (fun y => v (t,y)) = A.field t from (funext (hAv t)).symm, ← A.jet_eq]
    exact ((A.jet n t).norm_coe_le_norm x).trans
      ((hCN n t).trans (le_max_right _ _))
  have uniform := completeFlow_uniform_spatialJets_of_closedPath hT.le flow K.coe_nonneg
    (fun z hz => (bounds ⟨z.1,hz.1⟩ z.2).1) (fun z hz => (bounds ⟨z.1,hz.1⟩ z.2).2)
    A hP hAv hRep hEq (fun t => ((Φ t).symm : Space → Space)) hInv
    (fun t x => (Φ t).apply_symm_apply x) capV (fun _ => le_max_left _ _) hCapV
  have invZero : ∀ x, (Φ (leftEndpoint hT.le)).symm x = x := by
    intro x
    apply (Φ 0).injective
    simpa only [leftEndpoint, Homeomorph.apply_symm_apply] using (start x).symm
  have hXCaps (n : ℕ) (hn : 1 ≤ n) :
      ∃ B : ℝ≥0, ∀ (t : I) x, ‖iteratedFDeriv ℝ n (fun y => X (t,y)) x‖ ≤ B := by
    obtain ⟨B,hB,h⟩ := uniform n hn
    refine ⟨⟨B,hB⟩,fun t x => ?_⟩
    change ‖iteratedFDeriv ℝ n (fun y => Φ t y) x‖ ≤ B
    simpa only [invZero] using h (leftEndpoint hT.le) t x
  have hDt (n : ℕ) :
      ∃ B : ℝ≥0, ∀ (t : I) x, ‖iteratedFDeriv ℝ n (fun y => X (t,y)-y) x‖ ≤ B := by
    cases n with
    | zero =>
      refine ⟨V*⟨T,hT.le⟩,fun t x => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      have h := Ray.particleFlow_displacement_le (X := X) ode (fun s hs y => (cap s hs y).1)
        (left_mem_Icc.mpr hT.le) t.property x
      rw [show X (0,x) = x from start x, sub_zero, abs_of_nonneg t.property.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left t.property.2 V.coe_nonneg)
    | succ n =>
      obtain ⟨B,hB⟩ := hXCaps (n+1) (by omega)
      refine ⟨B+B,fun t x => ?_⟩
      have hid : ‖iteratedFDeriv ℝ (n+1) (id : Space → Space) x‖ ≤ B := by
        simpa only [show (fun y => X (leftEndpoint hT.le,y)) = id from funext start] using
          hB (leftEndpoint hT.le) x
      change ‖iteratedFDeriv ℝ (n+1) ((fun y => X (t,y)) - id) x‖ ≤ (B:ℝ)+(B:ℝ)
      have hn : ((n+1:ℕ):WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
      rw [iteratedFDeriv_sub_apply ((hFwd t).of_le hn).contDiffAt contDiff_id.contDiffAt]
      exact (norm_sub_le _ _).trans (add_le_add (hB t x) hid)
  have disp := closedFlow_displacement_spatialTraces_of_uniformJets hT A hP hRep hAv hEq
    hFwd sv hDt hXCaps (fun n => ⟨⟨capV n,le_max_left _ _⟩,hCapV n⟩)
  have ess := forward_inverse_essSup_of_flowJacobian_bounds (K := (K:ℝ)) Φ
    (fun t => (hFwd t).differentiable (by simp)) (fun t => (hInv t).differentiable (by simp)) bounds
  let result : PreparedPacketClosedFlow T v K (T*(H:ℝ)*(K:ℝ)^4) :=
    { maps := Φ
      regularity := flow
      initial := start
      smoothForward := hFwd
      smoothInverse := hInv
      forward := fun t => (ess t).1
      inverse := fun t => (ess t).2
      spatialJets := hJets
      displacement := disp
      second := fun t => flow.norm_second_spatial_derivative_le hT.le start K H
        (fun q hq => bounds ⟨q,hq⟩) (fun q hq => (distortion q hq).1) grad t t.property }
  exact ⟨result,rfl⟩

end ChaplyginBlowup.Acoustic
