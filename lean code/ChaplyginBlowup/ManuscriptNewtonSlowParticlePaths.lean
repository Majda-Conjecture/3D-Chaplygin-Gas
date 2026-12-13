import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry
import ChaplyginBlowup.ReanchoredFiniteParticleFlow
import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema

/-! The low Newton witnesses bound the actual particle maps. Restrict those
maps to a slow time window and identify them with the smooth particle paths
used by the outer comparison. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap EulerContinuousTimeIntegral
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem velocityJacobian_isUnit_of_smooth_particle_maps (Φ : ℝ → Space ≃ₜ Space)
    (t : ℝ) (x : Space) (hF : Differentiable ℝ (Φ t : Space → Space))
    (hY : Differentiable ℝ ((Φ t).symm : Space → Space)) :
    IsUnit (velocityJacobian (fun z => Φ z.1 z.2) (t,x)) := by
  let F := fderiv ℝ (Φ t : Space → Space) x
  let Y := fderiv ℝ ((Φ t).symm : Space → Space) (Φ t x)
  have hYX : Y*F = 1 := by
    have h := ((hY (Φ t x)).hasFDerivAt).comp x (hF x).hasFDerivAt
    rw [show ((Φ t).symm : Space → Space) ∘ (Φ t : Space → Space) = id from
      funext (Φ t).symm_apply_apply] at h
    exact h.unique (hasFDerivAt_id _)
  have hXY : F*Y = 1 := by
    have h := ((hF ((Φ t).symm (Φ t x))).hasFDerivAt).comp (Φ t x)
      (hY (Φ t x)).hasFDerivAt
    rw [show (Φ t : Space → Space) ∘ ((Φ t).symm : Space → Space) = id from
      funext (Φ t).apply_symm_apply] at h
    have he : fderiv ℝ (Φ t : Space → Space) ((Φ t).symm (Φ t x))*Y = 1 :=
      h.unique (hasFDerivAt_id _)
    simpa only [Homeomorph.symm_apply_apply] using he
  exact ⟨⟨F,Y,hXY,hYX⟩,rfl⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 18000000 in
/-- Restrict the Newton trial's own forward and inverse maps to slow time.
The pointwise distortion uses their original low physical parameter,
so shrinking the window incurs no extra factor. -/
theorem ManuscriptNewtonTrialLowGeometry.exists_slow_particle_paths
    {T S μ d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R Cflow : ℝ} {bLin : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {Bg : List Space → Trace T EnergySpace}
    (low : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
    (hT : 0 < T) (hS : 0 < S) (hμ : 0 < μ) (hWindow : S/μ ≤ T)
    (hdLow : 0 ≤ dLow) (hG : 0 ≤ G) (hCap : dLow*Bphys ≤ Cflow)
    (hv : ContDiff ℝ 2 v) (Pv : ClosedBackgroundSobolevPath hT v 0) :
    let I := Icc (0:ℝ) S
    let w (z : SpaceTime) := μ⁻¹ • v (z.1/μ,z.2)
    ∃ (Φ : ℝ → Space ≃ₜ Space) (A : SmoothTimeField I Space Space) (P : Space → Trace S Space),
      let X (z : SpaceTime) := Φ z.1 z.2
      ContDiff ℝ ∞ P ∧
      (∀ x, P x = (ContinuousLinearMap.const ℝ I) x+integral S hS.le (A.superposition (P x))) ∧
      (∀ (t : I) x, A.field t x = w (t,x)) ∧
      (∀ x (t : I), P x t = X (t,x)) ∧
      ClosedSlabFlowRegularity S X w ∧
      (∀ x, X (0,x) = x) ∧
      ∀ (t : I) x, X (t,x) = low.X (t/μ,x) ∧ (Φ t).symm x = low.Y (t/μ,x) ∧
        ‖velocityJacobian X (t,x)‖ ≤ Real.exp (Cflow*G) ∧
        ‖inverseFlowJacobian X (t,x)‖ ≤ Real.exp (Cflow*G) := by
  intro I w
  let J := Icc (0:ℝ) T
  let X₀ (z : SpaceTime) := low.X (z.1/μ,z.2)
  have hMap : MapsTo (fun t : ℝ => t/μ) I J := fun t ht => ⟨div_nonneg ht.1 hμ.le,
    (div_le_div_of_nonneg_right ht.2 hμ.le).trans hWindow⟩
  let slow (t : I) : J := ⟨t/μ,hMap t.property⟩
  have hSlow : Continuous slow :=
    (continuous_subtype_val.div_const μ).subtype_mk _
  have hWhole : ContDiff ℝ 2 w :=
    (hv.comp ((contDiff_fst.div_const μ).prodMk contDiff_snd)).const_smul μ⁻¹
  have hCoeff := Pv.physical_coefficients isOpen_univ hv.contDiffOn (subset_univ _)
  have hSlice (t : I) : ContDiff ℝ ∞ (fun x => v ((slow t:ℝ),x)) := hCoeff.1 (slow t)
  have hWSlice (t : I) : ContDiff ℝ ∞ (fun x => w (t,x)) := (hSlice t).const_smul μ⁻¹
  let L : Space →L[ℝ] Space := μ⁻¹ • ContinuousLinearMap.id ℝ Space
  have hWords (k : ℕ) : HasContinuousBoundedSpatialDerivativesTo k (fun (t : I) x => w (t,x)) := by
    have hPull : HasContinuousBoundedSpatialDerivativesTo k (fun (t : I) x => v ((slow t:ℝ),x)) := by
      intro l hl
      obtain ⟨H,hH,hRead⟩ := hCoeff.2.2.2.1 k l hl
      exact ⟨H ∘ slow,hH.comp hSlow,fun t x => hRead (slow t) x⟩
    exact hPull.map L hSlice
  obtain ⟨A,hA⟩ := exists_smoothTimeField_of_spatial_trace (fun (t : I) x => w (t,x)) hWSlice hWords
  let Aext (z : SpaceTime) := A.field (projIcc 0 S hS.le z.1) z.2
  have hClip (z : SpaceTime) (hz : z.1 ∈ I) : Aext z = w z := by
    dsimp only [Aext]
    rw [projIcc_of_mem hS.le hz]
    exact hA ⟨z.1,hz⟩ z.2
  have hExt : ContDiffOn ℝ 1 Aext (I ×ˢ (univ : Set Space)) :=
    (hWhole.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).contDiffOn.congr (fun z hz => hClip z hz.1)
  obtain ⟨Φ,_,_,hInit,hODE,_,hXsmooth,hYsmooth⟩ :=
    exists_contDiffTwo_particleFlow_with_anchor hS A (leftEndpoint hS.le) hExt
  let X (z : SpaceTime) := Φ z.1 z.2
  have hXode (t : ℝ) (ht : t ∈ I) (x : Space) :
      HasDerivWithinAt (fun s => X (s,x)) (w (t,X (t,x))) I t := by
    have h := (hODE t x).hasDerivWithinAt (s := I)
    change HasDerivWithinAt (fun s => X (s,x)) (Aext (t,X (t,x))) I t at h
    rwa [hClip _ ht] at h
  have hGrad (t : I) (x : Space) : ‖velocityJacobian w (t,x)‖ ≤ ‖A.derivative.field‖ := by
    have hEq : (A.field t : Space → Space) = fun y => w (t,y) := funext (hA t)
    change ‖fderiv ℝ (fun y => w (t,y)) x‖ ≤ _
    rw [← hEq,← A.derivativeField_eq]
    exact ((A.derivative.field t).norm_coe_le_norm x).trans (A.derivative.field.norm_coe_le_norm t)
  obtain ⟨A',P,hP,hA',hPX,hIntegral⟩ := exists_particle_paths_of_closed_flow
    hS.le (norm_nonneg (A.derivative.field)) hXode hInit hWSlice hWords hGrad
  have hReg := closedSlabFlowRegularity_of_particlePaths hS A' hP hPX hA' hIntegral
    (fun t x => velocityJacobian_isUnit_of_smooth_particle_maps Φ t x
      ((hXsmooth t).differentiable (by simp)) ((hYsmooth t).differentiable (by simp)))
  have hX₀ode (t : ℝ) (ht : t ∈ I) (x : Space) :
      HasDerivWithinAt (fun s => X₀ (s,x)) (w (t,X₀ (t,x))) I t := by
    have hScale : HasDerivWithinAt (fun s : ℝ => s/μ) μ⁻¹ I t := by
      simpa only [id_eq,one_div] using ((hasDerivAt_id t).div_const μ).hasDerivWithinAt (s := I)
    exact (low.flow_rate (slow ⟨t,ht⟩) x).scomp t hScale hMap
  have hX₀init (x : Space) : X₀ (0,x) = x := by
    simpa only [X₀,zero_div] using low.flow_initial x
  have hLip (t : I) : LipschitzWith ‖A.derivative.field‖₊ (fun x => w (t,x)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((hWSlice t).differentiable (by simp))
    intro x
    exact NNReal.coe_le_coe.mp (hGrad t x)
  have hSame (x : Space) : EqOn (fun t => X (t,x)) (fun t => X₀ (t,x)) I := by
    apply ODE_solution_unique_of_mem_Icc_right (v := fun t y => w (t,y))
      (s := fun _ => univ) (fun t ht => (hLip ⟨t,Ico_subset_Icc_self ht⟩).lipschitzOnWith)
      (fun t ht => (hXode t ht x).continuousWithinAt)
    · intro t ht
      apply (hXode t (Ico_subset_Icc_self ht) x).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
        with s hs₁ hs₂
      exact ⟨ht.1.trans hs₁,hs₂.le⟩
    · exact fun _ _ => mem_univ _
    · exact fun t ht => (hX₀ode t ht x).continuousWithinAt
    · intro t ht
      apply (hX₀ode t (Ico_subset_Icc_self ht) x).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
        with s hs₁ hs₂
      exact ⟨ht.1.trans hs₁,hs₂.le⟩
    · exact fun _ _ => mem_univ _
    · exact (hInit x).trans (hX₀init x).symm
  have hForward (t : I) : (Φ t : Space → Space) = fun x => low.X (t/μ,x) :=
    funext fun x => hSame x t.property
  have hInverse (t : I) : ((Φ t).symm : Space → Space) = fun x => low.Y (t/μ,x) := by
    funext x
    apply (Φ t).injective
    rw [(Φ t).apply_symm_apply]
    exact ((congrFun (hForward t) _).trans (low.flow_inverse _ (slow t).property x)).symm
  have hBounds := flowJacobian_bounds_of_forward_inverse_essSup
    (zero_le_one.trans low.flow_bound_lower) Φ hXsmooth hYsmooth
    (fun t => by rw [hForward]; exact low.flow_forward_bound (slow t))
    (fun t => by rw [hInverse]; exact low.flow_inverse_bound (slow t))
  have hBudget : low.flow_bound ≤ Real.exp (Cflow*G) := calc
    _ ≤ low.parameter^dLow := low.flow_bound_parameter
    _ = Real.exp (Real.log low.parameter*dLow) :=
      Real.rpow_def_of_pos ((by norm_num : (0:ℝ) < 2).trans_le low.parameter_lower) dLow
    _ ≤ Real.exp (Cflow*G) := Real.exp_le_exp.mpr (calc
      _ ≤ (Bphys*G)*dLow := mul_le_mul_of_nonneg_right low.parameter_log hdLow
      _ = (dLow*Bphys)*G := by ring
      _ ≤ Cflow*G := mul_le_mul_of_nonneg_right hCap hG)
  refine ⟨Φ,A',P,hP,hIntegral,hA',hPX,hReg,hInit,?_⟩
  intro t x
  have h := hBounds (t,x) ⟨t.property,mem_univ _⟩
  exact ⟨congrFun (hForward t) x,congrFun (hInverse t) x,h.1.trans hBudget,h.2.trans hBudget⟩

end ChaplyginBlowup.Acoustic
