import ChaplyginBlowup.OuterJointClosedBackgroundPath
import ChaplyginBlowup.ManuscriptNewtonResidualSpatialSmoothness
import ChaplyginBlowup.ManuscriptOffShellBackgroundGrowth

/-! The sound and velocity representatives selected for the finite seed
give the actual mass and differentiated momentum traces on both end faces. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem closed_seed_rate_represents {T : ℝ} {hT : 0 < T}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : SpaceTime → E} (J : ClosedBackgroundSobolevPath hT f 0) (smooth : ContDiff ℝ 2 f) :
    ∀ t : Icc (0:ℝ) T, (J.rate [] t : Space → E) =ᵐ[volume]
      fun x => fderiv ℝ f (t,x) (1,0) := by
  obtain ⟨u,g,rep,reg,slice,rate,_⟩ := exists_joint_sobolevTimePath_with_spatialTensors hT
    J.value J.rate J.accel J.valueSpatial J.rateSpatial J.accelSpatial J.valueDeriv J.rateDeriv
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have agree : EqOn u f S := by
    intro z hz
    let t : Icc (0:ℝ) T := ⟨z.1,hz.1⟩
    have eq := (rep t).1.symm.trans (J.represents t)
    have point := Measure.eq_of_ae_eq eq (slice t).1.continuous
      ((smooth.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const)
    simpa only [sub_zero,t] using congrFun point z.2
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  intro t
  apply (rep t).2.trans (Filter.Eventually.of_forall _)
  intro x
  have hx : (t.val,x) ∈ S := ⟨t.property,mem_univ _⟩
  have de : fderiv ℝ u (t,x) = fderiv ℝ f (t,x) := by
    rw [← (reg.differentiable (by norm_num) _).fderivWithin (unique _ hx),
      ← (smooth.differentiable (by norm_num) _).fderivWithin (unique _ hx)]
    exact fderivWithin_congr' agree hx
  rw [← rate]
  exact congrArg (fun d : SpaceTime →L[ℝ] E => d (1,0)) de

theorem exists_closed_seed_residual_readouts {T P : ℝ} (hT : 0 < T) (hP : 2 ≤ P)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (range : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) :
    ∃ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Γ l t)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun l => E l t)) ∧
      (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => relativeMassResidual (fun z => (c z)⁻¹) v (t,x)) ∧
      (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
        spatialOperatorEntries (velocityJacobian (momentumResidual (fun z => (c z)⁻¹) v) (t,x))) := by
  obtain ⟨joint⟩ := exists_joint_closed_background_path Pc Pv
  have sm : ContDiff ℝ 2 (soundPerturbation v c) := energyPairMap.contDiff.comp ((hc.sub contDiff_const).prodMk hv)
  have dt := closed_seed_rate_represents joint sm
  have cs := (Pc.physical_coefficients isOpen_univ hc.contDiffOn (subset_univ _)).1
  have vs := (Pv.physical_coefficients isOpen_univ hv.contDiffOn (subset_univ _)).1
  have zs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x)) :=
    energyPairMap.contDiff.comp (((cs t).sub contDiff_const).prodMk (vs t))
  have residual := soundMomentumResidual_spatialSmooth_of_timeTrace c v (hc.of_le (by norm_num))
    (hv.of_le (by norm_num)) cs vs joint.rate joint.rateSpatial dt
  obtain ⟨_,_,_,_,_,_,traces⟩ := exists_manuscriptOffShellBackground_from_physicalTraces
  obtain ⟨Γ,E,wΓ,wE,g,e,_⟩ := traces hT hP c v joint.value joint.rate
    (fun _ _ => ⟨hc.differentiable (by norm_num) _,hv.differentiable (by norm_num) _⟩) cs zs residual
    range joint.valueSpatial joint.rateSpatial (fun t => by simpa only [sub_zero] using joint.represents t)
    dt joint.valueDeriv
  exact ⟨Γ,E,wΓ,wE,g,e⟩

end ChaplyginBlowup.Seed
