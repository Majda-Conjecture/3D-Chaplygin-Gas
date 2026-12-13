import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.SoundSpeed
import ChaplyginBlowup.TimeSobolevTrace

/-! Read the classical Chaplygin equations from a smooth closed-cylinder
solution in the sound fibre, including the right derivative at zero. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

private theorem soundSpatialRhs_eq {u : Space → AcousticFibre} {x : Space}
    (hu : DifferentiableAt ℝ u x) :
    let c (y : Space) := (u y).fst+1
    let v (y : Space) := (u y).snd
    (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u x) (directional (axis i) u x)) =
      energyPairMap (c x*divergence v x-fderiv ℝ c x (v x),c x • gradient c x-fderiv ℝ v x (v x)) := by
  intro c v
  let C (y : SpaceTime) := c y.2
  let V (y : SpaceTime) := v y.2
  let p : SpaceTime := (0,x)
  let pr₁ := WithLp.fstL 2 ℝ ℝ Space
  let pr₂ := WithLp.sndL 2 ℝ ℝ Space
  let S := snd ℝ ℝ Space
  have hc : DifferentiableAt ℝ c x := (pr₁.differentiable.differentiableAt.comp x hu).add_const 1
  have hv : DifferentiableAt ℝ v x := pr₂.differentiable.differentiableAt.comp x hu
  have hCs : HasFDerivAt c (fderiv ℝ c x) (S p) := hc.hasFDerivAt
  have hVs : HasFDerivAt v (fderiv ℝ v x) (S p) := hv.hasFDerivAt
  have hC : HasFDerivAt C ((fderiv ℝ c x).comp S) p := hCs.comp p S.hasFDerivAt
  have hV : HasFDerivAt V ((fderiv ℝ v x).comp S) p := hVs.comp p S.hasFDerivAt
  have hPert : soundPerturbation V C = fun y : SpaceTime => u y.2 := by
    funext y
    change energyPairMap ((u y.2).fst+1-1,(u y.2).snd) = u y.2
    rw [add_sub_cancel_right]
    exact WithLp.toLp_ofLp 2 (u y.2)
  have hU : fderiv ℝ (soundPerturbation V C) p = (fderiv ℝ u x).comp S := by
    rw [hPert]
    exact (hu.hasFDerivAt.comp p S.hasFDerivAt).fderiv
  have hSym := soundPerturbation_symmetric_equation hV.differentiableAt hC.differentiableAt
  dsimp only at hSym
  rw [hU,hPert] at hSym
  have hGrad : spatialGradient C p = gradient c x := spatialGradient_slice hC.differentiableAt
  have hRC : materialDerivative V C p = fderiv ℝ c x (v x) := by
    rw [materialDerivative,hC.fderiv]
    rfl
  have hRV : materialDerivative V V p = fderiv ℝ v x (v x) := by
    rw [materialDerivative,hV.fderiv]
    rfl
  have hR : soundResidual V C p = (fderiv ℝ v x (v x)-c x • gradient c x,
      fderiv ℝ c x (v x)-c x*divergence v x) := by
    unfold soundResidual
    rw [hRC,hRV,hGrad]
    rfl
  rw [hR] at hSym
  change fderiv ℝ u x 0 -
    (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u x) (directional (axis i) u x)) =
    energyPairMap (fderiv ℝ c x (v x)-c x*divergence v x,
      fderiv ℝ v x (v x)-c x • gradient c x) at hSym
  rw [map_zero,zero_sub] at hSym
  have hNeg : -(energyPairMap (fderiv ℝ c x (v x)-c x*divergence v x,
      fderiv ℝ v x (v x)-c x • gradient c x)) =
      energyPairMap (c x*divergence v x-fderiv ℝ c x (v x),c x • gradient c x-fderiv ℝ v x (v x)) := by
    rw [← energyPairMap.map_neg]
    congr 1
    exact Prod.ext (neg_sub _ _) (neg_sub _ _)
  exact ((neg_neg _).symm.trans (congrArg Neg.neg hSym)).trans hNeg

set_option maxHeartbeats 9500000 in
theorem solvesOn_of_closedSoundSolution {T : ℝ} (hT : 0 < T)
    (u : Icc (0:ℝ) T → Space → AcousticFibre)
    (hSmooth : ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
      (Icc 0 T ×ˢ (univ : Set Space)))
    (hEq : ∀ (t : Icc (0:ℝ) T) (x : Space),
      HasDerivWithinAt (fun s => u (projIcc 0 T hT.le s) x)
        (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u t x) (directional (axis i) (u t) x))
        (Icc 0 T) (t:ℝ))
    (hPos : ∀ (t : Icc (0:ℝ) T) x, 0 < (u t x).fst+1) :
    let v (t : ℝ) (x : Space) := (u (projIcc 0 T hT.le t) x).snd
    let c (t : ℝ) (x : Space) := (u (projIcc 0 T hT.le t) x).fst+1
    SolvesOn ⟨v,fun t x => (c t x)⁻¹⟩ T := by
  intro v c
  let pr₁ := WithLp.fstL 2 ℝ ℝ Space
  let pr₂ := WithLp.sndL 2 ℝ ℝ Space
  have hSub : Ico 0 T ×ˢ (univ : Set Space) ⊆ Icc 0 T ×ˢ (univ : Set Space) :=
    prod_mono Ico_subset_Icc_self Subset.rfl
  have hvSmooth : ContDiffOn ℝ ∞ (Function.uncurry v) (Ico 0 T ×ˢ (univ : Set Space)) :=
    pr₂.contDiff.comp_contDiffOn (hSmooth.mono hSub)
  have hcSmooth : ContDiffOn ℝ ∞ (Function.uncurry c) (Ico 0 T ×ˢ (univ : Set Space)) :=
    (pr₁.contDiff.comp_contDiffOn (hSmooth.mono hSub)).add contDiffOn_const
  apply solves_of_soundSpeed hT hvSmooth hcSmooth
    (fun t _ x => hPos (projIcc 0 T hT.le t) x)
  intro t ht x
  let s : Icc (0:ℝ) T := ⟨t,Ico_subset_Icc_self ht⟩
  have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
  have hSlice : ContDiff ℝ ∞ (u s) := by
    have h := hSmooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y : Space => ⟨s.property,mem_univ y⟩)
    change ContDiff ℝ ∞ (u (projIcc 0 T hT.le t)) at h
    rwa [hs] at h
  let D := ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u s x) (directional (axis i) (u s) x)
  have hNear : Icc 0 T ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds ht.2)] with r h₀ h₁
    exact ⟨h₀,h₁.le⟩
  have hTime : HasDerivWithinAt (fun r => u (projIcc 0 T hT.le r) x) D (Ici 0) t :=
    (hEq s x).mono_of_mem_nhdsWithin hNear
  have hT₁ : derivWithin (fun r => c r x) (Ici 0) t = pr₁ D :=
    ((pr₁.hasFDerivAt.comp_hasDerivWithinAt t hTime).add_const 1).derivWithin (uniqueDiffOn_Ici _ t ht.1)
  have hT₂ : derivWithin (fun r => v r x) (Ici 0) t = pr₂ D :=
    (pr₂.hasFDerivAt.comp_hasDerivWithinAt t hTime).derivWithin (uniqueDiffOn_Ici _ t ht.1)
  have hSpatial : D = energyPairMap (c t x*divergence (v t) x-fderiv ℝ (c t) x (v t x),
      c t x • gradient (c t) x-fderiv ℝ (v t) x (v t x)) := by
    have hc : c t = fun y => (u s y).fst+1 := by funext y; dsimp only [c]; rw [hs]
    have hv : v t = fun y => (u s y).snd := by funext y; dsimp only [v]; rw [hs]
    rw [hc,hv]
    exact soundSpatialRhs_eq (hSlice.differentiable (by simp) x)
  rw [hT₁,hT₂,hSpatial]
  exact ⟨sub_add_cancel _ _,sub_add_cancel _ _⟩

end ChaplyginBlowup.Acoustic
