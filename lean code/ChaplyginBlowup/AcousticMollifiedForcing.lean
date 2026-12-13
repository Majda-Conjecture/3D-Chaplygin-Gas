import ChaplyginBlowup.AcousticFluxDerivatives

/-! Include both flux commutators in the ordinary source. The weighted source enters only through its convolution. -/
noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem vectorFluxMap_contDiff {k : WithTop ℕ∞} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ k c) (hnc : ∀ z, c z ≠ 0) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun z => vectorFluxMap (c z) (v z)) :=
  (contDiffOn_univ.mp (show ContDiffOn ℝ k (fun z => vectorFluxMap (c z) (v z)) univ from
    ((hc.contDiffOn.inv (fun z _ => hnc z)).smul contDiffOn_const).sub
      (contDiffOn_const.smulRight hv.contDiffOn)))

theorem scalarFluxMap_contDiff {k : WithTop ℕ∞} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ k c) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun z => scalarFluxMap (c z) (v z)) :=
  ((hc.pow 3).smul contDiff_const).sub
    (((innerSL ℝ (E := Space)).contDiff.comp hv).clm_comp contDiff_const)

def vectorFluxError (κ : SpaceTime → ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space) (U : Variables ℝ) :
    SpaceTime → Space :=
  mollificationError κ (fun z => vectorFluxMap (c z) (v z)) (fun z => (U.p z,U.q z))

def scalarFluxError (κ : SpaceTime → ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space) (U : Variables ℝ) :
    SpaceTime → ℝ :=
  mollificationError κ (fun z => scalarFluxMap (c z) (v z)) (fun z => (U.p z,U.q z))

theorem mollificationError_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [CompleteSpace E]
    {k : WithTop ℕ∞} {κ : SpaceTime → ℝ} {A : SpaceTime → E →L[ℝ] F} {W : SpaceTime → E}
    (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ) (hk : k ≤ ∞) (hA : ContDiff ℝ k A)
    (hW : LocallyIntegrable W volume) (hAW : LocallyIntegrable (fun z => A z (W z)) volume) :
    ContDiff ℝ k (mollificationError κ A W) :=
  ((smooth_mollify hκ hK hAW).of_le hk).sub
    (hA.clm_apply ((smooth_mollify hκ hK hW).of_le hk))

def vectorFluxErrorDiv (κ : SpaceTime → ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space) (U : Variables ℝ)
    (z : SpaceTime) : ℝ :=
  divergence (fun y => vectorFluxError κ c v U (z.1,y)) z.2

/-- Mollify both equations at the same scale. The pressure equation involves the spatial divergence of the flux commutator, whereas the potential equation involves the scalar flux commutator.
Both contribute to the ordinary source. -/
theorem weak_acoustic_mollify_split_of_contDiffOne {I : Set ℝ} (hI : MeasurableSet I) (U F Z : Variables ℝ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ 1 c) (hnc : ∀ z, c z ≠ 0) (hv : ContDiff ℝ 1 v)
    (hU : U.Sobolev (volume.restrict I))
    (hP : WeakBalanceOn I U.p (fun w => vectorFlux (c w) (v w) (U.q w) (U.p w)) (F.p + Z.p))
    (hΨ : WeakBalanceOn I U.potential 0 (fun w => scalarFlux (c w) (v w) (U.q w) (U.p w) +
      (F.potential + Z.potential) w))
    (hW : LocallyIntegrable (fun w => (U.p w,U.q w)) volume)
    (hu : LocallyIntegrable U.potential volume)
    (hA : LocallyIntegrable (fun w => vectorFlux (c w) (v w) (U.q w) (U.p w)) volume)
    (hB : LocallyIntegrable (fun w => scalarFlux (c w) (v w) (U.q w) (U.p w)) volume)
    (hf : LocallyIntegrable F.potential volume) (hg : LocallyIntegrable Z.potential volume)
    (hG : LocallyIntegrable F.p volume) (hH : LocallyIntegrable Z.p volume)
    {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ) {t : ℝ}
    (ht : KernelTimeInside κ t I) (x : Space) :
    let p := mollify κ U.p
    let ψ := mollify κ U.potential
    let G := mollify κ F.p + vectorFluxErrorDiv κ c v U
    let H := mollify κ Z.p
    let f := mollify κ F.potential + scalarFluxError κ c v U
    let g := mollify κ Z.potential
    spatialGradient ψ (t,x) = mollify κ U.q (t,x) ∧
    timePartial p (t,x) =
      divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))) x + (G+H) (t,x) ∧
    timePartial ψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + (f+g) (t,x) := by
  dsimp only
  obtain ⟨he,hP',hΨ'⟩ := weak_acoustic_mollify hI U hU hP hΨ hW hu hA hB (hf.add hg) (hG.add hH) hκ hK ht x
  have hp := smooth_mollify hκ hK (show LocallyIntegrable U.p volume from by
    intro z
    obtain ⟨S,hS,h⟩ := hW z
    exact ⟨S,hS,(fst ℝ ℝ Space).integrable_comp h⟩)
  have hψ := smooth_mollify hκ hK hu
  have hp₁ : ContDiff ℝ 1 (mollify κ U.p) := hp.of_le (by simp)
  have hq : ContDiff ℝ 1 (spatialGradient (mollify κ U.potential)) := (smooth_spatialGradient hψ).of_le (by simp)
  have hflux : ContDiff ℝ 1 (fun z => vectorFlux (c z) (v z)
      (spatialGradient (mollify κ U.potential) z) (mollify κ U.p z)) :=
    ((hc.inv hnc).smul hq).sub (hp₁.smul hv)
  have herror := mollificationError_contDiff hκ hK (by simp) (vectorFluxMap_contDiff hc hnc hv) hW hA
  let S := fun y : Space => (t,y)
  have hS : ContDiff ℝ 1 S := contDiff_const.prodMk contDiff_id
  have ha : DifferentiableAt ℝ (fun y : Space => vectorFlux (c (t,y)) (v (t,y))
      (spatialGradient (mollify κ U.potential) (t,y)) (mollify κ U.p (t,y))) x :=
    (hflux.comp hS).differentiable (by simp) x
  have hd : DifferentiableAt ℝ (fun y : Space => vectorFluxError κ c v U (t,y)) x :=
    (herror.comp hS).differentiable (by simp) x
  refine ⟨he,?_,?_⟩
  · change timePartial (mollify κ U.p) (t,x) = divergence (fun y =>
      vectorFlux (c (t,y)) (v (t,y)) (spatialGradient (mollify κ U.potential) (t,y)) (mollify κ U.p (t,y)) +
        vectorFluxError κ c v U (t,y)) x + mollify κ (F.p + Z.p) (t,x) at hP'
    have hdiv : divergence (fun y => vectorFlux (c (t,y)) (v (t,y))
        (spatialGradient (mollify κ U.potential) (t,y)) (mollify κ U.p (t,y)) + vectorFluxError κ c v U (t,y)) x =
        divergence (fun y => vectorFlux (c (t,y)) (v (t,y))
          (spatialGradient (mollify κ U.potential) (t,y)) (mollify κ U.p (t,y))) x + vectorFluxErrorDiv κ c v U (t,x) := by
      simp only [divergence,vectorFluxErrorDiv,fderiv_fun_add ha hd,add_apply,PiLp.add_apply,Finset.sum_add_distrib]
    rw [hP',hdiv]
    change _ + mollify κ (fun z => F.p z + Z.p z) (t,x) = _
    rw [mollify_add hκ.continuous hK hG hH]
    simp only [Pi.add_apply]
    abel
  · change timePartial (mollify κ U.potential) (t,x) = _ +
      (mollify κ (fun z => F.potential z + Z.potential z) (t,x) + scalarFluxError κ c v U (t,x)) at hΨ'
    rw [hΨ',mollify_add hκ.continuous hK hf hg]
    simp only [Pi.add_apply]
    abel

theorem weak_acoustic_mollify_split {I : Set ℝ} (hI : MeasurableSet I) (U F Z : Variables ℝ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ ∞ c) (hnc : ∀ z, c z ≠ 0) (hv : ContDiff ℝ ∞ v)
    (hU : U.Sobolev (volume.restrict I))
    (hP : WeakBalanceOn I U.p (fun w => vectorFlux (c w) (v w) (U.q w) (U.p w)) (F.p + Z.p))
    (hΨ : WeakBalanceOn I U.potential 0 (fun w => scalarFlux (c w) (v w) (U.q w) (U.p w) +
      (F.potential + Z.potential) w))
    (hW : LocallyIntegrable (fun w => (U.p w,U.q w)) volume)
    (hu : LocallyIntegrable U.potential volume)
    (hA : LocallyIntegrable (fun w => vectorFlux (c w) (v w) (U.q w) (U.p w)) volume)
    (hB : LocallyIntegrable (fun w => scalarFlux (c w) (v w) (U.q w) (U.p w)) volume)
    (hf : LocallyIntegrable F.potential volume) (hg : LocallyIntegrable Z.potential volume)
    (hG : LocallyIntegrable F.p volume) (hH : LocallyIntegrable Z.p volume)
    {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ) {t : ℝ}
    (ht : KernelTimeInside κ t I) (x : Space) :
    let p := mollify κ U.p
    let ψ := mollify κ U.potential
    let G := mollify κ F.p + vectorFluxErrorDiv κ c v U
    let H := mollify κ Z.p
    let f := mollify κ F.potential + scalarFluxError κ c v U
    let g := mollify κ Z.potential
    spatialGradient ψ (t,x) = mollify κ U.q (t,x) ∧
    timePartial p (t,x) =
      divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))) x + (G+H) (t,x) ∧
    timePartial ψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + (f+g) (t,x) :=
  weak_acoustic_mollify_split_of_contDiffOne hI U F Z (hc.of_le (by simp)) hnc (hv.of_le (by simp))
    hU hP hΨ hW hu hA hB hf hg hG hH hκ hK ht x

end ChaplyginBlowup.Acoustic
