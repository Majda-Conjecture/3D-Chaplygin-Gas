import ChaplyginBlowup.WeightedSoundStrongLinearization
import ChaplyginBlowup.ClosedSobolevSpaceTimeExtensionWithWords
import ChaplyginBlowup.AcousticEnergyProjection

/-! Read the classical linearized solution on both endpoints of the actual
closed slab from the same weighted traces. The sound initial condition
is inherited while the initial velocity remains free. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 48000000 in
theorem exists_classicalSoundCorrection_from_weightedRate
    {T : ℝ} (hT : 0 < T) (a : ℝ) {R : ℝ} (hR : 0 < R) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (U V W : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t))
    (hW : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t))
    (hUV : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w)) (V w t) (Icc 0 T) t)
    (hVW : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (V w)) (W w t) (Icc 0 T) t)
    (u f : Icc (0:ℝ) T → Space → AcousticFibre)
    (hu : ∀ t, ContDiff ℝ ∞ (u t)) (hf : ∀ t, Continuous (f t))
    (hu₀ : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t)
    (hc : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x))
    (hv : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ v (t,x))
    (hcS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hvS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (hRate : ∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      f t x+∑ i : Fin 3, (soundPrincipal (axis i) (energyPairMap (c (t,x),v (t,x)))
        (fderiv ℝ (u t) x (axis i)-(conjugatingLogGradient a R x i) • u t x)+
        soundPrincipal (axis i) (u t x)
          (fderiv ℝ (fun y : Space => energyPairMap (c (t,y),v (t,y))) x (axis i)))) :
    ∃ (w : SpaceTime → Space) (σ : SpaceTime → ℝ),
      ContDiff ℝ 2 w ∧ ContDiff ℝ 2 σ ∧
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => w (t,x)) ∧
        ContDiff ℝ ∞ (fun x : Space => σ (t,x))) ∧
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • energyPairMap (σ (t,x),w (t,x))) ∧
      (∀ (t : Icc (0:ℝ) T) x, let L := soundLinearization v c w σ (t,x);
        conjugatingWeight a R x • energyPairMap (L.2,L.1) = f t x) ∧
      (acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0 → ∀ x, σ (0,x) = 0) := by
  obtain ⟨F,G,H,hRep,hTDer,hSlice,hSmooth,hWords⟩ :=
    exists_joint_contDiffTwo_extension_with_spatialWords_of_sobolevTimePaths hT U V W hU hV hW hUV hVW
  let I := Icc (0:ℝ) T
  let χ (x : Space) := conjugatingWeight a R x
  let X (p : SpaceTime) := F [] p.1 p.2
  let Y (p : SpaceTime) := (χ p.2)⁻¹ • X p
  let w (p : SpaceTime) := (Y p).snd
  let σ (p : SpaceTime) := (Y p).fst
  have hχ : ContDiff ℝ ∞ χ := conjugatingWeight_contDiff a R
  have hχnz (x : Space) : χ x ≠ 0 := (conjugatingWeight_pos a R x).ne'
  have hχi : ContDiff ℝ ∞ (fun x => (χ x)⁻¹) := hχ.inv hχnz
  have hX : ContDiff ℝ 2 X := hSmooth []
  have hWeight : ContDiff ℝ 2 (fun p : SpaceTime => (χ p.2)⁻¹) :=
    (hχi.comp contDiff_snd).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hY : ContDiff ℝ 2 Y := hWeight.smul hX
  have hw : ContDiff ℝ 2 w := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp hY
  have hσ : ContDiff ℝ 2 σ := (WithLp.fstL 2 ℝ ℝ Space).contDiff.comp hY
  have hYf : (fun p : SpaceTime => energyPairMap (σ p,w p)) = Y := by
    funext p
    rfl
  have hSame : (fun p : SpaceTime => χ p.2 • energyPairMap (σ p,w p)) = X := by
    funext p
    rw [show energyPairMap (σ p,w p) = Y p from congrFun hYf p]
    change χ p.2 • ((χ p.2)⁻¹ • X p) = _
    rw [smul_smul,mul_inv_cancel₀ (hχnz p.2),one_smul]
  have hXs (t : I) : ContDiff ℝ ∞ (fun x : Space => X (t,x)) := (hSlice [] t).1
  have hYS (t : I) : ContDiff ℝ ∞ (fun x : Space => Y (t,x)) := hχi.smul (hXs t)
  have huSame (t : I) : (fun x : Space => X (t,x)) = u t :=
    Measure.eq_of_ae_eq ((hRep [] t).1.symm.trans (hu₀ t)) (hXs t).continuous (hu t).continuous
  have hTValue (t : I) (x : Space) : fderiv ℝ X (t,x) (1,0) = G [] t x := by
    have h₁ := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt (t:ℝ) (hTDer [] t).1
    have hPath : HasDerivAt (fun s : ℝ => (s,x)) ((1,0):SpaceTime) t :=
      (hasDerivAt_id (t:ℝ)).prodMk (hasDerivAt_const (t:ℝ) x)
    have h₂ := ((hX.differentiable (by norm_num) (t,x)).hasFDerivAt).comp_hasDerivAt (t:ℝ) hPath
    exact h₂.unique h₁
  let Z (p : SpaceTime) := energyPairMap (c p,v p)
  have hZ (t : I) (x : Space) : DifferentiableAt ℝ Z (t,x) :=
    (energyPairMap.hasFDerivAt.comp ((t:ℝ),x) ((hc t x).hasFDerivAt.prodMk (hv t x).hasFDerivAt)).differentiableAt
  have hZs (t : I) : ContDiff ℝ ∞ (fun x : Space => Z (t,x)) :=
    energyPairMap.contDiff.comp ((hcS t).prodMk (hvS t))
  have hxDer (A : SpaceTime → AcousticFibre) (t : I) (x : Space)
      (hA : DifferentiableAt ℝ A (t,x)) (i : Fin 3) :
      fderiv ℝ A (t,x) (spatialDirection i) = fderiv ℝ (fun y : Space => A (t,y)) x (axis i) := by
    have h := (hA.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (t:ℝ) x)).fderiv
    exact (congrArg (fun L : Space →L[ℝ] AcousticFibre => L (axis i)) h).symm
  refine ⟨w,σ,hw,hσ,?_,?_,?_,?_⟩
  · intro t
    exact ⟨(WithLp.sndL 2 ℝ ℝ Space).contDiff.comp (hYS t),(WithLp.fstL 2 ℝ ℝ Space).contDiff.comp (hYS t)⟩
  · intro t
    filter_upwards [(hRep [] t).1] with x hx
    change U [] t x = X (t,x) at hx
    exact hx.trans (congrFun hSame ((t:ℝ),x)).symm
  · intro t x
    let S (x : Space) := f t x+∑ i : Fin 3, (soundPrincipal (axis i) (Z (t,x))
        (fderiv ℝ (u t) x (axis i)-(conjugatingLogGradient a R x i) • u t x)+
        soundPrincipal (axis i) (u t x) (fderiv ℝ (fun y : Space => Z (t,y)) x (axis i)))
    have hSc : Continuous S := by
      have hSt (i : Fin 3) : Continuous (fun x => fderiv ℝ (u t) x (axis i)) :=
        ((hu t).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
      have hSX (i : Fin 3) : Continuous (fun x => fderiv ℝ (fun y : Space => Z (t,y)) x (axis i)) :=
        ((hZs t).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
      have hG (i : Fin 3) : Continuous (fun x => conjugatingLogGradient a R x i) := by
        exact (EuclideanSpace.proj i).continuous.comp (conjugatingLogGradient_contDiff a hR).continuous
      refine (hf t).add (continuous_finsetSum _ fun i _ => ?_)
      exact (((soundPrincipal (axis i)).continuous.comp (hZs t).continuous).clm_apply
        ((hSt i).sub ((hG i).smul (hu t).continuous))).add
        (((soundPrincipal (axis i)).continuous.comp (hu t).continuous).clm_apply (hSX i))
    have hRatePoint : (G [] t : Space → AcousticFibre) = S :=
      Measure.eq_of_ae_eq ((hRep [] t).2.1.symm.trans (hRate t)) (G [] t).continuous hSc
    have hStrong := weighted_soundLinearization_eq_weightedPrincipalProducts a R (hv t x)
      (hw.differentiable (by norm_num) (t,x)) (hc t x) (hσ.differentiable (by norm_num) (t,x))
    dsimp only at hStrong
    rw [hSame] at hStrong
    have eX : ∀ i : Fin 3, fderiv ℝ X (t,x) (spatialDirection i) = fderiv ℝ (u t) x (axis i) := by
      intro i
      rw [hxDer X t x (hX.differentiable (by norm_num) (t,x)) i,huSame]
    have eZ : ∀ i : Fin 3, fderiv ℝ Z (t,x) (spatialDirection i) =
        fderiv ℝ (fun y : Space => Z (t,y)) x (axis i) := hxDer Z t x (hZ t x)
    have hUvalue : conjugatingWeight a R x • energyPairMap (σ (t,x),w (t,x)) = u t x :=
      (congrFun hSame ((t:ℝ),x)).trans (congrFun (huSame t) x)
    change χ x • _ = _
    rw [hStrong,hTValue]
    change G [] t x-(∑ i : Fin 3, (soundPrincipal (axis i) (Z (t,x))
      (fderiv ℝ X (t,x) (spatialDirection i)-
        (conjugatingLogGradient a R x i) • (conjugatingWeight a R x • energyPairMap (σ (t,x),w (t,x))))+
      soundPrincipal (axis i) (conjugatingWeight a R x • energyPairMap (σ (t,x),w (t,x)))
        (fderiv ℝ Z (t,x) (spatialDirection i)))) = f t x
    simp_rw [eX,eZ,hUvalue,congrFun hRatePoint x]
    simp only [S]
    abel
  · intro hInit x
    let t := leftEndpoint hT.le
    have h₀ : (fun x : Space => (X (t,x)).fst) =ᵐ[volume] 0 := by
      have hLp := acousticScalarL2_ae (U [] t)
      rw [hInit] at hLp
      filter_upwards [hLp,(hRep [] t).1,Lp.coeFn_zero ℝ 2 volume] with y hy hd hz
      change (0 : HilbertSpatialL2 ℝ) y = (U [] t y).fst at hy
      change U [] t y = X (t,y) at hd
      change (X (t,y)).fst = 0
      rw [← hd,← hy]
      exact hz
    have hXzero := Measure.eq_of_ae_eq h₀ ((WithLp.fstL 2 ℝ ℝ Space).continuous.comp (hXs t).continuous)
      continuous_const
    change (χ x)⁻¹*(X (t,x)).fst = 0
    rw [congrFun hXzero x]
    simp

end ChaplyginBlowup.Acoustic
