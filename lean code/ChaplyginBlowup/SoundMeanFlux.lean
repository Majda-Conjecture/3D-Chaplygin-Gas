import ChaplyginBlowup.SoundDifferenceEnergy
import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.AcousticOrderedEquations

/-! The exact local energy flux of a forced mean profile is the acoustic
flux of its physical background. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Newtonian

theorem soundDifferenceEnergy_eq_fibre_norm (U : AcousticFibre) :
    soundDifferenceEnergy U.fst U.snd = ‖U‖^2/2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,soundDifferenceEnergy,Real.norm_eq_abs,sq_abs]

theorem soundMean_flux_coordinate (Z U : AcousticFibre) (i : Fin 3) :
    (soundDifferenceFlux Z.snd Z.fst U.fst U.snd) i =
      -⟪U,soundPrincipal (axis i) Z U⟫/2 := by
  rw [soundPrincipal_apply,acousticPrincipal_apply,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,inner_axis,real_inner_self_eq_norm_sq]
  have hPair : ⟪U,energyPairMap (⟪axis i,U.snd⟫,U.fst • axis i)⟫ =
      2*U.fst*U.snd i := by
    rw [WithLp.prod_inner_apply,Real.inner_apply]
    change U.fst * ⟪axis i,U.snd⟫+⟪U.snd,U.fst • axis i⟫ = _
    have hAxis : ⟪axis i,U.snd⟫_ℝ = U.snd i :=
      (real_inner_comm _ _).trans (inner_axis _ _)
    rw [hAxis,real_inner_smul_right,inner_axis]
    ring
  rw [hPair]
  change soundDifferenceEnergy U.fst U.snd*Z.snd i-(Z.fst*U.fst)*U.snd i = _
  rw [soundDifferenceEnergy_eq_fibre_norm]
  ring

set_option maxHeartbeats 6500000 in
theorem soundMean_localEnergy_balance {U Z : SpaceTime → AcousticFibre} {t : ℝ} {x : Space}
    (hU : DifferentiableAt ℝ U (t,x)) (hZ : DifferentiableAt ℝ Z (t,x)) (G : AcousticFibre)
    (hEq : fderiv ℝ U (t,x) (1,0) =
      (∑ i, soundPrincipal (axis i) (Z (t,x)) (fderiv ℝ U (t,x) (spatialDirection i)))+G) :
    let E (p : SpaceTime) := soundDifferenceEnergy (U p).fst (U p).snd
    let F (p : SpaceTime) := soundDifferenceFlux (Z p).snd (Z p).fst (U p).fst (U p).snd
    timePartial E (t,x)+divergence (fun y => F (t,y)) x =
      ⟪U (t,x),G⟫-(∑ i, ⟪U (t,x),soundPrincipal (axis i)
        (fderiv ℝ Z (t,x) (spatialDirection i)) (U (t,x))⟫)/2 := by
  intro E F
  let p : SpaceTime := (t,x)
  let u (y : Space) := U (t,y)
  let z (y : Space) := Z (t,y)
  let A (i : Fin 3) (y : Space) := soundPrincipal (axis i) (z y)
  let D (i : Fin 3) := fderiv ℝ U p (spatialDirection i)
  let B (i : Fin 3) := soundPrincipal (axis i) (fderiv ℝ Z p (spatialDirection i))
  have hTime : timePartial E p = ⟪U p,fderiv ℝ U p (1,0)⟫ := by
    have ht := (slice_derivative hU).norm_sq.div_const 2
    have hf : DifferentiableAt ℝ E p := by
      have hE : E = fun q => ‖U q‖^2/2 := funext (fun q => soundDifferenceEnergy_eq_fibre_norm (U q))
      rw [hE]
      simpa only [div_eq_mul_inv] using (hU.norm_sq (𝕜 := ℝ)).mul_const ((2 : ℝ)⁻¹)
    have ht' := slice_derivative hf
    have hVal (s : ℝ) : E (s,x) = ‖U (s,x)‖^2/2 := soundDifferenceEnergy_eq_fibre_norm _
    have he : (fun s : ℝ => E (s,x)) = (fun s => ‖U (s,x)‖^2/2) := funext hVal
    rw [he] at ht'
    have h := ht'.unique ht
    exact h.trans (by ring)
  have hUSlice : HasFDerivAt u ((fderiv ℝ U p).comp (inr ℝ ℝ Space)) x :=
    hU.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have hZSlice : HasFDerivAt z ((fderiv ℝ Z p).comp (inr ℝ ℝ Space)) x :=
    hZ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have hUD (i : Fin 3) : fderiv ℝ u x (axis i) = D i := by
    rw [hUSlice.fderiv]
    rfl
  have hA (i : Fin 3) : HasFDerivAt (A i)
      ((soundPrincipal (axis i)).comp ((fderiv ℝ Z p).comp (inr ℝ ℝ Space))) x :=
    (soundPrincipal (axis i)).hasFDerivAt.comp x hZSlice
  have hAD (i : Fin 3) : fderiv ℝ (A i) x (axis i) = B i := by
    rw [(hA i).fderiv]
    rfl
  have hFDeriv : DifferentiableAt ℝ (fun y => F (t,y)) x := by
    have hv := (WithLp.sndL 2 ℝ ℝ Space).differentiableAt.comp x hZSlice.differentiableAt
    have hc := (WithLp.fstL 2 ℝ ℝ Space).differentiableAt.comp x hZSlice.differentiableAt
    have hp := (WithLp.fstL 2 ℝ ℝ Space).differentiableAt.comp x hUSlice.differentiableAt
    have hq := (WithLp.sndL 2 ℝ ℝ Space).differentiableAt.comp x hUSlice.differentiableAt
    have hE : DifferentiableAt ℝ (fun y => soundDifferenceEnergy (u y).fst (u y).snd) x := by
      simp only [soundDifferenceEnergy_eq_fibre_norm]
      simpa only [div_eq_mul_inv] using
        (hUSlice.differentiableAt.norm_sq (𝕜 := ℝ)).mul_const ((2 : ℝ)⁻¹)
    exact (hE.smul hv).sub ((hc.mul hp).smul hq)
  have hDiv (i : Fin 3) :
      fderiv ℝ (fun y => F (t,y)) x (axis i) i =
        -⟪u x,A i x (D i)⟫-⟪u x,B i (u x)⟫/2 := by
    let C := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    have hComp := C.hasFDerivAt.comp x hFDeriv.hasFDerivAt
    have hCompEq (y : Space) : C (F (t,y)) = (-(1/2):ℝ)*⟪u y,A i y (u y)⟫ := by
      rw [show C (F (t,y)) = -⟪u y,A i y (u y)⟫/2 from soundMean_flux_coordinate (z y) (u y) i]
      ring
    have hEqfun : (fun y => C (F (t,y))) = fun y => (-(1/2):ℝ)*⟪u y,A i y (u y)⟫ := funext hCompEq
    have hUd : HasFDerivAt u (fderiv ℝ u x) x := hUSlice.differentiableAt.hasFDerivAt
    have hAi : HasFDerivAt (A i) (fderiv ℝ (A i) x) x := (hA i).differentiableAt.hasFDerivAt
    have hProd := hAi.clm_apply hUd
    have hInner := (hUd.inner ℝ hProd).const_mul (-(1/2):ℝ)
    change HasFDerivAt (fun y => C (F (t,y))) _ x at hComp
    rw [hEqfun] at hComp
    have hD := congrArg (fun L : Space →L[ℝ] ℝ => L (axis i)) (hComp.fderiv.symm.trans hInner.fderiv)
    simp only [comp_apply,smul_apply,smul_eq_mul,fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply,add_apply,flip_apply] at hD
    have hSym : ⟪D i,A i x (u x)⟫ = ⟪u x,A i x (D i)⟫ := by
      change ⟪D i,soundPrincipal (axis i) (z x) (u x)⟫ =
        ⟪u x,soundPrincipal (axis i) (z x) (D i)⟫
      rw [soundPrincipal_apply,acousticPrincipal_inner,real_inner_comm]
    rw [inner_add_right,hUD,hAD,hSym] at hD
    have hRead : C (fderiv ℝ (fun y => F (t,y)) x (axis i)) =
        -⟪u x,A i x (D i)⟫-⟪u x,B i (u x)⟫/2 := hD.trans (by ring)
    exact hRead
  change timePartial E p + (∑ i, fderiv ℝ (fun y => F (t,y)) x (axis i) i) = _
  rw [hTime,hEq,inner_add_right,inner_sum]
  simp only [hDiv,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_div]
  dsimp only [p,u,z,A,D,B]
  ring

end ChaplyginBlowup.Acoustic
