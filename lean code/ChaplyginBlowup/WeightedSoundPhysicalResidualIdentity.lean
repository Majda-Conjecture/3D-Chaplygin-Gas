import ChaplyginBlowup.ScaledSoundSymmetricQuadraticSource

/-! Identify the physical source of the weighted Newton map for an
arbitrary smooth current state, including the off-shell residual. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 10500000 in
theorem weightedSoundPerturbationResidual_eq_polynomial
    (a R : ℝ) {v : SpaceTime → Space} {c : SpaceTime → ℝ} {p : SpaceTime}
    (hv : DifferentiableAt ℝ v p) (hc : DifferentiableAt ℝ c p) :
    let W (q : SpaceTime) := conjugatingWeight a R q.2 • soundPerturbation v c q
    let u (x : Space) := W (p.1,x)
    let S := soundResidual v c p
    conjugatingWeight a R p.2 • energyPairMap (S.2,S.1) =
      fderiv ℝ W p (1,0)-(∑ i : Fin 3, soundPrincipal (axis i) soundRest
        (directional (axis i) u p.2-(conjugatingLogGradient a R p.2 i) • u p.2))+
        weightedSoundBilinearValue a R u u p.2 := by
  intro W u S
  let Z := soundPerturbation v c
  let χ (q : SpaceTime) := conjugatingWeight a R q.2
  let g := conjugatingLogGradient a R
  have hZ : DifferentiableAt ℝ Z p :=
    (energyPairMap.hasFDerivAt.comp p ((hc.hasFDerivAt.sub_const (1:ℝ)).prodMk hv.hasFDerivAt)).differentiableAt
  have hχ : DifferentiableAt ℝ χ p :=
    ((conjugatingWeight_contDiff a R).comp contDiff_snd).differentiable (by simp) p
  have hW : DifferentiableAt ℝ W p := hχ.smul hZ
  have hTime : fderiv ℝ W p (1,0) = χ p • fderiv ℝ Z p (1,0) := by
    change fderiv ℝ (fun q => χ q • Z q) p (1,0) = _
    rw [fderiv_fun_smul hχ hZ,add_apply,smul_apply,smulRight_apply]
    change _+fderiv ℝ (fun q : SpaceTime => conjugatingWeight a R q.2) p (1,0) • Z p = _
    rw [fderiv_spatial_conjugatingWeight]
    simp only [inner_zero_right,mul_zero,zero_smul,add_zero]
  have hSlice (i : Fin 3) : directional (axis i) u p.2 = fderiv ℝ W p (0,axis i) := by
    have h := hW.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact congrArg (fun L : Space →L[ℝ] AcousticFibre => L (axis i)) h.fderiv
  let D (i : Fin 3) := directional (axis i) u p.2-(g p.2 i) • u p.2
  have hRest (i : Fin 3) :
      χ p • soundPrincipal (axis i) soundRest (fderiv ℝ Z p (0,axis i)) =
        soundPrincipal (axis i) soundRest (D i) := by
    have h := conjugatingWeight_smul_soundPrincipal_spatial a R
      (U := fun _ => soundRest) (V := Z) hZ i
    change _ = (χ p)⁻¹ • soundPrincipal (axis i) (χ p • soundRest)
      (fderiv ℝ W p (0,axis i)-(g p.2 i) • u p.2) at h
    rw [map_smul,smul_apply,smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R p.2).ne',one_smul,
      ← hSlice i] at h
    exact h
  have hQuadratic (i : Fin 3) :
      χ p • soundPrincipal (axis i) (Z p) (fderiv ℝ Z p (0,axis i)) =
        (χ p)⁻¹ • soundPrincipal (axis i) (u p.2) (D i) := by
    have h := conjugatingWeight_smul_soundPrincipal_spatial a R (U := Z) (V := Z) hZ i
    change _ = (χ p)⁻¹ • soundPrincipal (axis i) (u p.2)
      (fderiv ℝ W p (0,axis i)-(g p.2 i) • u p.2) at h
    rw [← hSlice i] at h
    exact h
  have hEq : fderiv ℝ Z p (1,0)-
      (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+Z p) (fderiv ℝ Z p (0,axis i))) =
        energyPairMap (S.2,S.1) := soundPerturbation_symmetric_equation hv hc
  change χ p • energyPairMap (S.2,S.1) = fderiv ℝ W p (1,0)-
    (∑ i : Fin 3, soundPrincipal (axis i) soundRest (D i)) -
    (∑ i : Fin 3, (χ p)⁻¹ • soundPrincipal (axis i) (u p.2) (D i))
  rw [← hEq,smul_sub,Finset.smul_sum,← hTime]
  simp only [map_add,add_apply,smul_add,Finset.sum_add_distrib,hRest,hQuadratic]
  abel

end ChaplyginBlowup.Acoustic
