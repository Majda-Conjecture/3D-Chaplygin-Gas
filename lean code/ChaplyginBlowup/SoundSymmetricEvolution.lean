import ChaplyginBlowup.AcousticSymmetricCoefficient
import ChaplyginBlowup.SoundNewtonRemainder
import ChaplyginBlowup.NewtonianPoisson
import ChaplyginBlowup.AcousticGlobalFluxLimit

/-! The nonlinear sound-speed system is a symmetric evolution on the same
Hilbert fibre already used for the linear acoustic problem. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Newtonian

def soundRest : AcousticFibre := energyPairMap (1,0)

def soundPrincipal (e : Space) : AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  -((innerSL ℝ e).comp (WithLp.sndL 2 ℝ ℝ Space)).smulRight
    (ContinuousLinearMap.id ℝ AcousticFibre) +
  (WithLp.fstL 2 ℝ ℝ Space).smulRight (acousticExchange e)

theorem soundPrincipal_apply (e : Space) (Z : AcousticFibre) :
    soundPrincipal e Z = acousticPrincipal e Z.fst Z.snd := by
  simp only [soundPrincipal,acousticPrincipal,add_apply,neg_apply,smulRight_apply,
    comp_apply,innerSL_apply_apply,WithLp.fstL_apply,WithLp.sndL_apply,
    ← neg_smul,real_inner_comm e Z.snd]

theorem soundPrincipal_norm_le (e : Space) : ‖soundPrincipal e‖ ≤ 2*‖e‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro Z
  rw [soundPrincipal_apply]
  refine (acousticPrincipal_norm_le e Z.fst Z.snd).trans ?_
  have hF := WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) Z
  have hS := WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) Z
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ (‖Z‖+‖Z‖)*‖e‖ := mul_le_mul_of_nonneg_right (add_le_add hS hF) (norm_nonneg _)
    _ = _ := by ring

def soundPerturbation (v : SpaceTime → Space) (c : SpaceTime → ℝ) (z : SpaceTime) : AcousticFibre :=
  energyPairMap (c z-1,v z)

set_option maxHeartbeats 6200000 in
theorem soundPerturbation_symmetric_equation
    {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (hc : DifferentiableAt ℝ c z) :
    let U := soundPerturbation v c
    let R := soundResidual v c z
    fderiv ℝ U z (1,0) -
      (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+U z) (fderiv ℝ U z (0,axis i))) =
      energyPairMap (R.2,R.1) := by
  intro U R
  let dc := fderiv ℝ c z
  let dv := fderiv ℝ v z
  let d (i : Fin 3) : SpaceTime := (0,axis i)
  have hU (w : SpaceTime) : fderiv ℝ U z w = energyPairMap (dc w,dv w) := by
    have hD := energyPairMap.hasFDerivAt.comp z ((hc.hasFDerivAt.sub_const (1:ℝ)).prodMk hv.hasFDerivAt)
    exact congrArg (fun L : SpaceTime →L[ℝ] AcousticFibre => L w) hD.fderiv
  have hRest : soundRest+U z = energyPairMap (c z,v z) := by
    rw [show U z = energyPairMap (c z-1,v z) from rfl,soundRest,← map_add]
    simp only [Prod.mk_add_mk,zero_add]
    congr 2
    ring
  have hTerm (i : Fin 3) :
      soundPrincipal (axis i) (soundRest+U z) (fderiv ℝ U z (0,axis i)) =
      energyPairMap (-(v z i)*dc (d i)+c z*(dv (d i) i),
        -(v z i) • dv (d i)+(c z*dc (d i)) • axis i) := by
    rw [hRest,hU,soundPrincipal_apply]
    change acousticPrincipal (axis i) (c z) (v z) (energyPairMap (dc (d i),dv (d i))) = _
    rw [acousticPrincipal_apply,inner_axis]
    change -(v z i) • energyPairMap (dc (d i),dv (d i)) +
      c z • energyPairMap (⟪axis i,dv (d i)⟫,dc (d i) • axis i) = _
    rw [real_inner_comm (dv (d i)) (axis i),inner_axis,← map_smul,← map_smul,← map_add]
    simp only [Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,smul_smul]
  have hvSum : (∑ i : Fin 3, v z i • d i) = (0,v z) := by
    have he : ∑ i : Fin 3, v z i • axis i = v z := by
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v z)
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst,smul_zero,Finset.sum_const_zero,d]
    · simpa only [Prod.snd_sum,Prod.smul_snd,d] using he
  have hcSum : ∑ i : Fin 3, dc (d i) • axis i = spatialGradient c z := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (spatialGradient c z)]
    apply Finset.sum_congr rfl
    intro i _
    have h := spatialGradient_inner hc (axis i)
    rw [inner_axis] at h
    simpa only [d,dc,axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      congrArg (fun a : ℝ => a • axis i) h.symm
  have hdSum : (∑ i : Fin 3, dv (d i) i) = spatialDivergence v z :=
    (divergence_spatial_eq hv).symm
  have hD (f : SpaceTime →L[ℝ] ℝ) :
      (∑ i : Fin 3, v z i * f (d i)) = f (0,v z) := by
    rw [← hvSum,map_sum]
    simp only [map_smul,smul_eq_mul]
  have hV : (∑ i : Fin 3, v z i • dv (d i)) = dv (0,v z) := by
    rw [← hvSum,map_sum]
    simp only [map_smul]
  have hGen : (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+U z) (fderiv ℝ U z (0,axis i))) =
      energyPairMap (-(dc (0,v z))+c z*spatialDivergence v z,
        -(dv (0,v z))+c z • spatialGradient c z) := by
    simp only [hTerm,← map_sum]
    congr 1
    apply Prod.ext
    · simp only [Prod.fst_sum,Finset.sum_add_distrib,← Finset.mul_sum,neg_mul,
        Finset.sum_neg_distrib,hD,hdSum]
    · simp only [Prod.snd_sum,Finset.sum_add_distrib,neg_smul,Finset.sum_neg_distrib,hV,
        ← smul_smul,← Finset.smul_sum,hcSum]
  rw [hU,hGen,← map_sub]
  congr 1
  have he : (1,v z) = ((1:ℝ),(0:Space))+(0,v z) := by simp
  apply Prod.ext
  · change dc (1,0)-(-(dc (0,v z))+c z*spatialDivergence v z) =
      dc (1,v z)-c z*spatialDivergence v z
    rw [he,map_add]
    ring
  · change dv (1,0)-(-(dv (0,v z))+c z • spatialGradient c z) =
      dv (1,v z)-c z • spatialGradient c z
    rw [he,map_add]
    abel

end ChaplyginBlowup.Acoustic
