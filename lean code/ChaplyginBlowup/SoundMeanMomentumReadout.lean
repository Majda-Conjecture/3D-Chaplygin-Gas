import ChaplyginBlowup.SoundMeanPhysicalEquation
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The physical mean equation gives the gradient of the product of
the actual sound speed and the scalar mean. This is the quantity used
in the homogeneous Agmon step of the manuscript. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Newtonian

set_option maxHeartbeats 6400000 in
theorem gradient_meanSoundProduct_eq
    {Z U : Space → AcousticFibre} {x : Space}
    (hZ : DifferentiableAt ℝ Z x) (hU : DifferentiableAt ℝ U x) {d f : AcousticFibre}
    (hEq : d = (∑ i : Fin 3, soundPrincipal (axis i) (Z x) (fderiv ℝ U x (axis i))) +
      linearSoundLowerFromSpatialDerivative (fderiv ℝ Z x) (U x)+f) :
    gradient (fun y => (Z y).fst*(U y).fst) x = d.snd +
      (∑ i : Fin 3, (Z x).snd i • (fderiv ℝ U x (axis i)).snd) +
      (∑ i : Fin 3, (U x).snd i • (fderiv ℝ Z x (axis i)).snd)-f.snd := by
  let P := WithLp.sndL 2 ℝ ℝ Space
  let Q := WithLp.fstL 2 ℝ ℝ Space
  let z : Fin 3 → AcousticFibre := fun i => fderiv ℝ Z x (axis i)
  let u : Fin 3 → AcousticFibre := fun i => fderiv ℝ U x (axis i)
  have hTerm (A B : AcousticFibre) (i : Fin 3) :
      P (soundPrincipal (axis i) A B) = -(A.snd i) • B.snd+(A.fst*B.fst) • axis i := by
    rw [soundPrincipal_apply,acousticPrincipal_apply,inner_axis,map_add,map_smul,map_smul]
    change -(A.snd i) • B.snd + A.fst • (B.fst • axis i) = _
    rw [smul_smul]
  have hLower : P (linearSoundLowerFromSpatialDerivative (fderiv ℝ Z x) (U x)) =
      ∑ i : Fin 3, P (soundPrincipal (axis i) (U x) (z i)) := by
    simp only [linearSoundLowerFromSpatialDerivative,ContinuousLinearMap.sum_apply,
      comp_apply,apply_apply,flip_apply,map_sum,z]
  have hStep := congrArg P hEq
  simp only [map_add,map_sum,hLower,hTerm] at hStep
  change d.snd = (∑ i, ((-(Z x).snd i) • (u i).snd+((Z x).fst*(u i).fst) • axis i)) +
    (∑ i, ((-(U x).snd i) • (z i).snd+((U x).fst*(z i).fst) • axis i))+f.snd at hStep
  have hProd (i : Fin 3) :
      fderiv ℝ (fun y => (Z y).fst*(U y).fst) x (axis i) =
        (Z x).fst*(u i).fst+(U x).fst*(z i).fst := by
    have hc := Q.hasFDerivAt.comp x hZ.hasFDerivAt
    have hσ := Q.hasFDerivAt.comp x hU.hasFDerivAt
    have hp := (hc.mul hσ).fderiv
    change fderiv ℝ (fun y => (Z y).fst*(U y).fst) x = _ at hp
    rw [hp]
    simp only [add_apply,smul_apply,smul_eq_mul,comp_apply,z,u,WithLp.fstL_apply,Q,Function.comp_apply]
  have hGrad : gradient (fun y => (Z y).fst*(U y).fst) x =
      ∑ i : Fin 3, ((Z x).fst*(u i).fst+(U x).fst*(z i).fst) • axis i := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr
      (gradient (fun y => (Z y).fst*(U y).fst) x)]
    apply sum_congr rfl
    intro i _
    have he := hProd i
    rw [← inner_gradient_left,inner_axis] at he
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      congrArg (fun a : ℝ => a • axis i) he
  rw [hGrad,hStep]
  simp only [add_smul,neg_smul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  abel

end ChaplyginBlowup.Acoustic
