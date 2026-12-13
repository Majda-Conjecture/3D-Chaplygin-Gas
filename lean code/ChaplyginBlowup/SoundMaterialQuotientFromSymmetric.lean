import ChaplyginBlowup.SoundSymmetricEvolution
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The two physical material quotients follow from the symmetric
equation on a spatial slice. The time derivative is supplied by the
actual closed time trace and can be one-sided at either endpoint. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Newtonian

set_option maxHeartbeats 9600000 in
theorem soundMaterialQuotients_of_symmetric_slice {Z : Space → AcousticFibre}
    {x : Space} (hZ : DifferentiableAt ℝ Z x) (d : AcousticFibre)
    (hc : (Z x).fst ≠ 0)
    (hd : d = ∑ i : Fin 3, soundPrincipal (axis i) (Z x) (fderiv ℝ Z x (axis i))) :
    let c (y : Space) := (Z y).fst
    let v (y : Space) := (Z y).snd
    gradient c x = (c x)⁻¹ • (d.snd+fderiv ℝ v x (v x)) ∧
      divergence v x = (c x)⁻¹ • (d.fst+fderiv ℝ c x (v x)) := by
  intro c v
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let dc := fderiv ℝ c x
  let dv := fderiv ℝ v x
  have hC : dc = P.comp (fderiv ℝ Z x) := (P.hasFDerivAt.comp x hZ.hasFDerivAt).fderiv
  have hV : dv = Q.comp (fderiv ℝ Z x) := (Q.hasFDerivAt.comp x hZ.hasFDerivAt).fderiv
  have hC' (i : Fin 3) : (fderiv ℝ Z x (axis i)).fst = dc (axis i) := by rw [hC]; rfl
  have hV' (i : Fin 3) : (fderiv ℝ Z x (axis i)).snd = dv (axis i) := by rw [hV]; rfl
  have hTerm (i : Fin 3) :
      soundPrincipal (axis i) (Z x) (fderiv ℝ Z x (axis i)) =
        energyPairMap (-(v x i)*dc (axis i)+c x*(dv (axis i) i),
          -(v x i) • dv (axis i)+(c x*dc (axis i)) • axis i) := by
    have h₁ : ⟪(Z x).snd,axis i⟫_ℝ = v x i := inner_axis _ _
    have h₂ : ⟪axis i,(fderiv ℝ Z x (axis i)).snd⟫_ℝ = (fderiv ℝ Z x (axis i)).snd i :=
      (real_inner_comm _ _).trans (inner_axis _ _)
    rw [soundPrincipal_apply,acousticPrincipal_apply,h₁,h₂]
    change -(v x i) • fderiv ℝ Z x (axis i)+c x •
      energyPairMap ((fderiv ℝ Z x (axis i)).snd i,
        (fderiv ℝ Z x (axis i)).fst • axis i) = _
    have hRep : fderiv ℝ Z x (axis i) = energyPairMap (dc (axis i),dv (axis i)) := by
      rw [← hC',← hV']
      rfl
    rw [hC',hV',hRep,← map_smul,← map_smul,← map_add]
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,smul_smul]
  have hBasis (y : Space) : ∑ i : Fin 3, y i • axis i = y := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
  have hGrad : ∑ i : Fin 3, dc (axis i) • axis i = gradient c x := by
    rw [← hBasis (gradient c x)]
    apply sum_congr rfl
    intro i _
    have h : ⟪gradient c x,axis i⟫_ℝ = dc (axis i) := inner_gradient_left
    rw [inner_axis] at h
    exact congrArg (fun r : ℝ => r • axis i) h.symm
  have hT {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Space →L[ℝ] E) :
      ∑ i : Fin 3, v x i • A (axis i) = A (v x) := by
    conv_rhs => rw [← hBasis (v x),map_sum]
    simp only [map_smul]
  have hD : ∑ i : Fin 3, dv (axis i) i = divergence v x := rfl
  have hForm : d = energyPairMap (-dc (v x)+c x*divergence v x,
      -dv (v x)+c x • gradient c x) := by
    rw [hd]
    simp only [hTerm,← map_sum]
    congr 1
    apply Prod.ext
    · simp only [Prod.fst_sum,Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib,
        ← Finset.mul_sum,hD]
      rw [show (∑ i : Fin 3, v x i * dc (axis i)) = dc (v x) from hT dc]
    · simp only [Prod.snd_sum,Finset.sum_add_distrib,neg_smul,Finset.sum_neg_distrib,
        ← smul_smul,← Finset.smul_sum,hGrad]
      rw [hT dv]
  have hc' : c x ≠ 0 := hc
  have h₁ : d.snd = -dv (v x)+c x • gradient c x := congrArg (fun u : AcousticFibre => u.snd) hForm
  have h₂ : d.fst = -dc (v x)+c x*divergence v x := congrArg (fun u : AcousticFibre => u.fst) hForm
  constructor
  · rw [h₁,neg_add_cancel_comm,smul_smul,inv_mul_cancel₀ hc',one_smul]
  · rw [h₂,neg_add_cancel_comm,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc',one_mul]

end ChaplyginBlowup.Acoustic
