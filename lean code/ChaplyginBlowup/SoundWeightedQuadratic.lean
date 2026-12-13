import ChaplyginBlowup.SoundProfileJet
import ChaplyginBlowup.SoundSymmetricEvolution

/-! Read the polynomial sound-speed equation in the Hilbert fibre used
by the linear acoustic estimates. The weighted quadratic part is a
finite sum of the same coordinate products as the energy equation. -/

noncomputable section

open Set Finset InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Newtonian

def soundFibreEquiv : SoundState ≃L[ℝ] AcousticFibre :=
  (ContinuousLinearEquiv.prodComm ℝ Space ℝ).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm

@[simp] theorem soundFibreEquiv_apply (U : SoundState) :
    soundFibreEquiv U = energyPairMap (U.snd,U.fst) := rfl

set_option maxHeartbeats 6400000 in
theorem soundSpaceOperator_eq_fibre_principal (U : SoundState) (J : SoundJet) :
    soundFibreEquiv (soundSpaceOperator U J) =
      -(∑ i : Fin 3, soundPrincipal (axis i) (soundFibreEquiv U)
        (soundFibreEquiv (J (0,axis i)))) := by
  let D (i : Fin 3) := J (0,axis i)
  have hU : ∑ i : Fin 3, U.fst i • axis i = U.fst := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr U.fst
  have hDirs : ∑ i : Fin 3, U.fst i • ((0:ℝ),axis i) = (0,U.fst) := by
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst,smul_zero,Finset.sum_const_zero]
    · simpa only [Prod.snd_sum,Prod.smul_snd] using hU
  have hJ : J (0,U.fst) = ∑ i : Fin 3, U.fst i • D i := by
    rw [← hDirs,map_sum]
    exact sum_congr rfl fun i _ => map_smul J _ _
  have hPrincipal (i : Fin 3) :
      soundPrincipal (axis i) (soundFibreEquiv U) (soundFibreEquiv (D i)) =
        energyPairMap (-(U.fst i) • ((D i).snd,(D i).fst)+
          U.snd • ((D i).fst i,(D i).snd • axis i)) := by
    rw [soundPrincipal_apply,acousticPrincipal_apply]
    change -(⟪U.fst,axis i⟫_ℝ) • energyPairMap ((D i).snd,(D i).fst)+
      U.snd • energyPairMap (⟪axis i,(D i).fst⟫_ℝ,(D i).snd • axis i) = _
    have hi : ⟪axis i,(D i).fst⟫_ℝ = (D i).fst i :=
      (real_inner_comm (D i).fst (axis i)).trans (inner_axis (D i).fst i)
    simp only [hi,inner_axis,map_add,map_smul]
  change energyPairMap
      ((J (0,U.fst)).snd-U.snd*(∑ i : Fin 3, (D i).fst i),
        (J (0,U.fst)).fst-U.snd • ∑ i : Fin 3, (D i).snd • axis i) =
      -(∑ i : Fin 3, soundPrincipal (axis i) (soundFibreEquiv U) (soundFibreEquiv (D i)))
  simp_rw [hPrincipal]
  rw [← map_sum,← map_neg,hJ]
  apply congrArg energyPairMap
  apply Prod.ext
  · simp only [Prod.snd_sum,Prod.fst_neg,Prod.fst_sum,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_add,smul_eq_mul,neg_mul,sum_add_distrib,sum_neg_distrib,← mul_sum]
    ring
  · simp only [Prod.fst_sum,Prod.snd_neg,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
      Prod.snd_add,neg_smul,sum_add_distrib,sum_neg_distrib,← smul_sum]
    abel

theorem soundSpaceOperator_eq_closedSlabPrincipal {S : Set SpaceTime}
    (hS : UniqueDiffOn ℝ S) {U V : SpaceTime → SoundState}
    (hV : DifferentiableOn ℝ V S) :
    EqOn (fun z => soundFibreEquiv (soundSpaceOperator (U z) (fderivWithin ℝ V S z)))
      (fun z => -(∑ i : Fin 3, soundPrincipal (axis i) (soundFibreEquiv (U z))
        (fderivWithin ℝ (soundFibreEquiv ∘ V) S z (0,axis i)))) S := by
  intro z hz
  have hD := (soundFibreEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt z
    (hV z hz).hasFDerivWithinAt).fderivWithin (hS z hz)
  change soundFibreEquiv (soundSpaceOperator (U z) (fderivWithin ℝ V S z)) =
    -(∑ i : Fin 3, soundPrincipal (axis i) (soundFibreEquiv (U z))
      (fderivWithin ℝ (soundFibreEquiv ∘ V) S z (0,axis i)))
  rw [show fderivWithin ℝ (soundFibreEquiv ∘ V) S z = _ from hD,soundSpaceOperator_eq_fibre_principal] <;> rfl

set_option maxHeartbeats 6800000 in
theorem soundLinearizationWithin_eq_fibre_coordinates {S : Set SpaceTime}
    (hS : UniqueDiffOn ℝ S) {Z W : SpaceTime → SoundState}
    (hZ : DifferentiableOn ℝ Z S) (hW : DifferentiableOn ℝ W S) :
    let X := soundFibreEquiv ∘ Z
    let Y := soundFibreEquiv ∘ W
    EqOn (fun z => soundFibreEquiv (soundJetResidual (Z z) (fderivWithin ℝ W S z)+
      soundSpaceOperator (W z) (fderivWithin ℝ Z S z)))
      (fun z => fderivWithin ℝ Y S z (1,0) -
        ((∑ i : Fin 3, soundPrincipal (axis i) (X z) (fderivWithin ℝ Y S z (0,axis i)))+
          ∑ i : Fin 3, soundPrincipal (axis i) (Y z) (fderivWithin ℝ X S z (0,axis i)))) S := by
  intro X Y z hz
  have hDt := (soundFibreEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt z
    (hW z hz).hasFDerivWithinAt).fderivWithin (hS z hz)
  have hFirst := soundSpaceOperator_eq_closedSlabPrincipal hS (U := Z) hW hz
  have hSecond := soundSpaceOperator_eq_closedSlabPrincipal hS (U := W) hZ hz
  dsimp only at hFirst hSecond
  simp only [soundJetResidual,map_add]
  rw [hFirst,hSecond]
  have ht : fderivWithin ℝ Y S z (1,0) = soundFibreEquiv (fderivWithin ℝ W S z (1,0)) := by
    rw [show fderivWithin ℝ Y S z = _ from hDt] <;> rfl
  rw [ht]
  change _ = soundFibreEquiv (fderivWithin ℝ W S z (1,0))-_
  abel

/-- Conjugating a first-order product replaces its second input by the
weighted input and two explicitly given reciprocal-weight coefficients. -/
theorem weighted_bilinear_derivative_eq {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set SpaceTime} {z : SpaceTime} (hz : UniqueDiffWithinAt ℝ S z)
    (B : E →L[ℝ] F →L[ℝ] G) (d : SpaceTime) (w : SpaceTime → ℝ)
    (hw : ∀ y,w y ≠ 0) (hInv : DifferentiableWithinAt ℝ (fun y => (w y)⁻¹) S z)
    (U : SpaceTime → E) (V : SpaceTime → F)
    (hVw : DifferentiableWithinAt ℝ (fun y => w y • V y) S z) :
    w z • B (U z) (fderivWithin ℝ V S z d) =
      (w z)⁻¹ • B (w z • U z) (fderivWithin ℝ (fun y => w y • V y) S z d)+
      fderivWithin ℝ (fun y => (w y)⁻¹) S z d • B (w z • U z) (w z • V z) := by
  let Vw (y : SpaceTime) := w y • V y
  let a (y : SpaceTime) := (w y)⁻¹
  have hV : (fun y => a y • Vw y) = V := by
    funext y
    simp only [a,Vw,smul_smul,inv_mul_cancel₀ (hw y),one_smul]
  have hd : fderivWithin ℝ V S z =
      a z • fderivWithin ℝ Vw S z+(fderivWithin ℝ a S z).smulRight (Vw z) := by
    rw [← fderivWithin_fun_smul hz hInv hVw,hV]
  rw [hd,add_apply,smul_apply,smulRight_apply,map_add,map_smul,map_smul,smul_add]
  simp only [map_smul,smul_apply,smul_comm (w z) (a z),
    smul_comm (w z) (fderivWithin ℝ a S z d),a,Vw]

set_option maxHeartbeats 8300000 in
theorem weighted_soundSpaceOperator_eq_coordinate_products {S : Set SpaceTime}
    (hS : UniqueDiffOn ℝ S) {w : SpaceTime → ℝ}
    (hw : ContDiffOn ℝ ∞ w S) (hw₀ : ∀ z,w z ≠ 0)
    {U V : SpaceTime → SoundState} (hV : ContDiffOn ℝ ∞ V S) :
    let a (z : SpaceTime) := (w z)⁻¹
    let Uω (z : SpaceTime) := w z • soundFibreEquiv (U z)
    let Vω (z : SpaceTime) := w z • soundFibreEquiv (V z)
    EqOn (fun z => w z • soundFibreEquiv (soundSpaceOperator (U z) (fderivWithin ℝ V S z)))
      (fun z => -(∑ i : Fin 3, (
        a z • soundPrincipal (axis i) (Uω z) (fderivWithin ℝ Vω S z (0,axis i))+
          fderivWithin ℝ a S z (0,axis i) • soundPrincipal (axis i) (Uω z) (Vω z)))) S := by
  intro a Uω Vω z hz
  have hW := soundSpaceOperator_eq_closedSlabPrincipal hS (U := U) (hV.differentiableOn (by simp)) hz
  have ha : DifferentiableWithinAt ℝ a S z :=
    (hw.inv (fun y _ => hw₀ y)).differentiableOn (by simp) z hz
  have hDV : DifferentiableWithinAt ℝ Vω S z :=
    (hw.smul (soundFibreEquiv.contDiff.comp_contDiffOn hV)).differentiableOn (by simp) z hz
  dsimp only at hW ⊢
  rw [hW,smul_neg,Finset.smul_sum]
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun i _ =>
    weighted_bilinear_derivative_eq (hS z hz) (soundPrincipal (axis i)) (0,axis i)
      w hw₀ ha (fun y => soundFibreEquiv (U y)) (fun y => soundFibreEquiv (V y)) hDV

end ChaplyginBlowup.Acoustic

