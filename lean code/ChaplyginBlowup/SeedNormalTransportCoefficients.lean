import ChaplyginBlowup.SoundOrderedBoundedPath
import ChaplyginBlowup.SymmetricSlabFromCoefficientTraces

/-! The real prepared velocity supplies the scalar transport principal
part and the inverse-transpose normal's lower operator. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "F" => AcousticFibre
local notation "Cᵇ" => (Space →ᵇ F)
local notation "Op" => (F →L[ℝ] F)
local notation "Mᵇ" => (Space →ᵇ Op)

private def velocityComponent (i : Fin 3) : F →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space)

def seedTransportPrincipal (i : Fin 3) : F →L[ℝ] Op :=
  (-velocityComponent i).smulRight (ContinuousLinearMap.id ℝ F)

theorem seedTransportPrincipal_apply (i : Fin 3) (z u : F) :
    seedTransportPrincipal i z u = -(z.snd i) • u := rfl

def seedVectorStateEmbedding : Space →L[ℝ] F :=
  energyPairMap.comp (inr ℝ ℝ Space)

def seedAdjointNormalColumn (i : Fin 3) : F →L[ℝ] Op :=
  let P := WithLp.sndL 2 ℝ ℝ Space
  let J := (compL ℝ F ℝ F (toSpanSingleton ℝ (seedVectorStateEmbedding (axis i)))).comp
    (((compL ℝ F Space ℝ).flip P).comp ((innerSL ℝ (E := Space)).comp P))
  Neg.neg J

private theorem seedAdjointNormalColumn_apply (i : Fin 3) (z u : F) :
    seedAdjointNormalColumn i z u = -⟪z.snd,u.snd⟫_ℝ • seedVectorStateEmbedding (axis i) := by
  change -(⟪z.snd,u.snd⟫_ℝ • seedVectorStateEmbedding (axis i)) = _
  rw [neg_smul]

set_option maxHeartbeats 5300000 in
theorem sum_seedAdjointNormalColumn_eq {f : Space → F} (hf : ContDiff ℝ ∞ f) (x : Space) (u : F) :
    (∑ i : Fin 3, seedAdjointNormalColumn i (directional (axis i) f x)) u =
      seedVectorStateEmbedding (-((fderiv ℝ (fun y => (f y).snd) x).adjoint (u.snd))) := by
  let J := fderiv ℝ (fun y => (f y).snd) x
  have hJ : J = (WithLp.sndL 2 ℝ ℝ Space).comp (fderiv ℝ f x) :=
    ((WithLp.sndL 2 ℝ ℝ Space).hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  have hV (i : Fin 3) : (fderiv ℝ f x (axis i)).snd = J (axis i) :=
    congrArg (fun L : Space →L[ℝ] Space => L (axis i)) hJ.symm
  rw [_root_.sum_apply]
  simp only [directional,seedAdjointNormalColumn_apply,hV,← map_smul,← map_sum]
  apply congrArg seedVectorStateEmbedding
  simp only [neg_smul,sum_neg_distrib]
  congr 1
  have hb (i : Fin 3) : ⟪J (axis i),u.snd⟫_ℝ = J.adjoint u.snd i := by
    rw [← adjoint_inner_right,real_inner_comm,Newtonian.inner_axis]
  simp only [hb]
  simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (J.adjoint u.snd)

set_option maxHeartbeats 13300000 in
theorem exists_seedNormalTransport_coefficientTraces {T : ℝ}
    (Z : List (Fin 3) → Trace T Cᵇ)
    (hZ : ∀ l t x, HasFDerivAt (Z l t : Space → F)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x) :
    let v (t : Icc (0:ℝ) T) (x : Space) := (Z [] t x).snd
    ∃ (P : Fin 3 → List Space → Trace T Mᵇ) (Q : List Space → Trace T Mᵇ),
      (∀ i t, ContDiff ℝ ∞ (P i [] t : Space → Op)) ∧
      (∀ t, ContDiff ℝ ∞ (Q [] t : Space → Op)) ∧
      (∀ i l t x, P i l t x = orderedDerivative l (P i [] t : Space → Op) x) ∧
      (∀ l t x, Q l t x = orderedDerivative l (Q [] t : Space → Op) x) ∧
      (∀ i t x u, P i [] t x u = -(v t x i) • u) ∧
      (∀ i t x u w, ⟪u,P i [] t x w⟫_ℝ = ⟪P i [] t x u,w⟫_ℝ) ∧
      (∀ t x u, Q [] t x u = seedVectorStateEmbedding (-((fderiv ℝ (v t) x).adjoint (u.snd)))) ∧
      (∀ i l (t : Icc (0:ℝ) T), ‖P i (l.map axis) t‖ ≤ ‖seedTransportPrincipal i‖*‖Z l t‖) ∧
      (∀ l (t : Icc (0:ℝ) T), ‖Q (l.map axis) t‖ ≤
        ∑ i : Fin 3, ‖seedAdjointNormalColumn i‖*‖Z (i::l) t‖) := by
  intro v
  let R (l : List Space) (t : Icc (0:ℝ) T) := soundOrderedBoundedJet (fun j => Z j t) l
  have hR (l : List Space) : Continuous (R l) :=
    continuous_soundOrderedBoundedJet (fun j t => Z j t) (fun j => (Z j).continuous) l
  let P (i : Fin 3) (l : List Space) : Trace T Mᵇ :=
    ⟨fun t => (seedTransportPrincipal i).compLeftContinuousBounded Space (R l t),
      ((seedTransportPrincipal i).compLeftContinuousBounded Space).continuous.comp (hR l)⟩
  let B (i : Fin 3) (l : List Space) (t : Icc (0:ℝ) T) : Mᵇ :=
    (seedAdjointNormalColumn i).compLeftContinuousBounded Space (R (axis i::l) t)
  let Q (l : List Space) : Trace T Mᵇ :=
    ⟨fun t => ∑ i : Fin 3, B i l t,continuous_finsetSum univ fun i _ =>
      ((seedAdjointNormalColumn i).compLeftContinuousBounded Space).continuous.comp (hR (axis i::l))⟩
  have hSmooth (t : Icc 0 T) : ContDiff ℝ ∞ (Z [] t : Space → F) :=
    soundSpatialJets_contDiff _ (fun l x => hZ l t x) []
  have hRead (t : Icc 0 T) (l : List Space) (x : Space) :
      R l t x = orderedDerivative l (Z [] t : Space → F) x :=
    soundOrderedBoundedJet_apply _ (fun j y => hZ j t y) l x
  have hP (i : Fin 3) (l : List Space) (t : Icc 0 T) (x : Space) :
      P i l t x = orderedDerivative l (seedTransportPrincipal i ∘ (Z [] t : Space → F)) x := by
    change seedTransportPrincipal i (R l t x) = _
    rw [hRead,orderedDerivative_map isOpen_univ l _ (hSmooth t).contDiffOn (mem_univ x)] <;> rfl
  have hC (i : Fin 3) (t : Icc 0 T) :
      ContDiff ℝ ∞ (seedAdjointNormalColumn i ∘ directional (axis i) (Z [] t : Space → F)) :=
    (seedAdjointNormalColumn i).contDiff.comp (contDiffOn_univ.mp
      (directional_contDiffOn isOpen_univ _ (hSmooth t).contDiffOn))
  have hForm (t : Icc 0 T) (l : List Space) (x : Space) :
      Q l t x = orderedDerivative l
        (fun y => ∑ i, seedAdjointNormalColumn i (directional (axis i) (Z [] t : Space → F) y)) x := by
    change Q l t x = orderedDerivative l
      (fun y => ∑ i, (seedAdjointNormalColumn i ∘ directional (axis i) (Z [] t : Space → F)) y) x
    rw [orderedDerivative_finset_sum isOpen_univ l univ
      (fun i => seedAdjointNormalColumn i ∘ directional (axis i) (Z [] t : Space → F))
      (fun i _ => (hC i t).contDiffOn) (mem_univ x)]
    change BoundedContinuousFunction.evalCLM ℝ x (∑ i, B i l t) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    change seedAdjointNormalColumn i (R (axis i::l) t x) = _
    rw [hRead,orderedDerivative_map isOpen_univ l _ (contDiffOn_univ.mp
      (directional_contDiffOn isOpen_univ _ (hSmooth t).contDiffOn)).contDiffOn (mem_univ x)]
    simp only [Function.comp_apply]
    rw [orderedDerivative_directional isOpen_univ l _ (hSmooth t).contDiffOn (mem_univ x)] <;> rfl
  have hP₀ (i : Fin 3) (t : Icc 0 T) :
      (P i [] t : Space → Op) = seedTransportPrincipal i ∘ (Z [] t : Space → F) :=
    funext fun x => hP i [] t x
  have hQ₀ (t : Icc 0 T) :
      (Q [] t : Space → Op) = fun y => ∑ i,
        seedAdjointNormalColumn i (directional (axis i) (Z [] t : Space → F) y) :=
    funext fun x => hForm t [] x
  refine ⟨P,Q,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i t
    rw [hP₀]
    exact (seedTransportPrincipal i).contDiff.comp (hSmooth t)
  · intro t
    rw [hQ₀]
    exact ContDiff.sum fun i _ => hC i t
  · intro i l t x
    rw [hP₀]
    exact hP i l t x
  · intro l t x
    rw [hQ₀]
    exact hForm t l x
  · intro i t x u
    have he := congrFun (hP₀ i t) x
    change P i [] t x = seedTransportPrincipal i (Z [] t x) at he
    rw [he,seedTransportPrincipal_apply]
  · intro i t x u w
    have he := congrFun (hP₀ i t) x
    change P i [] t x = seedTransportPrincipal i (Z [] t x) at he
    rw [he,seedTransportPrincipal_apply,seedTransportPrincipal_apply,real_inner_smul_right,real_inner_smul_left]
  · intro t x u
    have he := congrFun (hQ₀ t) x
    change Q [] t x = ∑ i, seedAdjointNormalColumn i (fderiv ℝ (Z [] t : Space → F) x (axis i)) at he
    rw [he]
    exact sum_seedAdjointNormalColumn_eq (hSmooth t) x u
  · intro i l t
    have he : R (l.map axis) t = Z l t := by
      apply BoundedContinuousFunction.ext
      intro x
      rw [hRead]
      exact congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j y => hZ j t y) l).symm x
    change ‖(seedTransportPrincipal i).compLeftContinuousBounded Space (R (l.map axis) t)‖ ≤ _
    rw [he]
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg (seedTransportPrincipal i))
      (norm_nonneg (Z l t)))).mpr
    intro x
    exact ((seedTransportPrincipal i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((Z l t).norm_coe_le_norm x) (norm_nonneg _))
  · intro l t
    change ‖∑ i, B i (l.map axis) t‖ ≤ _
    refine (norm_sum_le (univ : Finset (Fin 3)) (fun i => B i (l.map axis) t)).trans ?_
    apply Finset.sum_le_sum
    intro i _
    have he : R (axis i::l.map axis) t = Z (i::l) t := by
      apply BoundedContinuousFunction.ext
      intro x
      rw [hRead]
      exact congrFun (soundSpatialJets_eq_orderedDerivative _ (fun j y => hZ j t y) (i::l)).symm x
    change ‖(seedAdjointNormalColumn i).compLeftContinuousBounded Space (R (axis i::l.map axis) t)‖ ≤ _
    rw [he]
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg (seedAdjointNormalColumn i))
      (norm_nonneg (Z (i::l) t)))).mpr
    intro x
    exact ((seedAdjointNormalColumn i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((Z (i::l) t).norm_coe_le_norm x) (norm_nonneg _))

end ChaplyginBlowup.Seed
