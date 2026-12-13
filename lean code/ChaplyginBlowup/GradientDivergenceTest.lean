import ChaplyginBlowup.WeakGradient
import ChaplyginBlowup.AcousticSources
import ChaplyginBlowup.AcousticGlobalFluxLimit
import ChaplyginBlowup.AcousticOrderedEquations
import ChaplyginBlowup.NewtonianPoisson

/-! Test an actual homogeneous potential with the divergence of a compact
vector field, first in space and then on a physical time slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal ENNReal

namespace ChaplyginBlowup.Helmholtz

open Acoustic Newtonian

set_option maxHeartbeats 7300000 in
theorem weak_gradient_divergence_of_contDiffOne {u : Potential} {q : Fields (volume : Measure Space)}
    (hU : (u,q) ∈ homogeneousSpace (volume : Measure Space))
    {W : Space → Space} (hW : ContDiff ℝ 1 W) (hK : HasCompactSupport W) :
    (∫ x, ⟪q x,W x⟫) = -∫ x, u x * divergence W x := by
  let φ (i : Fin 3) (x : Space) := W x i
  have hφ (i : Fin 3) : ContDiff ℝ 1 (φ i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hW
  have hφK (i : Fin 3) : HasCompactSupport (φ i) := hK.comp_left (g := fun z : Space => z i) rfl
  let A (i : Fin 3) (x : Space) := u x * fderiv ℝ (φ i : Space → ℝ) x (axis i)
  let C (i : Fin 3) (x : Space) := ⟪q x,axis i⟫ * φ i x
  have hUloc : LocallyIntegrable (u : Space → ℝ) (volume : Measure Space) :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  have hQ (i : Fin 3) : LocallyIntegrable (fun x => ⟪q x,axis i⟫) (volume : Measure Space) := by
    have h := (Lp.memLp q).inner_const (𝕜 := ℝ) (axis i)
    exact h.locallyIntegrable (by norm_num)
  have hA (i : Fin 3) : Integrable (A i) volume := by
    have hd : Continuous (fun x => fderiv ℝ (φ i : Space → ℝ) x (axis i)) :=
      ((hφ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    simpa only [A,smul_eq_mul] using hUloc.integrable_smul_right_of_hasCompactSupport
      hd ((hφK i).fderiv_apply ℝ (axis i))
  have hC (i : Fin 3) : Integrable (C i) volume := by
    simpa only [C,smul_eq_mul] using (hQ i).integrable_smul_right_of_hasCompactSupport
      (hφ i).continuous (hφK i)
  have hEq (i : Fin 3) : (∫ x, C i x) = -(∫ x, A i x) := by
    have hd := weak_gradient_of_contDiffOne (μ := volume) (k := 1) (by simp) hU (hφ i) (hφK i) (axis i)
    linarith only [hd]
  have hDiv (x : Space) : u x * divergence W x = ∑ i : Fin 3, A i x := by
    unfold divergence
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : fderiv ℝ (φ i : Space → ℝ) x =
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ W x) :=
      (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt).comp x
        ((hW.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    simp only [A,hi,comp_apply]
    rfl
  have hPair (x : Space) : ⟪q x,W x⟫ = ∑ i : Fin 3, C i x := by
    have hRep : ∑ i : Fin 3, W x i • axis i = W x := by
      simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (W x)
    nth_rw 1 [← hRep]
    simp only [inner_sum,real_inner_smul_right,C]
    apply Finset.sum_congr rfl
    intro i _
    change W x i*⟪q x,axis i⟫ = ⟪q x,axis i⟫*W x i
    exact mul_comm ..
  simp_rw [hPair,hDiv,integral_finsetSum _ (fun i _ => hC i),integral_finsetSum _ (fun i _ => hA i),hEq]
  rw [Finset.sum_neg_distrib]

theorem weak_gradient_divergence {u : Potential} {q : Fields (volume : Measure Space)}
    (hU : (u,q) ∈ homogeneousSpace (volume : Measure Space))
    {W : Space → Space} (hW : ContDiff ℝ ∞ W) (hK : HasCompactSupport W) :
    (∫ x, ⟪q x,W x⟫) = -∫ x, u x * divergence W x :=
  weak_gradient_divergence_of_contDiffOne hU (hW.of_le (by simp)) hK

end ChaplyginBlowup.Helmholtz

namespace ChaplyginBlowup.Acoustic

open Helmholtz

private theorem compact_vector_slice {W : SpaceTime → Space} (hK : HasCompactSupport W) (t : ℝ) :
    HasCompactSupport (fun x => W (t,x)) := by
  apply hK.comp_isClosedEmbedding (g := fun x : Space => (t,x))
  refine ⟨isEmbedding_prodMkRight t,?_⟩
  have he : range (fun x : Space => (t,x)) = ({t} ×ˢ (univ : Set Space)) := by simp [Set.singleton_prod]
  rw [he]
  exact isClosed_singleton.prod isClosed_univ

set_option maxHeartbeats 5000000 in
theorem Variables.Sobolev.test_divergence_of_contDiffOne {τ : Measure ℝ} [SFinite τ]
    {U : Variables ℝ} (hU : U.Sobolev τ)
    {W : SpaceTime → Space} (hW : ContDiff ℝ 1 W) (hK : HasCompactSupport W)
    (hA : Integrable (fun z => U.potential z * spatialDivergence W z) (τ.prod volume))
    (hB : Integrable (fun z => ⟪U.q z,W z⟫) (τ.prod volume)) :
    (∫ z, ⟪U.q z,W z⟫ ∂τ.prod volume) =
      -∫ z, U.potential z * spatialDivergence W z ∂τ.prod volume := by
  rw [integral_prod _ hA,integral_prod _ hB,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hU.slices] with t ht
  obtain ⟨g,hq,hu⟩ := ht
  have hC : ContDiff ℝ 1 (fun x => W (t,x)) := hW.comp (contDiff_const.prodMk contDiff_id)
  have hS := weak_gradient_divergence_of_contDiffOne (potentialOf_mem g) hC (compact_vector_slice hK t)
  have hQ : (∫ x, ⟪U.q (t,x),W (t,x)⟫) = ∫ x, ⟪g.val x,W (t,x)⟫ := by
    apply integral_congr_ae
    filter_upwards [hq] with x hx
    rw [hx]
  have hP : (∫ x, U.potential (t,x) * spatialDivergence W (t,x)) =
      ∫ x, potentialOf g x * divergence (fun y => W (t,y)) x := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]
    rfl
  exact hQ.trans (hS.trans (congrArg Neg.neg hP.symm))

theorem Variables.Sobolev.test_divergence {τ : Measure ℝ} [SFinite τ]
    {U : Variables ℝ} (hU : U.Sobolev τ)
    {W : SpaceTime → Space} (hW : ContDiff ℝ ∞ W) (hK : HasCompactSupport W)
    (hA : Integrable (fun z => U.potential z * spatialDivergence W z) (τ.prod volume))
    (hB : Integrable (fun z => ⟪U.q z,W z⟫) (τ.prod volume)) :
    (∫ z, ⟪U.q z,W z⟫ ∂τ.prod volume) =
      -∫ z, U.potential z * spatialDivergence W z ∂τ.prod volume :=
  hU.test_divergence_of_contDiffOne (hW.of_le (by simp)) hK hA hB

end ChaplyginBlowup.Acoustic
