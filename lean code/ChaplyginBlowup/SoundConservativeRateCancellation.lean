import ChaplyginBlowup.WeightedSoundConservativeCoefficients
import ChaplyginBlowup.SoundMeanEnergy

/-! The derivative of the actual flux coefficient and the conservative
lower term combine into the original symmetric linearized operator.
The fixed physical weight gradient contributes its own lower term. -/

noncomputable section

open ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 17000000 in
theorem weightedSoundConservativeLower_add_fluxDerivative_eq
    (g : Space) (Z U : AcousticFibre) (D : Space →L[ℝ] AcousticFibre) :
    let dc := (WithLp.fstL 2 ℝ ℝ Space).comp D
    let dv := (WithLp.sndL 2 ℝ ℝ Space).comp D
    weightedSoundConservativeLower g Z dc dv U+
      (∑ i : Fin 3, soundPrincipal (axis i) (D (axis i)) U) =
      linearSoundLowerFromSpatialDerivative D U-
        ∑ i : Fin 3, g i • soundPrincipal (axis i) Z U := by
  intro dc dv
  let S := U.fst
  let W := U.snd
  let d := VectorPotential.coordinateTrace dv
  let L (i : Fin 3) := soundPrincipal (axis i) U (D (axis i))
  let A (i : Fin 3) := soundPrincipal (axis i) (D (axis i)) U
  have hU : energyPairMap (S,W) = U := rfl
  have hD (i : Fin 3) : energyPairMap (dc (axis i),dv (axis i)) = D (axis i) := rfl
  have hDsum : ∑ i : Fin 3, (dv (axis i)) i = d := by
    simp only [d,VectorPotential.coordinateTrace,sum_apply,comp_apply,apply_apply]
    rfl
  have hW : (∑ i : Fin 3, W i • axis i) = W := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr W
  have hcSum : (∑ i : Fin 3, dc (axis i)*W i) = dc W := by
    calc
      _ = dc (∑ i : Fin 3, W i • axis i) := by
        rw [map_sum]
        simp only [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [hW]
  have hvSum : (∑ i : Fin 3, W i • dv (axis i)) = dv W := by
    calc
      _ = dv (∑ i : Fin 3, W i • axis i) := by rw [map_sum]; simp only [map_smul]
      _ = _ := by rw [hW]
  have hTerm (i : Fin 3) :
      L i-A i = energyPairMap
        (2*((dv (axis i)) i*S-dc (axis i)*W i),
          ((dv (axis i)) i) • W-W i • dv (axis i)) := by
    dsimp only [L,A]
    rw [← hU,← hD i,soundPrincipal_axis_components,soundPrincipal_axis_components,← map_sub]
    congr 1
    apply Prod.ext
    · change S*(dv (axis i)) i-dc (axis i)*W i-
        (dc (axis i)*W i-S*(dv (axis i)) i) = _
      ring
    · change (S*dc (axis i)) • axis i-W i • dv (axis i)-
        ((dc (axis i)*S) • axis i-(dv (axis i)) i • W) = _
      rw [mul_comm S]
      abel
  have hSum : (∑ i : Fin 3, (L i-A i)) =
      energyPairMap (2*(d*S-dc W),d • W-dv W) := by
    simp only [hTerm,← map_sum]
    congr 1
    apply Prod.ext
    · simp only [Prod.fst_sum,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,hDsum,hcSum]
    · simp only [Prod.snd_sum,Finset.sum_sub_distrib,← Finset.sum_smul,hDsum,hvSum]
  have hC : weightedSoundConservativeLower g Z dc dv U =
      energyPairMap (2*(d*S-dc W),d • W-dv W)-
        ∑ i : Fin 3, g i • soundPrincipal (axis i) Z U := by
    simp only [weightedSoundConservativeLower,sub_apply,sum_apply,smul_apply,comp_apply,
      prod_apply,WithLp.fstL_apply,WithLp.sndL_apply]
    congr 1
    congr 1
    apply Prod.ext
    · change (2*d) • S-(2:ℝ) • dc W = 2*(d*S-dc W)
      simp only [smul_eq_mul]
      ring
    · rfl
  have hL : linearSoundLowerFromSpatialDerivative D U = ∑ i : Fin 3, L i := by
    simp only [linearSoundLowerFromSpatialDerivative,L,sum_apply,comp_apply,apply_apply,flip_apply]
  rw [hC,hL,← hSum,Finset.sum_sub_distrib]
  change (∑ i : Fin 3, L i)-(∑ i : Fin 3, A i)-_+(∑ i : Fin 3, A i) = _
  abel

end ChaplyginBlowup.Acoustic
