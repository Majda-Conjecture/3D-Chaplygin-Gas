import ChaplyginBlowup.WeightedSoundPhysicalWeakBalance
import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.VectorPotential

/-! The genuine flux columns and source operator for the weighted scalar and
momentum balances, in the same acoustic fibre as the original solution. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Newtonian

theorem soundPrincipal_axis_components (j : Fin 3) (c S : ℝ) (v W : Space) :
    soundPrincipal (axis j) (energyPairMap (c,v)) (energyPairMap (S,W)) =
      energyPairMap (c*W j-S*v j,(c*S) • axis j-v j • W) := by
  rw [soundPrincipal_apply]
  change acousticPrincipal (axis j) c v (energyPairMap (S,W)) = _
  rw [acousticPrincipal_apply]
  change -⟪v,axis j⟫ • energyPairMap (S,W)+c • energyPairMap (⟪axis j,W⟫,S • axis j) = _
  have hv : ⟪v,axis j⟫_ℝ = v j := inner_axis v j
  have hW : ⟪axis j,W⟫_ℝ = W j := (real_inner_comm W (axis j)).trans (inner_axis W j)
  rw [hv,hW]
  change -(v j) • energyPairMap (S,W)+c • energyPairMap (W j,S • axis j) = _
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  apply Prod.ext
  · change -(v j)*S+c*W j = c*W j-S*v j
    ring
  · change -(v j) • W+c • (S • axis j) = (c*S) • axis j-v j • W
    rw [smul_smul,neg_smul,sub_eq_add_neg,add_comm]

/-- One scalar and three momentum equations use the columns of this same
first-order coefficient. -/
def weightedSoundConservativeLower (g : Space) (Z : AcousticFibre)
    (dc : Space →L[ℝ] ℝ) (dv : Space →L[ℝ] Space) : AcousticFibre →L[ℝ] AcousticFibre :=
  let d := VectorPotential.coordinateTrace dv
  let S := WithLp.fstL 2 ℝ ℝ Space
  let W := WithLp.sndL 2 ℝ ℝ Space
  let Ls := (2*d) • S-(2:ℝ) • dc.comp W
  let Lv := d • W-dv.comp W
  energyPairMap.comp (Ls.prod Lv)-∑ j : Fin 3, g j • soundPrincipal (axis j) Z

/-- The lower coefficient contains the physical source of each weighted
balance, with the actual weight gradient applied to its own flux. -/
theorem weightedSoundConservativeLower_components
    (g : Space) (c S : ℝ) (v W : Space) (dc : Space →L[ℝ] ℝ) (dv : Space →L[ℝ] Space) :
    let V := c • W-S • v
    let A := fun i : Fin 3 => (c*S) • axis i-W i • v
    let d := VectorPotential.coordinateTrace dv
    let B := weightedSoundConservativeLower g (energyPairMap (c,v)) dc dv (energyPairMap (S,W))
    B.fst = 2*(d*S-dc W)-⟪g,V⟫ ∧
      ∀ i, B.snd i = -(dv W) i+d*W i-⟪g,A i⟫ := by
  intro V A d B
  have hBasis (y : Space) : ∑ j : Fin 3, y j • axis j = y := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
  have hInner (y : Space) : ⟪g,y⟫ = ∑ j : Fin 3, g j*y j := by
    calc
      ⟪g,y⟫ = ⟪g,∑ j : Fin 3, y j • axis j⟫ := by rw [hBasis]
      _ = _ := by
        rw [inner_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_smul_right,inner_axis,mul_comm]
  have hAngle (i j : Fin 3) : axis i j = axis j i := by
    rw [← inner_axis (axis i) j,← inner_axis (axis j) i,real_inner_comm]
  have hFlux (i j : Fin 3) : ((c*S) • axis j-v j • W : Space) i = A i j := by
    change (c*S)*axis j i-v j*W i = (c*S)*axis i j-W i*v j
    rw [hAngle j i,mul_comm (v j)]
  have hPair : B =
      energyPairMap (2*(d*S-dc W),d • W-dv W)-
        ∑ j : Fin 3, g j • energyPairMap (V j,((c*S) • axis j-v j • W)) := by
    unfold B weightedSoundConservativeLower
    simp only [sub_apply,sum_apply,smul_apply,soundPrincipal_axis_components,comp_apply,
      prod_apply,WithLp.fstL_apply,WithLp.sndL_apply]
    congr 1
    congr 1
    apply Prod.ext
    · change (2*d) • S-(2:ℝ) • dc W = 2*(d*S-dc W)
      simp only [smul_eq_mul]
      ring
    · rfl
  constructor
  · change (WithLp.fstL 2 ℝ ℝ Space) B = _
    rw [hPair,map_sub,map_sum,hInner]
    simp only [map_smul,smul_eq_mul,WithLp.fstL_apply]
    rfl
  · intro i
    let Pi : AcousticFibre →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (WithLp.sndL 2 ℝ ℝ Space)
    change Pi B = _
    rw [hPair,map_sub,map_sum,hInner]
    simp only [map_smul,smul_eq_mul,Pi,comp_apply,WithLp.sndL_apply]
    change d*W i-(dv W) i-(∑ j : Fin 3, g j*((c*S) • axis j-v j • W : Space) i) = _
    simp only [hFlux]
    ring

end ChaplyginBlowup.Acoustic
