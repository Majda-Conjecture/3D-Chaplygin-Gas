import ChaplyginBlowup.WeightedSoundConservativeCoefficients

/-! The four coordinates of the acoustic fibre are the scalar balance and
the three original momentum balances. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

def soundFibreCoordinate : Option (Fin 3) → AcousticFibre →L[ℝ] ℝ
  | none => WithLp.fstL 2 ℝ ℝ Space
  | some i => (EuclideanSpace.proj i).comp (WithLp.sndL 2 ℝ ℝ Space)

def soundFibreCoordinateInsert : Option (Fin 3) → ℝ →L[ℝ] AcousticFibre
  | none => energyPairMap.comp (inl ℝ ℝ Space)
  | some i => energyPairMap.comp ((inr ℝ ℝ Space).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)))

theorem sum_soundFibreCoordinateInsert (U : AcousticFibre) :
    (∑ i, soundFibreCoordinateInsert i (soundFibreCoordinate i U)) = U := by
  rw [Fintype.sum_option]
  change energyPairMap (U.fst,0)+(∑ i : Fin 3, energyPairMap (0,U.snd i • axis i)) = U
  let v : Space := U.snd
  have hV : (∑ i : Fin 3, v i • axis i) = v := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  rw [← map_sum,← map_add]
  have he : (U.fst, (0:Space))+(∑ i : Fin 3, ((0:ℝ), v i • axis i)) = (U.fst,U.snd) := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_sum,Finset.sum_const_zero,add_zero]
    · change (0:Space)+(∑ i : Fin 3, ((0:ℝ),v i • axis i)).snd = U.snd
      rw [zero_add,Prod.snd_sum,hV]
  change energyPairMap ((U.fst,(0:Space))+(∑ i : Fin 3, ((0:ℝ),v i • axis i))) = U
  rw [he]
  rfl

/-- A physical row of the common weighted flux, expressed via its three actual columns. -/
def weightedSoundConservativeFluxRow (i : Option (Fin 3)) (Z U : AcousticFibre) : Space :=
  ∑ j : Fin 3, soundFibreCoordinate i (soundPrincipal (axis j) Z U) • axis j

theorem weightedSoundConservativeFluxRow_components (c S : ℝ) (v W : Space) :
    let Z := energyPairMap (c,v)
    let U := energyPairMap (S,W)
    weightedSoundConservativeFluxRow none Z U = c • W-S • v ∧
      ∀ i, weightedSoundConservativeFluxRow (some i) Z U = (c*S) • axis i-W i • v := by
  intro Z U
  have hBasis (y : Space) : ∑ j : Fin 3, y j • axis j = y := by
    simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
  have hAngle (i j : Fin 3) : axis i j = axis j i := by
    rw [← Newtonian.inner_axis (axis i) j,← Newtonian.inner_axis (axis j) i,real_inner_comm]
  constructor
  · unfold weightedSoundConservativeFluxRow
    rw [← hBasis (c • W-S • v)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show soundPrincipal (axis j) Z U = _ from soundPrincipal_axis_components j c S v W]
    rfl
  · intro i
    unfold weightedSoundConservativeFluxRow
    rw [← hBasis ((c*S) • axis i-W i • v)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show soundPrincipal (axis j) Z U = _ from soundPrincipal_axis_components j c S v W]
    congr 1
    change (c*S)*axis j i-v j*W i = (c*S)*axis i j-W i*v j
    rw [hAngle j i,mul_comm (v j)]

end ChaplyginBlowup.Acoustic
