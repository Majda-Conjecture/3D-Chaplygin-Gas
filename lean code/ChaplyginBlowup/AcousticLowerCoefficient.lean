import ChaplyginBlowup.AcousticSymmetricCoefficient
import ChaplyginBlowup.AcousticCoupledStrong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! The zeroth-order coefficients of the canonical equations for (c²ϱ, ∇ψ). -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

/-- The canonical scalar equation contains the background derivative
`2 Dc / c − div v`. The off-shell forcing, when present, is separate. -/
def acousticScalarDrift (c : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) : ℝ :=
  2 * materialDerivative v c z / c z - spatialDivergence v z

def acousticLower (d : ℝ) (k : Space) (A : Space →L[ℝ] Space) : AcousticFibre →L[ℝ] AcousticFibre :=
  let s := WithLp.fstL 2 ℝ ℝ Space
  let q := WithLp.sndL 2 ℝ ℝ Space
  energyPairMap.comp ((d • s - (innerSL ℝ k).comp q).prod
    (((ContinuousLinearMap.id ℝ ℝ).smulRight k).comp s - A.adjoint.comp q))

theorem acousticLower_apply (d : ℝ) (k : Space) (A : Space →L[ℝ] Space) (U : AcousticFibre) :
    acousticLower d k A U = energyPairMap (d * U.fst - ⟪k,U.snd⟫, U.fst • k - A.adjoint U.snd) :=
  rfl

theorem acousticLower_inner (d : ℝ) (k : Space) (A : Space →L[ℝ] Space) (U : AcousticFibre) :
    ⟪U,acousticLower d k A U⟫ = d * (U.fst)^2 - ⟪A U.snd,U.snd⟫ := by
  rw [acousticLower_apply,WithLp.prod_inner_apply]
  simp only [Real.inner_apply]
  change U.fst * (d * U.fst - ⟪k,U.snd⟫) + ⟪U.snd,U.fst • k - A.adjoint U.snd⟫ = _
  rw [inner_sub_right,real_inner_smul_right,adjoint_inner_right,real_inner_comm U.snd k]
  ring

theorem acousticPrincipal_sub (e : Space) (c c' : ℝ) (v v' : Space) :
    acousticPrincipal e c v - acousticPrincipal e c' v' = acousticPrincipal e (c-c') (v-v') := by
  simp only [acousticPrincipal,inner_sub_left]
  module


end ChaplyginBlowup.Acoustic
