import ChaplyginBlowup.SeedNormalTransportCoefficients
import ChaplyginBlowup.SeedGevreySpatialLinear

/-! The forcing in the equation for m minus its constant initial value
is a fixed linear combination of true first derivatives of the base. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

def seedNormalForcingMap (m₀ : Space) (i : Fin 3) : AcousticFibre →L[ℝ] AcousticFibre :=
  (ContinuousLinearMap.apply ℝ AcousticFibre (seedVectorStateEmbedding m₀)).comp
    (seedAdjointNormalColumn i)

set_option maxHeartbeats 7500000 in
theorem seedNormalForcing_spatialGevrey {f : Space → AcousticFibre} (hf : ContDiff ℝ ∞ f)
    (m₀ : Space) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hG : SpatialGevreyL2 f C R) :
    SpatialGevreyL2
      (fun x => seedVectorStateEmbedding (-(velocityJacobian (fun z => (f z.2).snd) (0,x)).adjoint m₀))
      ((∑ i : Fin 3, ‖seedNormalForcingMap m₀ i‖)*(4*R*C)) (4*R) := by
  let L := seedNormalForcingMap m₀
  let W (i : Fin 3) := L i ∘ directional (axis i) f
  have hWS (i : Fin 3) : ContDiff ℝ ∞ (W i) := (L i).contDiff.comp
    (contDiffOn_univ.mp (directional_contDiffOn isOpen_univ (axis i) hf.contDiffOn))
  have hW (i : Fin 3) : SpatialGevreyL2 (W i) (‖L i‖*(4*R*C)) (4*R) :=
    (hG.directional hf hC hR i).postcomp
      (contDiffOn_univ.mp (directional_contDiffOn isOpen_univ (axis i) hf.contDiffOn)) (L i)
  have hRep : (fun x => seedVectorStateEmbedding
      (-(velocityJacobian (fun z => (f z.2).snd) (0,x)).adjoint m₀)) = fun x => ∑ i, W i x := by
    funext x
    have he := sum_seedAdjointNormalColumn_eq hf x (seedVectorStateEmbedding m₀)
    rw [_root_.sum_apply] at he
    exact he.symm
  rw [hRep]
  have h := SpatialGevreyL2.finset_sum (univ : Finset (Fin 3)) (fun i _ => hWS i) (fun i _ => hW i)
  rw [← sum_mul] at h
  exact h

end ChaplyginBlowup.Seed
