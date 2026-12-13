import ChaplyginBlowup.OuterReferenceEuler
import Mathlib.Analysis.ODE.Gronwall

/-! At a fixed center the antisymmetric part of the velocity derivative
obeys a homogeneous equation. The Hessian of the sound speed and the
quadratic first sound derivatives cancel in the alternating difference. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Newtonian

private theorem soundPrincipal_velocity_entry (i k : Fin 3) (a b : AcousticFibre) :
    (soundPrincipal (axis i) a b).snd k =
      -(a.snd i)*b.snd k + (a.fst*b.fst)*(axis i k) := by
  rw [soundPrincipal_apply,acousticPrincipal_apply,inner_axis]
  change (-(a.snd i) • b.snd+a.fst • (b.fst • axis i)) k = _
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,mul_assoc]

private theorem soundPhysicalRHS_singleton_velocity (H : List (Fin 3) → AcousticFibre)
    (hCenter : (H []).snd = 0) (j k : Fin 3) :
    (soundPhysicalRHS [j] H).snd k =
      (1+(H []).fst)*(H [j,k]).fst+(H [j]).fst*(H [k]).fst-
        ∑ i : Fin 3, (H [j]).snd i*(H [i]).snd k := by
  let L := (EuclideanSpace.proj k).comp (WithLp.sndL 2 ℝ ℝ Space)
  change L (∑ i : Fin 3, soundPhysicalDirection i [j] H) = _
  rw [map_sum]
  have hTerm (i : Fin 3) : L (soundPhysicalDirection i [j] H) =
      ((1+(H []).fst)*(H [j,i]).fst+(H [j]).fst*(H [i]).fst)*(axis i k)-
      (H [j]).snd i*(H [i]).snd k := by
    rw [soundPhysicalDirection,show commutatorPartitions [j] = [([j],[])] from rfl]
    change L (soundPrincipal (axis i) (soundRest+H []) (H [j,i])+
      (soundPrincipal (axis i) (0+H [j]) (H [i])+0)) = _
    rw [zero_add,add_zero,L.map_add]
    change (soundPrincipal (axis i) (soundRest+H []) (H [j,i])).snd k+
      (soundPrincipal (axis i) (H [j]) (H [i])).snd k = _
    rw [soundPrincipal_velocity_entry,soundPrincipal_velocity_entry]
    change -((0:Space)+(H []).snd) i*(H [j,i]).snd k+
      ((1+(H []).fst)*(H [j,i]).fst)*(axis i k)+_ = _
    rw [hCenter,zero_add,PiLp.zero_apply]
    ring
  simp_rw [hTerm]
  rw [Finset.sum_sub_distrib]
  congr 1
  simp [axis,PiLp.single_apply,mul_ite]

abbrev OuterVelocityMatrix := Fin 3 → Fin 3 → ℝ

def outerSkewRate (A W : OuterVelocityMatrix) (j k : Fin 3) : ℝ :=
  -(∑ i : Fin 3, (A j i*W i k+A k i*W j i))

/-- Components of the vorticity two-form are exactly the antisymmetric
first spatial derivatives. At a fixed center the time equation is linear
in this same two-form. -/
theorem soundPhysicalRHS_central_skew (H : List (Fin 3) → AcousticFibre)
    (hCenter : (H []).snd = 0) (hHess : ∀ j k : Fin 3, (H [j,k]).fst = (H [k,j]).fst)
    (j k : Fin 3) :
    let A (i r : Fin 3) := (H [i]).snd r
    (soundPhysicalRHS [j] H).snd k-(soundPhysicalRHS [k] H).snd j =
      outerSkewRate A (fun i r => A i r-A r i) j k := by
  intro A
  rw [soundPhysicalRHS_singleton_velocity H hCenter,soundPhysicalRHS_singleton_velocity H hCenter,hHess j k]
  have h : (∑ i : Fin 3, A j i*A i k)-(∑ i : Fin 3, A k i*A i j) =
      ∑ i : Fin 3, (A j i*(A i k-A k i)+A k i*(A j i-A i j)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  dsimp only [outerSkewRate]
  rw [← h]
  dsimp only [A]
  ring

theorem norm_outerSkewRate_le (A W : OuterVelocityMatrix) :
    ‖outerSkewRate A W‖ ≤ (6*‖A‖)*‖W‖ := by
  have hN (V : OuterVelocityMatrix) (i j : Fin 3) : ‖V i j‖ ≤ ‖V‖ :=
    (norm_le_pi_norm (V i) j).trans (norm_le_pi_norm V i)
  have hn : 0 ≤ (6*‖A‖)*‖W‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hn).2 fun j => (pi_norm_le_iff_of_nonneg hn).2 fun k => ?_
  simp only [outerSkewRate,norm_neg]
  refine (norm_sum_le (Finset.univ : Finset (Fin 3)) (fun i => A j i*W i k+A k i*W j i)).trans (calc
    _ ≤ ∑ _i : Fin 3, (‖A‖*‖W‖+‖A‖*‖W‖) := Finset.sum_le_sum fun i _ => by
      apply (norm_add_le ..).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul (hN A j i) (hN W i k) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (hN A k i) (hN W j i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring)

end ChaplyginBlowup.Acoustic
