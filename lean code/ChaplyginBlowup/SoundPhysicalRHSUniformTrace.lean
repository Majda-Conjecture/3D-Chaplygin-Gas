import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.TimeSobolevTrace

/-! The uniform time derivative of the acoustic state has a continuous
closed-time representative. The representative is the finite Leibniz
polynomial of the same Cartesian paths. -/

noncomputable section

open Set ContinuousLinearMap
open scoped BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Mᵇ" => (Space →ᵇ (AcousticFibre →L[ℝ] AcousticFibre))

private def applyUniformCoefficient (u : Mᵇ × Cᵇ) : Cᵇ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => u.1 x (u.2 x))
    (u.1.continuous.clm_apply u.2.continuous) (‖u.1‖*‖u.2‖)
    (fun x => ((u.1 x).le_opNorm _).trans (mul_le_mul (u.1.norm_coe_le_norm x)
      (u.2.norm_coe_le_norm x) (norm_nonneg (u.2 x)) (norm_nonneg u.1)))

private theorem applyUniformCoefficient_continuous : Continuous applyUniformCoefficient := by
  have h : IsBoundedBilinearMap ℝ applyUniformCoefficient := by
    refine ⟨?_,?_,?_,?_,⟨1,zero_lt_one,?_⟩⟩
    · intro A B u
      ext x
      rfl
    · intro a A u
      ext x
      rfl
    · intro A u v
      ext x
      exact (A x).map_add (u x) (v x)
    · intro a A u
      ext x
      exact (A x).map_smul a (u x)
    · intro A u
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg u))).2
        (fun x => ((A x).le_opNorm (u x)).trans (mul_le_mul (A.norm_coe_le_norm x)
          (u.norm_coe_le_norm x) (norm_nonneg (u x)) (norm_nonneg A)))
  exact h.continuous

set_option maxHeartbeats 6800000 in
theorem exists_soundPhysicalRHS_uniformTrace {T : ℝ}
    (Z : List (Fin 3) → Trace T Cᵇ) (l : List (Fin 3)) :
    ∃ D : Trace T Cᵇ, ∀ (t : Icc (0:ℝ) T) (x : Space),
      D t x = soundPhysicalRHS l (fun j => Z j t x) := by
  let I := Icc (0:ℝ) T
  let P (i : Fin 3) (j k : List (Fin 3)) (t : I) :=
    applyUniformCoefficient (((soundPrincipal (axis i)).compLeftContinuousBounded Space)
      (BoundedContinuousFunction.const Space (if j=[] then soundRest else 0)+Z j t),Z (k++[i]) t)
  have hP (i : Fin 3) (j k : List (Fin 3)) : Continuous (P i j k) := by
    let C := (soundPrincipal (axis i)).compLeftContinuousBounded Space
    let a := BoundedContinuousFunction.const Space (if j=[] then soundRest else 0)
    have hCoeff : Continuous (fun t : I => C (a+Z j t)) :=
      C.continuous.comp ((Z j).continuous.const_add a)
    exact applyUniformCoefficient_continuous.comp (hCoeff.prodMk (Z (k++[i])).continuous)
  have hWord (i : Fin 3) (L : List (List (Fin 3) × List (Fin 3))) :
      Continuous (fun t : I => (L.map fun p => P i p.1 p.2 t).sum) := by
    induction L with
    | nil => simpa only [List.map_nil,List.sum_nil] using (continuous_const : Continuous (fun _ : I => (0:Cᵇ)))
    | cons p L ih =>
      simp only [List.map_cons,List.sum_cons]
      change Continuous (P i p.1 p.2 + fun t : I => (L.map fun q => P i q.1 q.2 t).sum)
      exact (hP i p.1 p.2).add ih
  let F (t : I) := ∑ i : Fin 3, (P i [] l t+((commutatorPartitions l).map fun p => P i p.1 p.2 t).sum)
  refine ⟨⟨F,continuous_finsetSum _ fun i _ =>
    (hP i [] l).add (hWord i (commutatorPartitions l))⟩,?_⟩
  intro t x
  let S : Cᵇ →L[ℝ] AcousticFibre := BoundedContinuousFunction.evalCLM ℝ x
  have hAt (i : Fin 3) (j k : List (Fin 3)) : S (P i j k t) =
      soundJetProduct i j k (fun w => Z w t x) := rfl
  have hSum (i : Fin 3) (L : List (List (Fin 3) × List (Fin 3))) :
      S ((L.map fun p => P i p.1 p.2 t).sum) =
        (L.map fun p => soundJetProduct i p.1 p.2 (fun w => Z w t x)).sum := by
    induction L with
    | nil => simp only [List.map_nil,List.sum_nil,map_zero]
    | cons p L ih => simp only [List.map_cons,List.sum_cons,map_add,hAt,ih]
  change S (F t) = _
  simp only [F,map_sum,map_add,hAt,hSum,soundPhysicalRHS,soundPhysicalDirection]

end ChaplyginBlowup.Acoustic
