import ChaplyginBlowup.OrderedDerivativeSums

/-! The inverse of a positive smooth coefficient can be differentiated
using only lower derivatives of the same inverse. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem orderedDerivative_smul_eq_partitionSum (l : List X) {f : X → ℝ} {g : X → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X) :
    orderedDerivative l (fun y => f y • g y) x = ((derivativePartitions l).map fun p =>
      orderedDerivative p.1 f x • orderedDerivative p.2 g x).sum := by
  let M := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
  have hM : ContDiffOn ℝ ∞ (M ∘ f) (univ : Set X) := (M.contDiff.comp hf).contDiffOn
  have h := orderedDerivative_clm_apply isOpen_univ l hM hg.contDiffOn (mem_univ x)
  refine h.trans ?_
  change ((derivativePartitions l).map (fun p =>
    orderedDerivative p.1 (M ∘ f) x (orderedDerivative p.2 g x))).sum = _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [orderedDerivative_map isOpen_univ _ M hf.contDiffOn (mem_univ x)]
  rfl

private theorem orderedDerivative_const_cons (d : X) (l : List X) (r : ℝ) :
    orderedDerivative (d::l) (fun _ : X => r) = 0 := by
  induction l generalizing d with
  | nil => funext x; simp [orderedDerivative,directional]
  | cons e l ih =>
    rw [orderedDerivative,ih e]
    funext x
    simp [directional]

theorem orderedDerivative_inv_eq_lowerSum (l : List X) (hl : l ≠ [])
    {c : X → ℝ} (hc : ContDiff ℝ ∞ c) (hPos : ∀ x, c x ≠ 0) (x : X) :
    orderedDerivative l (fun y => (c y)⁻¹) x = -(c x)⁻¹*
      ((commutatorPartitions l).map fun p =>
        orderedDerivative p.1 c x*orderedDerivative p.2 (fun y => (c y)⁻¹) x).sum := by
  let u (y : X) := (c y)⁻¹
  have hu : ContDiff ℝ ∞ u := hc.inv hPos
  have h := orderedDerivative_smul_eq_partitionSum l hc hu x
  have hC : (fun y => c y • u y) = fun _ => (1:ℝ) :=
    funext fun y => mul_inv_cancel₀ (hPos y)
  have hZero : orderedDerivative l (fun _ : X => (1:ℝ)) = 0 := by
    cases l with
    | nil => exact (hl rfl).elim
    | cons d l => exact orderedDerivative_const_cons d l 1
  have hSplit := sum_derivativePartitions_principalTerm l
    (fun i j => orderedDerivative i c x • orderedDerivative j u x)
  rw [hC,hZero,Pi.zero_apply,hSplit] at h
  simp only [orderedDerivative,smul_eq_mul] at h
  have hMain := eq_neg_of_add_eq_zero_left h.symm
  calc
    orderedDerivative l u x = (c x)⁻¹*(c x*orderedDerivative l u x) := by
      rw [← mul_assoc,inv_mul_cancel₀ (hPos x),one_mul]
    _ = _ := by rw [hMain,neg_mul,mul_neg]

end ChaplyginBlowup
