import ChaplyginBlowup.OrderedWordCommutatorIdentity
import ChaplyginBlowup.OrderedWordJetWithin
import ChaplyginBlowup.DerivativeWeight

/-! A pointwise Fréchet bound gives the actual Euclidean array bound,
with the number and lengths of coordinate directions in the radius. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup

open DerivativeWeight

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 8000000 in
theorem norm_orderedWordJet_le_of_iteratedFDerivWithin {O : Set D} (hO : IsOpen O)
    {x : D} (hx : x ∈ O) (d : ι → D) {L : ℝ} (hL : 0 ≤ L) (hd : ∀ i, ‖d i‖ ≤ L)
    (u : D → E) (hu : ContDiffOn ℝ ∞ u O) (m : ℕ) :
    ‖orderedWordJet d u x m‖ ≤
      ‖iteratedFDerivWithin ℝ m u O x‖*(Real.sqrt (Fintype.card ι)*L)^m := by
  let F := iteratedFDerivWithin ℝ m u O x
  let N := ‖F‖*L^m
  have hWord (w : Fin m → ι) : ‖orderedWordJet d u x m w‖ ≤ N := by
    change ‖orderedDerivative (List.ofFn (d ∘ w)) u x‖ ≤ N
    rw [← iteratedFDerivWithin_apply_orderedWord hO hu m (d ∘ w) hx]
    change ‖F (d ∘ w)‖ ≤ ‖F‖*L^m
    exact (F.le_opNorm (d ∘ w)).trans (mul_le_mul_of_nonneg_left
      ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hd (w i))).trans_eq
        (by simp)) (norm_nonneg _))
  change ‖orderedWordJet d u x m‖ ≤ ‖F‖*(Real.sqrt (Fintype.card ι)*L)^m
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _w : Fin m → ι, N^2 :=
      Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hWord w) 2
    _ = (Fintype.card ι : ℝ)^m * N^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    _ = _ := by
      have hSqrt : ((Real.sqrt (Fintype.card ι))^m)^2 = (Fintype.card ι:ℝ)^m := by
        rw [← pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
      dsimp only [N]
      simp only [mul_pow,hSqrt]
      ring

theorem norm_orderedWordJet_le_weight_of_iteratedFDerivWithin {O : Set D} (hO : IsOpen O)
    {x : D} (hx : x ∈ O) (d : ι → D) {L : ℝ} (hL : 0 ≤ L) (hd : ∀ i, ‖d i‖ ≤ L)
    (u : D → E) (hu : ContDiffOn ℝ ∞ u O) {A R C : ℝ} (m : ℕ)
    (hF : ‖iteratedFDerivWithin ℝ m u O x‖ ≤ C*weight m A R) :
    ‖orderedWordJet d u x m‖ ≤ C*weight m A (R*(Real.sqrt (Fintype.card ι)*L)) := by
  refine (norm_orderedWordJet_le_of_iteratedFDerivWithin hO hx d hL hd u hu m).trans ?_
  refine (mul_le_mul_of_nonneg_right hF (by positivity)).trans_eq ?_
  simp only [weight,mul_pow]
  ring

end ChaplyginBlowup
