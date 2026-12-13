import ChaplyginBlowup.OrderedWordJetFDerivBound

/-! A finite coordinate expansion converts the original ordered-word bound
to the Fréchet operator bound with a dimension-dependent radius factor. -/

noncomputable section

open Set Finset
open scoped ContDiff
namespace ChaplyginBlowup

open DerivativeWeight

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 9700000 in
theorem norm_iteratedFDerivWithin_le_of_orderedWordJet {O : Set D} (hO : IsOpen O)
    {x : D} (hx : x ∈ O) (d : ι → D) (c : ι → D → ℝ)
    (hCoord : ∀ v, (∑ i, c i v • d i) = v) (hc : ∀ i v, ‖c i v‖ ≤ ‖v‖)
    (u : D → E) (hu : ContDiffOn ℝ ∞ u O) (m : ℕ) :
    ‖iteratedFDerivWithin ℝ m u O x‖ ≤ ‖orderedWordJet d u x m‖*(Fintype.card ι:ℝ)^m := by
  let M := iteratedFDerivWithin ℝ m u O x
  let J := orderedWordJet d u x m
  change ‖M‖ ≤ ‖J‖*(Fintype.card ι:ℝ)^m
  apply M.opNorm_le_bound (by positivity)
  intro v
  have hExpand : M v = ∑ w : Fin m → ι, (∏ k, c (w k) (v k)) • M (d ∘ w) := by
    calc
      _ = M (fun k => ∑ i, c i (v k) • d i) := by rw [show (fun k => ∑ i, c i (v k) • d i) = v from
        funext fun k => hCoord (v k)]
      _ = ∑ w : Fin m → ι, M (fun k => c (w k) (v k) • d (w k)) :=
        M.toMultilinearMap.map_sum (fun k i => c i (v k) • d i)
      _ = _ := by
        apply sum_congr rfl
        intro w _
        exact M.map_smul_univ _ _
  rw [hExpand]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _w : Fin m → ι, (∏ k, ‖v k‖)*‖J‖ := by
      apply sum_le_sum
      intro w _
      have hJ : M (d ∘ w) = J w := iteratedFDerivWithin_apply_orderedWord hO hu m (d ∘ w) hx
      have hC : ‖∏ k, c (w k) (v k)‖ ≤ ∏ k, ‖v k‖ := by
        rw [norm_prod]
        exact prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => hc (w k) (v k))
      rw [norm_smul,hJ]
      exact mul_le_mul hC (PiLp.norm_apply_le J w) (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      ring

theorem norm_iteratedFDerivWithin_le_weight_of_orderedWordJet {O : Set D} (hO : IsOpen O)
    {x : D} (hx : x ∈ O) (d : ι → D) (c : ι → D → ℝ)
    (hCoord : ∀ v, (∑ i, c i v • d i) = v) (hc : ∀ i v, ‖c i v‖ ≤ ‖v‖)
    (u : D → E) (hu : ContDiffOn ℝ ∞ u O) {A R C : ℝ} (m : ℕ)
    (hJet : ‖orderedWordJet d u x m‖ ≤ C*weight m A R) :
    ‖iteratedFDerivWithin ℝ m u O x‖ ≤ C*weight m A (R*Fintype.card ι) := by
  refine (norm_iteratedFDerivWithin_le_of_orderedWordJet hO hx d c hCoord hc u hu m).trans ?_
  refine (mul_le_mul_of_nonneg_right hJet (by positivity)).trans_eq ?_
  simp only [weight,mul_pow]
  ring

end ChaplyginBlowup
