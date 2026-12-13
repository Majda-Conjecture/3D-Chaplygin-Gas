import ChaplyginBlowup.CompleteFlowWeightedJets
import ChaplyginBlowup.WeightedFlowAbsorption
import ChaplyginBlowup.FlowPartitionTimeNorm

/-! Apply the counted scalar absorption to the supremum of the actual
weighted derivatives over both times and all orders through r. -/

noncomputable section

open Set Finset MeasureTheory

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12300000 in
theorem completeFlow_displacement_le_of_counted_bounds {I : Type*} [Nonempty I]
    (Y : I → I → Space → Space) (μ : Measure Space) {r : ℕ} (hr : 2 ≤ r)
    {A D E P J : ℝ} (hA₀ : 0 ≤ A) (hD : 0 ≤ D) (hE : 1 ≤ E) (hP : 1 ≤ P) (hJ : 0 ≤ J)
    (hA : A ≤ E*J*P^3) :
    let Part (j : Fin r) := {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length}
    let K := Sigma Part
    let θ (k : K) := ((k.2.val.length-1+(r-(k.1.val+1)) : ℕ) : ℝ)/((r-1:ℕ):ℝ)
    let W (j : Fin r) (s t : I) := lpNorm (iteratedFDeriv ℝ (j.val+1) (fun x => Y s t x-x)) 2 μ
    ∀ B : K → ℝ,
    (∀ j : Fin r, ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, W j s t ≤ C) →
    (∀ k, 0 ≤ B k ∧ B k ≤ E*J^(θ k)*P^((k.2.val.length:ℝ)+θ k)) →
    (∀ s t, W ⟨0,by omega⟩ s t ≤ A*D) →
    (∀ U : ℝ, 0 < U → (∀ j s t, W j s t ≤ U) →
      ∀ (j : Fin r), 2 ≤ j.val+1 → ∀ s t,
        W j s t ≤ ∑ c : Part j, B ⟨j,c⟩*D^(θ ⟨j,c⟩)*U^(1-θ ⟨j,c⟩)) →
    ∀ j s t, W j s t ≤ (2*((Fintype.card K:ℝ)+1)*E)^r*J*P^(2*r)*D := by
  classical
  intro Part K θ W B hFinite hB hFirst hHigh
  obtain ⟨U,hU,hW,hLUB⟩ := exists_completeFlow_displacementJetNorm_sup Y μ
    (show 0 < r by omega) hFinite
  have hR : 0 ≤ (2*((Fintype.card K:ℝ)+1)*E)^r*J*P^(2*r)*D := by
    have hE₀ := zero_le_one.trans hE
    have hP₀ := zero_le_one.trans hP
    positivity
  by_cases hz : U = 0
  · intro j s t
    exact ((hW j s t).trans_eq hz).trans hR
  have hUpos : 0 < U := lt_of_le_of_ne hU (Ne.symm hz)
  let term (k : K) := B k*D^(θ k)*U^(1-θ k)
  have hTerm (k : K) : 0 ≤ term k :=
    mul_nonneg (mul_nonneg (hB k).1 (Real.rpow_nonneg hD _)) (Real.rpow_nonneg hU _)
  have hUbound : U ≤ A*D+∑ k : K, term k := by
    apply hLUB
    intro j s t
    by_cases hj : j.val = 0
    · have hj₀ : j = (⟨0,lt_of_lt_of_le (by decide : 0 < (2:ℕ)) hr⟩ : Fin r) := Fin.ext hj
      rw [hj₀]
      exact (hFirst s t).trans (le_add_of_nonneg_right (sum_nonneg fun k _ => hTerm k))
    · have hGroup : (∑ c : Part j, term ⟨j,c⟩) ≤ ∑ k : K, term k := by
        change _ ≤ ∑ k : Sigma Part, term k
        rw [Fintype.sum_sigma]
        apply single_le_sum (f := fun j : Fin r => ∑ c : Part j, term ⟨j,c⟩)
          (fun k _ => sum_nonneg fun c _ => hTerm ⟨k,c⟩) (mem_univ j)
      apply (hHigh U hUpos hW j (by omega) s t).trans
      exact hGroup.trans (le_add_of_nonneg_left (mul_nonneg hA₀ hD))
  have hθ (k : K) : (k.2.val.length:ℝ)-1 ≤ ((r:ℝ)-1)*θ k := by
    have h := (flowPartition_interpolation_fractions (Nat.succ_pos k.1.val) k.1.isLt hr k.2.val k.2.property).2.2.1
    change (k.2.val.length:ℝ)-1 ≤ ((r-1:ℕ):ℝ)*θ k at h
    simpa only [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one] using h
  have hu := flow_bound_of_counted_partition_cost (univ : Finset K) r hr B θ
    (fun k => k.2.val.length) hU hD hE hP hJ hA
    (fun k _ => k.2.property) (fun k _ => hθ k) (fun k _ => (hB k).2) hUbound
  intro j s t
  simpa only [card_univ] using (hW j s t).trans hu

end ChaplyginBlowup.Acoustic
