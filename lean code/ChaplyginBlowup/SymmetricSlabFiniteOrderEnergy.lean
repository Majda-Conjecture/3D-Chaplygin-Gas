import ChaplyginBlowup.SymmetricSlabGevreyEnergy
import ChaplyginBlowup.SymmetricSlabGevreyWordNorm

/-! Use the finite derivative sum from the Euler-style commutator
estimate on a fixed Sobolev order. All coefficient and forcing sizes
used here are at finite order. -/

noncomputable section

open Set Filter Finset MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Seed

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 14000000 in
theorem regularised_spatialJet_finiteOrder_le {T : ℝ} (S : SymmetricSlabCoefficients T K)
    (N n : ℕ) (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²) (F U : List Space → ℝ → L²)
    (hU : ∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (U l t) (U (e::l) t))
    (a : Fin 3 → ℕ → ℝ) (b : ℕ → ℝ) (g : ℝ → ℝ)
    (ha : ∀ i m, 0 ≤ a i m) (hb : ∀ m, 0 ≤ b m)
    (hg : Continuous g) (hg₀ : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i m, m ≤ N+1 →
      coordinateWordSum (fun L : List (Fin 3) => ‖A t i (L.map axis)‖) m ≤ a i m)
    (hB : ∀ t ∈ Icc 0 T, ∀ m, m ≤ N →
      coordinateWordSum (fun L : List (Fin 3) => ‖B t (L.map axis)‖) m ≤ b m)
    (hF : ∀ t ∈ Icc 0 T, (∑ m ∈ range (N+1),
      coordinateWordSum (fun L : List (Fin 3) => ‖F (L.map axis) t‖) m) ≤ g t) :
    let κ := ∑ i : Fin 3, ∑ m ∈ range (N+1),a i (m+1)
    let B₀ := ∑ m ∈ range (N+1),b m
    let R (t : ℝ) (l : List Space) :=
      (∑ i, spatialWeakCommutator (A t i) (fun j => spatialMollifierDerivative n (axis i) (U j t)) l) +
        spatialWeakCommutator (B t) (fun j => spatialMollifier n (U j t)) l + F l t
    (∀ l t, l.length ≤ N → t ∈ Icc 0 T → HasDerivAt (U l)
      (S.regularised ⊤ n t (U l t) + spatialMollifier n (R t l)) t) →
    ∀ t ∈ Icc 0 T,
      seedWordPartial (Real.exp (-κ*t)) N (fun l => U (l.map axis) t) ≤
        (seedWordPartial 1 N (fun l => U (l.map axis) 0)+
          (∫ s in 0..t, g s))*Real.exp ((S.energyGrowth+B₀)*t) := by
  intro κ B₀ R hD
  have hκ : 0 ≤ κ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => ha i (m+1)
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun m _ => hb m
  have hout := S.regularised_spatialJet_gevrey_le (r := 1) zero_lt_one hκ hB₀ g hg hg₀ N n A B F U hU
    (by
      intro t ht
      let ρ := Real.exp (-κ*t)
      let w (m : ℕ) := seedGevreyWeight ρ m
      have hρ : 0 < ρ := Real.exp_pos _
      have hρ₁ : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ ht.1])
      have hw₁ (m : ℕ) : w m ≤ 1 := by
        have hFac : 1 ≤ (m.factorial:ℝ) := by
          exact_mod_cast (show 1 ≤ m.factorial from Nat.factorial_pos m)
        change ρ^m/(m.factorial:ℝ)^2 ≤ 1
        exact (div_le_one₀ (sq_pos_of_pos (zero_lt_one.trans_le hFac))).mpr
          ((pow_le_one₀ hρ.le hρ₁).trans (one_le_pow₀ hFac))
      let M (i : Fin 3) (m : ℕ) := coordinateWordSum (fun L : List (Fin 3) => ‖A t i (L.map axis)‖) m
      have hMn (i : Fin 3) (m : ℕ) : 0 ≤ M i m :=
        Finset.sum_nonneg fun (I : Fin m → Fin 3) _ => norm_nonneg (A t i ((List.ofFn I).map axis))
      simp only [one_mul]
      refine ⟨?_,?_,?_⟩
      · change (∑ i : Fin 3,ρ⁻¹*∑ m ∈ range (N+1),w m*(if m = 0 then 0 else M i m)) ≤ κ
        apply Finset.sum_le_sum
        intro i _
        refine (principalCoefficient_budget_le_shifted N hρ (M i) (hMn i)).trans ?_
        apply Finset.sum_le_sum
        intro m hm
        have hm' := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        exact (mul_le_mul_of_nonneg_right (hw₁ m) (hMn i (m+1))).trans
          (by simpa only [one_mul,M] using hA t ht i (m+1) hm')
      · change ∑ m ∈ range (N+1),w m*coordinateWordSum (fun l : List (Fin 3) => ‖B t (l.map axis)‖) m ≤ B₀
        apply Finset.sum_le_sum
        intro m hm
        have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simpa only [one_mul] using mul_le_mul (hw₁ m) (hB t ht m hm')
          (Finset.sum_nonneg fun (I : Fin m → Fin 3) _ => norm_nonneg (B t ((List.ofFn I).map axis))) zero_le_one
      · change ∑ m ∈ range (N+1),w m*coordinateWordSum (fun l : List (Fin 3) => ‖F (l.map axis) t‖) m ≤ g t
        apply le_trans _ (hF t ht)
        apply Finset.sum_le_sum
        intro m _
        exact mul_le_of_le_one_left
          (Finset.sum_nonneg fun (I : Fin m → Fin 3) _ => norm_nonneg (F ((List.ofFn I).map axis) t)) (hw₁ m)) hD
  simpa only [seedWordPartial,one_mul,mul_zero,Real.exp_zero] using hout

/-- A single derivative in the uniform norm on the whole time interval
is controlled by the same energy and by a finite initial budget. -/
theorem regularised_spatialJet_terminal_bound {T : ℝ} (S : SymmetricSlabCoefficients T K)
    (N n : ℕ) (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²) (F U : List Space → ℝ → L²)
    (hU : ∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (U l t) (U (e::l) t))
    (a : Fin 3 → ℕ → ℝ) (b : ℕ → ℝ) (g : ℝ → ℝ)
    (ha : ∀ i m, 0 ≤ a i m) (hb : ∀ m, 0 ≤ b m)
    (hg : Continuous g) (hg₀ : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i m, m ≤ N+1 →
      coordinateWordSum (fun L : List (Fin 3) => ‖A t i (L.map axis)‖) m ≤ a i m)
    (hB : ∀ t ∈ Icc 0 T, ∀ m, m ≤ N →
      coordinateWordSum (fun L : List (Fin 3) => ‖B t (L.map axis)‖) m ≤ b m)
    (hF : ∀ t ∈ Icc 0 T, (∑ m ∈ range (N+1),
      coordinateWordSum (fun L : List (Fin 3) => ‖F (L.map axis) t‖) m) ≤ g t)
    {M₀ : ℝ} (hM₀ : seedWordPartial 1 N (fun l => U (l.map axis) 0) ≤ M₀) :
    let κ := ∑ i : Fin 3, ∑ m ∈ range (N+1),a i (m+1)
    let B₀ := ∑ m ∈ range (N+1),b m
    let R (t : ℝ) (l : List Space) :=
      (∑ i, spatialWeakCommutator (A t i) (fun j => spatialMollifierDerivative n (axis i) (U j t)) l) +
        spatialWeakCommutator (B t) (fun j => spatialMollifier n (U j t)) l + F l t
    (∀ l t, l.length ≤ N → t ∈ Icc 0 T → HasDerivAt (U l)
      (S.regularised ⊤ n t (U l t) + spatialMollifier n (R t l)) t) →
    ∀ (l : List (Fin 3)) t, l.length ≤ N → t ∈ Icc 0 T →
      ‖U (l.map axis) t‖ ≤
        ((M₀+(∫ s in 0..T, g s))*Real.exp ((S.energyGrowth+B₀)*T))/
          seedGevreyWeight (Real.exp (-κ*T)) l.length := by
  intro κ B₀ R hD l t hl ht
  have hκ : 0 ≤ κ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => ha i (m+1)
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun m _ => hb m
  let P := Real.exp (-κ*T)
  have hP : 0 < P := Real.exp_pos _
  have hPρ : P ≤ Real.exp (-κ*t) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hκ])
  have hSlope := S.regularised_spatialJet_finiteOrder_le N n A B F U hU a b g ha hb hg hg₀ hA hB hF hD t ht
  have hgt : 0 ≤ ∫ s in 0..t, g s :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs => hg₀ s ⟨hs.1,hs.2.trans ht.2⟩)
  have hgMon : (∫ s in 0..t, g s) ≤ ∫ s in 0..T, g s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
        fun s hs => hg₀ s (Ioc_subset_Icc_self hs)) (hg.intervalIntegrable 0 T)
  have hStart : 0 ≤ seedWordPartial 1 N (fun k => U (k.map axis) 0)+(∫ s in 0..t, g s) :=
    add_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg (OpenAIWord.weight_pos zero_lt_one m).le
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hgt
  have hMax :
      (seedWordPartial 1 N (fun k => U (k.map axis) 0)+(∫ s in 0..t, g s))*
        Real.exp ((S.energyGrowth+B₀)*t) ≤
      (M₀+(∫ s in 0..T, g s))*Real.exp ((S.energyGrowth+B₀)*T) := by
    exact mul_le_mul (add_le_add hM₀ hgMon)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (add_nonneg S.energyGrowth_nonneg hB₀)))
      (Real.exp_nonneg _) (hStart.trans (add_le_add hM₀ hgMon))
  apply le_div_weight_of_seedWordPartial hP l
  exact (seedWordPartial_mono_order hP hl _).trans
    ((seedWordPartial_mono_radius hP.le hPρ _ _).trans (hSlope.trans hMax))

end ChaplyginBlowup.SymmetricSlabCoefficients
