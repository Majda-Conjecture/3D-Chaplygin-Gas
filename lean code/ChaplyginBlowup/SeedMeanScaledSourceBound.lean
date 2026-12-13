import ChaplyginBlowup.SlabScaledTimeEquation
import ChaplyginBlowup.SeedGevreyJetProduct
import ChaplyginBlowup.SeedGevreyGradientLoss

/-! The time-differentiated seed mean forcing costs one fixed loss in
the spatial radius and one division by the Mach number. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Seed

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 5900000 in
theorem seedWordPartial_scaled_mean_source {T r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ)
    (N : ℕ) (t : Icc (0:ℝ) T)
    (A' : Fin 3 → Word → Trace T (L² →L[ℝ] L²)) (B' : Word → Trace T (L² →L[ℝ] L²))
    (F' U : Word → Trace T L²)
    {a b f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i, seedWordPartial (r/4) N (fun l => A' i l t) ≤ a)
    (hB : seedWordPartial (r/4) N (fun l => B' l t) ≤ b)
    (hF : seedWordPartial (r/4) N (fun l => F' l t) ≤ f) :
    seedWordPartial (r/4) N (fun l => μ⁻¹ • slabLinearJetRhs A' B' F' U l t) ≤
      μ⁻¹*((a/r+b)*seedWordPartial r (N+1) (fun l => U l t)+f) := by
  let R := r/4
  let V (l : Word) := U l t
  let P (i : Fin 3) := orderedJetProduct (fun l => A' i l t) (fun l => V (l++[i]))
  let Q := orderedJetProduct (fun l => B' l t) V
  have hR : 0 < R := div_pos hr (by norm_num)
  have hW (W : Word → L²) : 0 ≤ seedWordPartial R N W :=
    Finset.sum_nonneg fun m _ => mul_nonneg (OpenAIWord.weight_pos hR m).le
      (Finset.sum_nonneg fun I _ => norm_nonneg (W (List.ofFn I)))
  have hV : seedWordPartial R N V ≤ seedWordPartial r (N+1) V := by
    apply (seedWordPartial_mono_radius hR.le (div_le_self hr.le (by norm_num)) N V).trans
    unfold seedWordPartial
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun m => seedGevreyWeight r m*coordinateWordSum (fun l => ‖V l‖) m)
      (range_mono (Nat.le_succ _)) (fun m _ _ => mul_nonneg (OpenAIWord.weight_pos hr m).le
        (Finset.sum_nonneg fun I _ => norm_nonneg (V (List.ofFn I))))
  have hP : seedWordPartial R N (fun l => ∑ i, P i l) ≤ a*r⁻¹*seedWordPartial r (N+1) V := by
    apply (seedWordPartial_finsetSum_le hR N univ P).trans
    calc
      _ ≤ ∑ i : Fin 3, a*seedWordPartial R N (fun l => V (l++[i])) := by
        apply Finset.sum_le_sum
        intro i _
        exact (seedWordPartial_orderedJetProduct_le hR N _ _).trans
          (mul_le_mul_of_nonneg_right (hA i) (hW _))
      _ ≤ _ := by
        rw [← Finset.mul_sum,mul_assoc]
        exact mul_le_mul_of_nonneg_left (seedWordPartial_gradient_at_quarter_radius hr N V) ha
  have hQ : seedWordPartial R N Q ≤ b*seedWordPartial r (N+1) V :=
    (seedWordPartial_orderedJetProduct_le hR N _ _).trans
      (mul_le_mul hB hV (hW _) hb)
  have hRhs : seedWordPartial R N (fun l => slabLinearJetRhs A' B' F' U l t) ≤
      (a/r+b)*seedWordPartial r (N+1) V+f := by
    simp only [slabLinearJetRhs_apply]
    change seedWordPartial R N (fun l => (∑ i, P i l)+Q l+F' l t) ≤ _
    refine (seedWordPartial_add_le hR N _ _).trans ?_
    refine (add_le_add (seedWordPartial_add_le hR N _ _) hF).trans ?_
    exact (add_le_add (add_le_add hP hQ) le_rfl).trans_eq (by ring)
  rw [seedWordPartial_const_smul,abs_of_pos (inv_pos.mpr hμ)]
  exact mul_le_mul_of_nonneg_left hRhs (inv_nonneg.mpr hμ.le)

/-- The differentiated sources of the mean consume one Mach factor.
The positive radius floor is uniform on the entire slow-time slab. -/
theorem shiftedMeanSource_mach_le {r r₀ μ a b f M : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    {X : ℝ} (hX : X ≤ M*μ) :
    μ⁻¹*((a*μ^2/r+b*μ^2)*X+f*μ^3) ≤ ((a/r₀+b)*M+f)*μ^2 := by
  have hCo : 0 ≤ a*μ^2/r+b*μ^2 := add_nonneg
    (div_nonneg (mul_nonneg ha (sq_nonneg μ)) (hr₀.le.trans hr)) (mul_nonneg hb (sq_nonneg μ))
  have hInv : a*μ^2/r ≤ a*μ^2/r₀ :=
    div_le_div_of_nonneg_left (mul_nonneg ha (sq_nonneg μ)) hr₀ hr
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hX hCo) le_rfl)
    (inv_nonneg.mpr hμ.le)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add hInv le_rfl) (mul_nonneg hM hμ.le)) le_rfl) (inv_nonneg.mpr hμ.le)).trans_eq
  field_simp [hμ.ne',hr₀.ne'] <;> ring

theorem mean_slowTime_mach_bound {μ τ t M G C a : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    (hTime : μ*t ≤ τ) (hM : 0 ≤ M) (hG : 0 ≤ G) (hC : 0 ≤ C) (ha : a ≤ C*μ) :
    (M*μ+G*μ^2*t)*Real.exp (a*t) ≤ ((M+G*τ)*Real.exp (C*τ))*μ := by
  have hA : a*t ≤ C*τ := calc
    _ ≤ (C*μ)*t := mul_le_mul_of_nonneg_right ha ht
    _ = C*(μ*t) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hTime hC
  have hSource : M*μ+G*μ^2*t ≤ (M+G*τ)*μ := calc
    _ = (M+G*(μ*t))*μ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTime hG)) hμ.le
  have hNonneg : 0 ≤ M*μ+G*μ^2*t := add_nonneg (mul_nonneg hM hμ.le)
    (mul_nonneg (mul_nonneg hG (sq_nonneg μ)) ht)
  exact (mul_le_mul hSource (Real.exp_le_exp.mpr hA) (Real.exp_nonneg _)
    (hNonneg.trans hSource)).trans_eq (by ring)

end ChaplyginBlowup.Seed
