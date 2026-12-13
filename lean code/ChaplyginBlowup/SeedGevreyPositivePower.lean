import ChaplyginBlowup.SeedGevreySpatialShift
import ChaplyginBlowup.PositiveCoefficientPowers
import ChaplyginBlowup.OrderedSpatialMultiplication
import ChaplyginBlowup.OpenAIGeometry.GevreyComposition

/-! The positive coefficients in the sound and ray projections retain
the spatial Gevrey bound under reciprocals and powers. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 7500000 in
theorem spatialGevreySup_positivePower {c : Space → ℝ} (hc : ContDiff ℝ ∞ c)
    {P a R p : ℝ} (hP : 1 ≤ P) (ha : 0 ≤ a) (hR : 0 ≤ R) (hp : |p| ≤ 3)
    (hRange : ∀ x, c x ∈ Icc P⁻¹ P) (hC : SpatialGevreySup c a R) :
    SpatialGevreySup (fun x => c x^p) (P^3) ((3*R)*(a*(3*P)+2)) := by
  have hP' : 0 < P := zero_lt_one.trans_le hP
  have hCp (x : Space) : 0 < c x := (inv_pos.mpr hP').trans_le (hRange x).1
  let g (z : ℝ) := z^p
  have hg (x : Space) : ContDiffAt ℝ ∞ g (c x) :=
    contDiffAt_id.rpow_const_of_ne (hCp x).ne'
  have hF : ContDiff ℝ ∞ (g ∘ c) :=
    contDiff_iff_contDiffAt.mpr (fun x => (hg x).comp x hc.contDiffAt)
  have hD (n : ℕ) (x : Space) : ‖iteratedFDeriv ℝ n (g ∘ c) x‖ ≤
      P^3*((3*R)*(a*(3*P)+2))^n*(n.factorial:ℝ)^2 := by
    have hn : (n:WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
    apply EulerGevreyComposition.norm_iteratedFDeriv_comp_gevrey_at c g n x
      (hc.contDiffAt.of_le hn) ((hg x).of_le hn)
      (P^3) a (3*R) (3*P) (by positivity) ha (by positivity) (by positivity)
    · intro j _
      refine (Sobolev.norm_iteratedFDeriv_realPower_le hp hP (hRange x) j).trans ?_
      have hFact : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
      have hFac : (j.factorial:ℝ) ≤ (j.factorial:ℝ)^2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hFact
      calc
        _ ≤ (3:ℝ)^j*(j.factorial:ℝ)^2*P^(j+3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFac (by positivity)) (by positivity)
        _ = _ := by rw [pow_add,mul_pow]; ring
    · intro j _ _
      exact norm_iteratedFDeriv_le_of_spatialGevrey_bound hc hC j x
  intro l x
  let ds := l.map axis
  have h := orderedDerivative_norm_le_of_tensor_bound hF
    (fun n => P^3*((3*R)*(a*(3*P)+2))^n*(n.factorial:ℝ)^2) hD ds x
  have hAxes : (∏ i : Fin ds.length, ‖ds.get i‖) = (1:ℝ) := by
    apply Finset.prod_eq_one
    intro i _
    obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.get_mem ds i)
    rw [← hj]
    simp [axis,PiLp.norm_single]
  rw [hAxes,mul_one] at h
  simpa only [ds,List.length_map,g,Function.comp_def] using h

end ChaplyginBlowup.Seed
