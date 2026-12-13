import ChaplyginBlowup.SeedPhaseNormalHigherTime

/-! The phase normal inherits all finite positive time rates from the
velocity of the prepared background. The constants precede the time
and Mach parameters, so each bound survives the long time interval. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem exists_phaseNormal_time_grades (n : ℕ) {V B R : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ ∀ {T μ : ℝ}, 0 < T → 0 ≤ μ → μ ≤ 1 →
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
      ∀ (φ : SpaceTime → ℝ) (m v : SpaceTime → Space), ContDiffOn ℝ ∞ φ S →
      ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S →
      (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ fderivWithin ℝ φ S z (1,v z) = 0) →
      ∀ t : Icc (0:ℝ) T, SpatialGevreySup (fun x => m (t,x)) B R →
      (∀ j < n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) v (t,x)) (V*μ) R) →
      ∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) m (t,x))
        (C*μ^(if j = 0 then 0 else 1)) Q := by
  induction n with
  | zero =>
    refine ⟨1+B,R,by positivity,hR,?_⟩
    intro T μ hT hμ hu S d φ m v hφ hv hm law t gm _ j hj
    have eq : j = 0 := by omega
    subst j
    simpa [d,orderedDerivativeWithin] using spatialGevreySup_mono hB hR.le (le_add_of_nonneg_left zero_le_one) le_rfl gm
  | succ n ih =>
    obtain ⟨C,Q,hC,hQ,prev⟩ := ih
    let r := max R Q
    let A : Op →L[ℝ] Op := -(adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
    let P := ContinuousLinearMap.id ℝ Op
    let c := (2:ℝ)^n*‖P‖*(‖A‖+1)*(12*r)*V*C
    have hr : 0 < r := hR.trans_le (le_max_left _ _)
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    have qr : Q ≤ 2*(4*r) := (le_max_right _ _).trans (by linarith)
    refine ⟨C+c,2*(4*r),by positivity,by positivity,?_⟩
    intro T μ hT hμ hu S d φ m v hφ hv hm law t gm gv j hj
    have lower := prev hT hμ hu φ m v hφ hv hm law t gm (fun k hk => gv k (by omega))
    by_cases hle : j ≤ n
    · exact spatialGevreySup_mono (mul_nonneg hC.le (pow_nonneg hμ _)) hQ.le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (pow_nonneg hμ _)) qr (lower j hle)
    · have eq : j = n+1 := by omega
      subst j
      have bound := phaseNormal_next_time_grade hT hr.le hC.le hV hμ n t φ m v hφ hv hm law
        (fun k hk => spatialGevreySup_mono (mul_nonneg hV hμ) hR.le le_rfl (le_max_left _ _) (gv k (by omega)))
        (fun k hk => spatialGevreySup_mono (mul_nonneg hC.le (pow_nonneg hμ _)) hQ.le
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (show μ^(if k = 0 then 0 else 1) ≤ 1 from pow_le_one₀ hμ hu) hC.le)
          (le_max_right _ _) (lower k hk))
      simpa only [Nat.add_one_ne_zero,if_false,pow_one] using spatialGevreySup_mono (mul_nonneg hc hμ)
        (show 0 ≤ 2*(4*r) by positivity) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hμ) le_rfl bound

end ChaplyginBlowup.Seed
