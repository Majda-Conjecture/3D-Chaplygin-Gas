import ChaplyginBlowup.SeedTransportNextTime

/-! Repeated recovery of Eulerian time derivatives from the same material
equation, with a constant linear in the angular forcing budget. -/
noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem forced_transport_finite_time_grades {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A H R μ : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hμ : 0 ≤ μ) (hunit : μ ≤ 1) (b : ℕ) (t : Icc (0:ℝ) T)
    (v : SpaceTime → Space) (B : SpaceTime → E →L[ℝ] E) (u F : SpaceTime → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
    let D := ∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := E)).comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖
    let K := 1+(2:ℝ)^b*(‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖*A+D*A*(4*((8:ℝ)^b*R)))
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ B S → ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ F S →
    (∀ z ∈ S, fderivWithin ℝ u S z (1,v z) = B z (u z)+F z) →
    (∀ j, j < b → SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) B (t,x)) (A*μ) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) v (t,x)) (A*μ) R ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d j) F (t,x)) (H*μ^2) R) →
    SpatialGevreyL2 (fun x => u (t,x)) (H*μ) R →
    ∀ j ≤ b, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d j) u (t,x))
      (K^j*H*μ^(if j = 0 then 1 else 2)) ((8:ℝ)^j*R) := by
  intro S d D K sv sB su sF law inputs base j
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hI := norm_nonneg (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
  have hSix : 1 ≤ K := by
    dsimp only [K]
    have := add_nonneg (mul_nonneg hI hA)
      (mul_nonneg (mul_nonneg hD hA) (by positivity : 0 ≤ 4*((8:ℝ)^b*R)))
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) this)
  have Kp := zero_le_one.trans hSix
  have rad (j k : ℕ) (le : j ≤ k) : (8:ℝ)^j*R ≤ 8^k*R :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le) hR
  induction j using Nat.strong_induction_on with
  | h j previous =>
    intro hj
    cases j with
    | zero => simpa only [d,List.replicate_zero,orderedDerivativeWithin,pow_zero,one_mul,
        if_pos rfl,if_true,pow_one] using base
    | succ n =>
      have hn := Nat.lt_of_succ_le hj
      let r := (8:ℝ)^n*R
      let h := K^n*H
      have h₀ : 0 ≤ h := mul_nonneg (pow_nonneg Kp _) hH
      have r₀ : 0 ≤ r := mul_nonneg (by positivity) hR
      have rr : R ≤ r := by simpa only [pow_zero,one_mul] using rad 0 n (Nat.zero_le n)
      have rmax : r ≤ (8:ℝ)^b*R := rad n b hn.le
      have hi : ∀ k ≤ n, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) u (t,x)) (h*μ) r := by
        intro k hk
        have g := previous k (Nat.lt_succ_of_le hk) (hk.trans hn.le)
        have p : μ^(if k = 0 then 1 else 2) ≤ μ := by
          split <;> first | rw [pow_one] | exact (pow_le_pow_of_le_one hμ hunit (by decide : 1 ≤ 2)).trans_eq (pow_one μ)
        apply spatialGevreyL2_mono (by positivity) (by positivity) _ (rad k n hk) g
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hSix hk) hH) p
          (pow_nonneg hμ _) h₀
      have promote (k : ℕ) (hk : k ≤ n) := inputs k (lt_of_le_of_lt hk hn)
      have next := forced_transport_next_time_grade hT hA hA h₀ hH r₀ hμ n t v B u F sv sB su sF law
        (fun k hk => spatialGevreySup_mono (mul_nonneg hA hμ) hR le_rfl rr (promote k hk).1)
        (fun k hk => spatialGevreySup_mono (mul_nonneg hA hμ) hR le_rfl rr (promote k hk).2.1)
        hi (spatialGevreyL2_mono (mul_nonneg hH (sq_nonneg μ)) hR le_rfl rr (inputs n hn).2.2)
      let C := ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖*A+D*A*(4*((8:ℝ)^b*R))
      have hC : 0 ≤ C := by dsimp only [C]; positivity
      have pp : (2:ℝ)^n ≤ 2^b := pow_le_pow_right₀ (by norm_num) hn.le
      have Hle : H ≤ h := (one_mul H).symm.le.trans (mul_le_mul_of_nonneg_right (one_le_pow₀ hSix) hH)
      have term : ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖*A*h+D*A*(4*r*h) ≤ C*h := by
        calc
          _ ≤ ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖*A*h+D*A*(4*((8:ℝ)^b*R)*h) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left rmax (by norm_num : (0:ℝ) ≤ 4)) h₀) (mul_nonneg hD hA))
          _ = C*h := by dsimp only [C]; ring
      have budget : (2:ℝ)^n*(‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖*A*h+D*A*(4*r*h))+H ≤ K^(n+1)*H := by
        calc
          _ ≤ (2:ℝ)^b*(C*h)+h := add_le_add (mul_le_mul pp term (by positivity) (by positivity)) Hle
          _ = _ := by dsimp only [C,h,K]; rw [pow_succ]; ring
      have rEq : 2*(4*r) = (8:ℝ)^(n+1)*R := by dsimp only [r]; rw [pow_succ]; ring
      simp only [Nat.succ_ne_zero,if_false]
      rw [← rEq]
      exact spatialGevreyL2_mono (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right budget (sq_nonneg μ)) le_rfl next

end ChaplyginBlowup.Seed
