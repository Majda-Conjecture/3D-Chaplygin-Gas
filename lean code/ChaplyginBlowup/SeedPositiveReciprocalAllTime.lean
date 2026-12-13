import ChaplyginBlowup.SeedReciprocalHigherTime
import ChaplyginBlowup.SeedRayCoefficientGevrey

/-! Reciprocals of the positive seed coefficients. The zeroth bound
comes from the given positive range and the original spatial Gevrey
bound. Each positive time derivative retains the small parameter. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem exists_positive_reciprocal_time_grades (n : ℕ) {A R P : ℝ}
    (hA : 0 ≤ A) (hR : 0 < R) (hP : 1 ≤ P) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ ∀ {T ε : ℝ}, 0 < T → 0 ≤ ε → ε ≤ 1 →
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
      let e (j : ℕ) : ℕ := if j = 0 then 0 else 1
      ∀ (c : SpaceTime → ℝ), ContDiffOn ℝ ∞ c S → (∀ z ∈ S, c z ∈ Icc P⁻¹ P) →
      ∀ t : Icc (0:ℝ) T,
      (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) c (t,x)) (A*ε^(e j)) R) →
      ∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) (fun z => (c z)⁻¹) (t,x))
        (C*ε^(e j)) Q := by
  have p₀ := zero_lt_one.trans_le hP
  induction n with
  | zero =>
    let Q := (3*R)*(A*(3*P)+2)
    have hQ : 0 < Q := by dsimp only [Q]; positivity
    refine ⟨P^3,Q,by positivity,hQ,?_⟩
    intro T ε hT hε hu S d e c hc range t src j hj
    have j0 : j = 0 := by omega
    subst j
    have sm : ContDiff ℝ ∞ (fun x : Space => c (t,x)) := contDiffOn_univ.mp
      (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
    have base : SpatialGevreySup (fun x => c (t,x)) A R := by
      simpa only [d,e,List.replicate_zero,orderedDerivativeWithin,if_pos rfl,pow_zero,mul_one] using src 0 le_rfl
    have inv := spatialGevreySup_positivePower sm hP hA hR.le (p := -1) (by norm_num)
      (fun x => range _ ⟨t.property,mem_univ x⟩) base
    simpa only [Q,d,e,List.replicate_zero,orderedDerivativeWithin,if_pos rfl,pow_zero,mul_one,Real.rpow_neg_one] using inv
  | succ n ih =>
    obtain ⟨C,Q,hC,hQ,prev⟩ := ih
    let r := max R Q
    let L := lsmul ℝ ℝ (E := ℝ)
    let K := (2:ℝ)^n*‖-L‖*((2:ℝ)^n*(‖L‖*C*C))*A
    have hr : 0 < r := hQ.trans_le (le_max_right _ _)
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have qr : Q ≤ 2*(2*r) := (le_max_right R Q).trans (by linarith)
    refine ⟨C+K,2*(2*r),by positivity,by positivity,?_⟩
    intro T ε hT hε hu S d e c hc range t src j hj
    have old := prev hT hε hu c hc range t (fun i hi => src i (by omega))
    by_cases low : j ≤ n
    · exact spatialGevreySup_mono (mul_nonneg hC.le (pow_nonneg hε _)) hQ.le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (pow_nonneg hε _)) qr (old j low)
    have top : j = n+1 := by omega
    subst j
    have step := reciprocal_next_time_grade hT hr.le hC.le hA hε n t c hc
      (fun z hz => ((inv_pos.mpr p₀).trans_le (range z hz).1).ne')
      (fun i hi => spatialGevreySup_mono (mul_nonneg hC.le (pow_nonneg hε _)) hQ.le
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (show ε^(e i) ≤ 1 from pow_le_one₀ hε hu) hC.le)
        (le_max_right _ _) (old i hi))
      (fun i hi => by
        have g := src (i+1) (by omega)
        simp only [e,Nat.add_one_ne_zero,if_false,pow_one] at g
        exact spatialGevreySup_mono (mul_nonneg hA hε) hR.le le_rfl (le_max_left _ _) g)
    simpa only [e,Nat.add_one_ne_zero,if_false,pow_one] using spatialGevreySup_mono
      (mul_nonneg hK hε) (show 0 ≤ 2*(2*r) by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hε) le_rfl step

end ChaplyginBlowup.Seed
