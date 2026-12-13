import ChaplyginBlowup.SeedFirstAcousticDivergenceAllTime
import ChaplyginBlowup.SeedBilinearHigherTimeGrades

/-! The two differentiated spatial coefficients of the first acoustic
primitive: d m/|m|² and 2 ⟨m/(c |m|²), (∇v)a⟩. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem first_acoustic_coefficients_all_time (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H μ : ℝ}, 0 < T → 1 ≤ H → 0 ≤ μ → μ ≤ 1 →
    ∀ (t : Icc (0:ℝ) T) (a v b : SpaceTime → Space)
      (q : SpaceTime → Space →L[ℝ] ℝ) (J : SpaceTime → Space →L[ℝ] Space),
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let w (i : ℕ) := List.replicate i ((1,0):SpaceTime)
    let e (i : ℕ) : ℕ := if i = 0 then 0 else 1
    let p (i : ℕ) : ℕ := if i = 0 then 1 else 2
    let α (z : SpaceTime) := (q z (a z)-spatialDivergence a z) • v z
    let β (z : SpaceTime) := 2*⟪b z, J z (a z)⟫_ℝ
    ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ q S → ContDiffOn ℝ ∞ J S →
    (∀ i ≤ n, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (w i) a (t,x)) (H*μ^(p i)) H) →
    (∀ i ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (w i) v (t,x)) (H*μ^(e i)) H) →
    (∀ i ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (w i) b (t,x)) H H) →
    (∀ i ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (w i) q (t,x)) (H*μ^2) H) →
    (∀ i ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (w i) J (t,x)) (H*μ) H) →
    ContDiffOn ℝ ∞ α S ∧ ContDiffOn ℝ ∞ β S ∧ ∀ i ≤ n,
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (w i) α (t,x)) (C*H^4*μ^(p i)) (8*H) ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (w i) β (t,x)) (C*H^4*μ^2) (8*H) := by
  let U := (lsmul ℝ ℝ (E := Space)).flip
  let eval := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)
  let dot := (2:ℝ) • innerSL ℝ (E := Space)
  let D := (2:ℝ)^n*‖ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ)‖+
    4*∑ k : Fin 3, ‖(EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖
  let Cv := (2:ℝ)^n*‖U‖*(1+D)^2
  let A := (2:ℝ)^n*‖eval‖
  let Cs := (2:ℝ)^n*‖dot‖*A
  let C := 1+Cv+Cs
  have tr : 0 ≤ ∑ k : Fin 3, ‖(EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have d₀ : 0 ≤ D := by dsimp only [D]; positivity
  have cv₀ : 0 ≤ Cv := by dsimp only [Cv]; positivity
  have a₀ : 0 ≤ A := by dsimp only [A]; positivity
  have cs₀ : 0 ≤ Cs := by dsimp only [Cs]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro T H μ hT hH hμ hu t a v b q J S w e p α β sa sv sb sq sJ ga gv gb gq gJ
  let f (z : SpaceTime) := q z (a z)-spatialDivergence a z
  let z (y : SpaceTime) := J y (a y)
  let cap := (1+D)*H^2
  have H₀ := zero_le_one.trans hH
  have H₂ : H ≤ H^2 := by simpa only [pow_one] using pow_le_pow_right₀ hH (by decide : 1 ≤ 2)
  have hcap : H ≤ cap := H₂.trans (le_mul_of_one_le_left (sq_nonneg H) (le_add_of_nonneg_right d₀))
  have Dcap : D*H^2 ≤ cap := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg H)
  have cap₀ := H₀.trans hcap
  have raised : H ≤ 4*H := by linarith
  obtain ⟨sf,gf⟩ := firstAcoustic_divergence_all_time_grades n hT H₀ hμ hu t a q sa sq gq ga
  have sz : ContDiffOn ℝ ∞ z S := sJ.clm_apply sa
  have sβ : ContDiffOn ℝ ∞ β S := (dot.contDiff.comp_contDiffOn sb).clm_apply sz
  refine ⟨sf.smul sv,sβ,?_⟩
  intro i hi
  have pi (k : ℕ) : 1+e k = p k := by dsimp only [e,p]; split <;> rfl
  have weakA (k : ℕ) (hk : k ≤ n) : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (w k) a (t,x)) (H*μ) H := by
    have hp : μ^(p k) ≤ μ := (pow_le_pow_of_le_one hμ hu (by dsimp only [p]; split <;> decide : 1 ≤ p k)).trans_eq (pow_one _)
    exact spatialGevreyL2_mono (by positivity) H₀ (mul_le_mul_of_nonneg_left hp H₀) le_rfl (ga k hk)
  have gZ (k : ℕ) (hk : k ≤ n) : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (w k) z (t,x))
      (A*H^2*μ^2) (2*H) := by
    have g := bilinear_time_uniform_grade eval hT H₀ (mul_nonneg H₀ hμ) (mul_nonneg H₀ hμ) k t J a sJ sa
      (fun l hl => gJ l (hl.trans hk)) (fun l hl => weakA l (hl.trans hk))
    apply spatialGevreyL2_mono (by positivity) (by positivity) _ le_rfl g
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
      (show 0 ≤ ‖eval‖*(H*μ)*(H*μ) by positivity)).trans_eq (by dsimp only [A]; ring)
  have vv (k : ℕ) (hk : k ≤ i) := spatialGevreySup_mono (mul_nonneg H₀ (pow_nonneg hμ _)) H₀
    (mul_le_mul_of_nonneg_right hcap (pow_nonneg hμ _)) raised (gv k (hk.trans hi))
  have ff (k : ℕ) (hk : k ≤ i) : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (w k) f (t,x))
      (cap*μ^(p k)) (4*H) := spatialGevreyL2_mono (mul_nonneg (mul_nonneg d₀ (sq_nonneg H)) (pow_nonneg hμ _))
        (by positivity) (mul_le_mul_of_nonneg_right Dcap (pow_nonneg hμ _)) le_rfl (gf k (hk.trans hi))
  have uEstimate : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (w i) α (t,x))
      (((2:ℝ)^i*‖U‖*cap^2)*μ^(p i)) (2*(4*H)) := by
    have form : α = fun y => U (v y) (f y) := by funext y; rfl
    rw [form]
    by_cases zero : i = 0
    · subst i
      have gv₀ := vv 0 le_rfl
      have gf₀ := ff 0 le_rfl
      simp only [w,p,e,List.replicate_zero,orderedDerivativeWithin,if_true,pow_zero,pow_one,mul_one] at gv₀ gf₀ ⊢
      have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : SpaceTime → E} (h : ContDiffOn ℝ ∞ u S) :
          ContDiff ℝ ∞ (fun x : Space => u (t,x)) := contDiffOn_univ.mp
        (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
      have raw := SpatialGevreyL2.bilinear U (slice sv) (slice sf) cap₀ (mul_nonneg cap₀ hμ) (by positivity) gv₀ gf₀
      have coeff : ‖U‖*cap*(cap*μ) = ‖U‖*cap^2*μ := by ring
      simpa only [one_mul,coeff] using raw
    · have raw := bilinear_positive_time_extra_Mach U hT (show 0 ≤ 4*H by positivity) cap₀ hμ hu 0 1 i
        (Nat.pos_of_ne_zero zero) t v f sv sf (fun k hk => by simpa only [Nat.zero_add] using vv k hk)
        (fun k hk => by simpa only [← pi] using ff k hk)
      simpa only [p,if_neg zero] using raw
  have scalar := bilinear_time_uniform_grade dot hT (show 0 ≤ 2*H by positivity) H₀
    (show 0 ≤ A*H^2*μ^2 by positivity) i t b z sb sz
    (fun k hk => spatialGevreySup_mono H₀ H₀ le_rfl (by linarith) (gb k (hk.trans hi)))
    (fun k hk => gZ k (hk.trans hi))
  have vi : (2:ℝ)^i*‖U‖*cap^2 ≤ C*H^4 := calc
    _ ≤ (2:ℝ)^n*‖U‖*cap^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (norm_nonneg U)) (sq_nonneg cap)
    _ = Cv*H^4 := by dsimp only [Cv,cap]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [cs₀]) (pow_nonneg H₀ _)
  have si : (2:ℝ)^i*(‖dot‖*H*(A*H^2*μ^2)) ≤ C*H^4*μ^2 := calc
    _ ≤ (2:ℝ)^n*(‖dot‖*H*(A*H^2*μ^2)) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
    _ = Cs*H^3*μ^2 := by dsimp only [Cs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by dsimp only [C]; linarith only [cv₀] : Cs ≤ C)
      (pow_le_pow_right₀ hH (by decide : 3 ≤ 4)) (pow_nonneg H₀ _) (cs₀.trans (by dsimp only [C]; linarith only [cv₀])))
      (sq_nonneg μ)
  exact ⟨spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_right vi (pow_nonneg hμ _))
    (by linarith) uEstimate,spatialGevreyL2_mono (by positivity) (by positivity) si (by linarith) scalar⟩

end ChaplyginBlowup.Seed
