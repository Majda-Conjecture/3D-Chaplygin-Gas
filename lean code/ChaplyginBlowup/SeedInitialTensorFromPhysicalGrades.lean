import ChaplyginBlowup.SeedMixedInitialSlice
import ChaplyginBlowup.SeedInitialMixedDerivativeTensor
import ChaplyginBlowup.SeedPolynomialScaleArithmetic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! On the initial time slice the support cone has fixed radius two.
Thus the pointwise mixed bounds also control the undifferentiated
initial scalar in the full product-space L² norm. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Angle Sobolev

theorem initial_tensor_from_physical_grades {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m q : ℕ) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {T ε : ℝ}, 0 < T → 0 ≤ ε → ∀ U : SpaceTime × ℝ → E,
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))
    let F (y : Space × ℝ) := U ((0,y.1),y.2)
    ContDiffOn ℝ ∞ U Ω → (∀ x θ, 2 < ‖x‖ → F (x,θ) = 0) →
    (∀ j (l : List (Fin 3)) y, ‖profileMixedJet T U 0 0 j l y‖ ≤
      ε*(X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)) →
    ∀ n ≤ m, (∀ y, ‖iteratedFDeriv ℝ n F y‖ ≤ ε*X^p) ∧
      eLpNorm (iteratedFDeriv ℝ n F) 2 ν ≤ ENNReal.ofReal (ε*X^p) := by
  let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))
  let B := Metric.closedBall (0:Space) 2
  let S := B ×ˢ (univ : Set ℝ)
  have ms : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ
  have fin : ν S < ⊤ := by
    change ((volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))) (B ×ˢ univ) < ⊤
    rw [Measure.prod_prod,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact ENNReal.mul_lt_top ((isCompact_closedBall (0:Space) 2).measure_lt_top)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  let R := (ν S)^(1/2:ℝ)
  have rf : R ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) fin.ne).ne
  let C := (4:ℝ)^m*(m.factorial:ℝ)^2
  have c₀ : 0 ≤ C := by dsimp only [C]; positivity
  have poly : HasSeedScalePowerBound (fun x : ℝ => ((1+R.toReal)*C)*x^(q*(m+1))) :=
    (HasSeedScalePowerBound.const _).mul (HasSeedScalePowerBound.coordinate.pow _)
  obtain ⟨p,budget⟩ := poly
  refine ⟨p,?_⟩
  intro X hX T ε hT he U Ω ν' F su off grades n hn
  let A := ε*(C*X^(q*(m+1)))
  have x₁ := one_le_two.trans hX
  have hx := zero_le_one.trans x₁
  have a₀ : 0 ≤ A := mul_nonneg he (mul_nonneg c₀ (pow_nonneg hx _))
  have z₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have emb : ContDiff ℝ ∞ (fun y : Space × ℝ => (((0:ℝ),y.1),y.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have sf : ContDiff ℝ ∞ F := contDiffOn_univ.mp (su.comp emb.contDiffOn
    (fun y _ => ⟨⟨z₀,mem_univ _⟩,mem_univ _⟩))
  have jet (l : List (Fin 3)) (j : ℕ) (len : l.length+j=n) (y : Space × ℝ) :
      ‖coordinateJet (fun x => iteratedDeriv j (fun θ => F (x,θ)) y.2) l y.1‖ ≤
      ε*(X^(q*(m+1))*(m.factorial:ℝ)^2) := by
    have eq : (fun x => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) U ((0,x),y.2)) =
        (fun x => iteratedDeriv j (fun θ => F (x,θ)) y.2) :=
      funext fun x => closedProfile_angleJet_eq_iteratedDeriv ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
        su j ⟨z₀,mem_univ x⟩ y.2
    have v := grades j l y
    change ‖coordinateJet (fun x => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) U
      ((0,x),y.2)) l y.1‖ ≤ _ at v
    rw [eq,len] at v
    exact v.trans (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ x₁ (Nat.mul_le_mul_left q (Nat.succ_le_succ hn)))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.factorial_le hn)) 2) (sq_nonneg _)
      (pow_nonneg hx _)) he)
  have pt (y : Space × ℝ) : ‖iteratedFDeriv ℝ n F y‖ ≤ A := calc
    _ ≤ 4^n*(ε*(X^(q*(m+1))*(m.factorial:ℝ)^2)) := initial_fullJet_pointwise_of_mixed_coordinates sf n jet y
    _ ≤ 4^m*(ε*(X^(q*(m+1))*(m.factorial:ℝ)^2)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _ = A := by dsimp only [A,C]; ring
  have pay : A*(1+R.toReal) ≤ ε*X^p := calc
    _ = ε*(((1+R.toReal)*C)*X^(q*(m+1))) := by dsimp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (budget X hX)) he
  refine ⟨fun y => (pt y).trans ((le_mul_of_one_le_right a₀ (le_add_of_nonneg_right ENNReal.toReal_nonneg)).trans pay),?_⟩
  have supp : tsupport F ⊆ S := closure_minimal
    (fun y hy => by
      by_contra h
      have outside : y.1 ∉ B := fun hb => h ⟨hb,mem_univ _⟩
      have large : 2 < ‖y.1‖ := lt_of_not_ge (by simpa only [B,Metric.mem_closedBall,dist_zero_right] using outside)
      exact hy (off y.1 y.2 large)) (Metric.isClosed_closedBall.prod isClosed_univ)
  calc
    eLpNorm (iteratedFDeriv ℝ n F) 2 ν ≤ eLpNorm (S.indicator (fun _ : Space × ℝ => A)) 2 ν := by
      apply eLpNorm_mono_real
      intro y
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        exact pt y
      · have zero : iteratedFDeriv ℝ n F y = 0 := by
          by_contra ne
          exact hy (supp (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := F) n ne))
        rw [indicator_of_notMem hy,zero,norm_zero]
    _ = ENNReal.ofReal A*R := by
      rw [eLpNorm_indicator_const ms (by norm_num) (by norm_num),Real.enorm_eq_ofReal a₀]
      norm_num [R]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_toReal rf,← ENNReal.ofReal_mul a₀]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) a₀).trans pay)

end ChaplyginBlowup.Seed
