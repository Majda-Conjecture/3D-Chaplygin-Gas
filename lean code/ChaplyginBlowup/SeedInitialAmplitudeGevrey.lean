import ChaplyginBlowup.InitialPacket
import ChaplyginBlowup.SeedGevreySpatialLinear
import ChaplyginBlowup.OrderedSpatialMultiplication

/-! The specified angular-independent seed amplitude has a genuine
whole-space Gevrey L² bound at the manuscript's spatial cutoff scale. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 10500000 in
theorem exists_seedFirstAmplitudeInitial_gevrey :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ {X μ : ℝ}, 2 ≤ X → 0 ≤ μ →
      SpatialGevreyL2 (fun x => (μ*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • x)) • axis 1)
        (A*μ) (R*X^1000) := by
  obtain ⟨C,hC,hCut⟩ := SpatialCutoff.cutoff_gevrey.uniform
  let K := Metric.closedBall (0:Space) 1
  let V := ((volume K)^(1/2:ℝ)).toReal
  let P := toSpanSingleton ℝ (axis (1:Fin 3))
  let A := 1+‖P‖*V*C
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A,C,hA,hCpos,?_⟩
  intro X μ hX hμ
  have hXp : 0 < X := zero_lt_two.trans_le hX
  have hX₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 2).trans hX
  let L : Space →L[ℝ] Space := X^1000 • ContinuousLinearMap.id ℝ Space
  let χ : Space → ℝ := SpatialCutoff.χ₀ ∘ L
  have hχ : ContDiff ℝ ∞ χ := SpatialCutoff.cutoff_gevrey.smooth.comp L.contDiff
  have hLn : ‖L‖ ≤ X^1000 := by
    rw [show L = X^1000 • ContinuousLinearMap.id ℝ Space from rfl,norm_smul,
      Real.norm_of_nonneg (pow_nonneg hXp.le _)]
    exact mul_le_of_le_one_right (pow_nonneg hXp.le _) norm_id_le
  have hT (n : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ n χ x‖ ≤ C*(C*X^1000)^n*(n.factorial:ℝ)^2 := by
    rw [show χ = SpatialCutoff.χ₀ ∘ L from rfl,
      L.iteratedFDeriv_comp_right SpatialCutoff.cutoff_gevrey.smooth x
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)]
    have h := (iteratedFDeriv ℝ n SpatialCutoff.χ₀ (L x)).norm_compContinuousLinearMap_le (fun _ => L)
    simp only [prod_const,card_univ,Fintype.card_fin] at h
    refine h.trans ((mul_le_mul (hCut n (L x)) (pow_le_pow_left₀ (norm_nonneg _) hLn _)
      (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq ?_)
    rw [pow_succ,mul_pow]
    ring
  have hSup (l : List (Fin 3)) (x : Space) :
      ‖orderedDerivative (l.map axis) χ x‖ ≤ C*(C*X^1000)^l.length*(l.length.factorial:ℝ)^2 := by
    have h := orderedDerivative_norm_le_of_tensor_bound hχ _ hT (l.map axis) x
    have hOne : (∏ i : Fin (l.map axis).length, ‖(l.map axis).get i‖) = (1:ℝ) := by
      apply Finset.prod_eq_one
      intro i _
      obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.get_mem _ i)
      rw [← hj]
      simp [axis,PiLp.norm_single]
    simpa only [hOne,mul_one,List.length_map] using h
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKχ : tsupport χ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have hx₁ : 1 < ‖x‖ := by simpa only [K,Metric.mem_closedBall,dist_zero_right,not_le] using hn
    have hLX : ‖L x‖ ≥ ‖x‖ := by
      change ‖X^1000 • x‖ ≥ ‖x‖
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hXp.le _)]
      exact le_mul_of_one_le_left (norm_nonneg x) (one_le_pow₀ hX₁)
    have hcut := SpatialCutoff.cutoff_support (subset_tsupport SpatialCutoff.χ₀
      (show L x ∈ Function.support SpatialCutoff.χ₀ from hx))
    exact (not_lt_of_ge ((by norm_num : (1:ℝ)/2 ≤ 1).trans (hx₁.le.trans hLX)))
      (by simpa only [Metric.mem_ball,dist_zero_right] using hcut)
  have hDerivSupp (l : List Space) : tsupport (orderedDerivative l χ) ⊆ tsupport χ := by
    induction l with
    | nil => exact Set.Subset.rfl
    | cons d l ih => exact (tsupport_fderiv_apply_subset ℝ d).trans ih
  have hχL2 : SpatialGevreyL2 χ (V*C) (C*X^1000) := by
    intro l D
    let M := C*(C*X^1000)^l.length*(l.length.factorial:ℝ)^2
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hDs : ContDiff ℝ ∞ D := contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ _ hχ.contDiffOn)
    have hDSupp : tsupport D ⊆ K :=
      (hDerivSupp _).trans hKχ
    have hF : HasCompactSupport D := hK.of_isClosed_subset (isClosed_tsupport _) hDSupp
    have hMem : MemLp D 2 (volume : Measure Space) :=
      hDs.continuous.memLp_of_hasCompactSupport hF
    refine ⟨hMem,?_⟩
    rw [← toReal_eLpNorm hMem.1,
      ← eLpNorm_restrict_eq_of_support_subset ((subset_tsupport D).trans hDSupp)]
    have hh := eLpNorm_le_of_ae_bound (p := 2) (μ := (volume : Measure Space).restrict K)
      (Eventually.of_forall (hSup l))
    have hK₁ : (volume K)^(1/2:ℝ) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.measure_lt_top.ne).ne
    rw [Measure.restrict_apply_univ,ENNReal.toReal_ofNat,← one_div] at hh
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hK₁ ENNReal.ofReal_ne_top) hh
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM] at ht
    exact ht.trans_eq (by dsimp only [V,M]; ring)
  let h := μ*(X^10)⁻¹
  let F := h • P
  have hₕ : 0 ≤ h := mul_nonneg hμ (inv_nonneg.mpr (pow_nonneg hXp.le _))
  have hμ₀ : h ≤ μ := mul_le_of_le_one_right hμ (inv_le_one_of_one_le₀ (one_le_pow₀ hX₁))
  have hf := hχL2.postcomp hχ F
  have hf₁ : ‖F‖*(V*C) ≤ A*μ := by
    rw [show F = h • P from rfl,norm_smul,Real.norm_of_nonneg hₕ]
    have he : (h*‖P‖)*(V*C) ≤ μ*(‖P‖*(V*C)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hμ₀ (by positivity)
    exact he.trans (by
      rw [mul_comm μ]
      apply mul_le_mul_of_nonneg_right _ hμ
      dsimp only [A]
      calc
        _ = ‖P‖*V*C := by ring
        _ ≤ _ := le_add_of_nonneg_left zero_le_one)
  have hEq : (F : ℝ → Space) ∘ χ =
      fun x => (μ*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • x)) • axis 1 := by
    funext x
    change h • (χ x • axis 1) = (h*χ x) • axis 1
    rw [smul_smul]
  rw [← hEq]
  exact spatialGevreyL2_mono (by positivity) (by positivity) hf₁ le_rfl hf

end ChaplyginBlowup.Seed
