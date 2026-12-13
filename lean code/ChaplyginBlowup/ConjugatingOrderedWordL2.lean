import ChaplyginBlowup.ConjugatingWeightReciprocalRelative
import ChaplyginBlowup.ProfileMixedWordBilinearWeight
import ChaplyginBlowup.WeightedAdjacentNorms

/-! Move the physical density inside the actual differentiated field.
The spatial Leibniz terms preserve the original order and the radius. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem memLp_and_lpNorm_weight_smul_eq_density_two {w : Space → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 ≤ w x) {f : Space → E} (hf : Continuous f)
    (h : MemLp f 2 (densityMeasure fun x => (w x)^2)) :
    MemLp (fun x => w x • f x) 2 volume ∧
      lpNorm (fun x => w x • f x) 2 volume = lpNorm f 2 (densityMeasure fun x => (w x)^2) := by
  have hρ : Measurable (fun x => ENNReal.ofReal ((w x)^2)) :=
    ENNReal.measurable_ofReal.comp (hw.pow 2).measurable
  have he : eLpNorm (fun x => w x • f x) 2 volume =
      eLpNorm f 2 (densityMeasure fun x => (w x)^2) := by
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤),ENNReal.toReal_ofNat,ENNReal.rpow_two]
    apply congrArg (fun n : ℝ≥0∞ => n^(1/(2:ℝ)))
    change (∫⁻ x, ‖w x • f x‖ₑ^(2:ℕ)) =
      ∫⁻ x, ‖f x‖ₑ^(2:ℕ) ∂volume.withDensity (fun x => ENNReal.ofReal ((w x)^2))
    rw [lintegral_withDensity_eq_lintegral_mul volume hρ (hf.enorm.measurable.pow_const (2:ℕ))]
    apply lintegral_congr
    intro x
    simp only [enorm_smul,Real.enorm_of_nonneg (hpos x),mul_pow,Pi.mul_apply,ENNReal.ofReal_pow (hpos x)]
  have hMeas : AEStronglyMeasurable (fun x => w x • f x) (volume : Measure Space) :=
    (hw.smul hf).aestronglyMeasurable
  exact ⟨⟨hMeas,he.trans_lt h.eLpNorm_lt_top⟩,
    by rw [← toReal_eLpNorm hMeas,← toReal_eLpNorm h.aestronglyMeasurable,he]⟩

set_option maxHeartbeats 2900000 in
theorem norm_orderedWordJet_conjugatingWeight_le_relativeWeight
    {a R A r : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hA : 33 ≤ A) (hr : 1 ≤ r)
    (m : ℕ) (x : Space) :
    ‖orderedWordJet axis (conjugatingWeight a R) x m‖ ≤
      conjugatingWeight a R x * weight m A r := by
  let χ := conjugatingWeight a R
  have hχ := (conjugatingWeight_pos a R x).le
  by_cases hm : m = 0
  · subst m
    simp [orderedWordJet,orderedDerivative,PiLp.norm_eq_of_L2,weight,Real.norm_of_nonneg hχ,
      Real.sqrt_sq_eq_abs,abs_of_nonneg hχ]
  let B := (2:ℝ)^(4*(m+1)^3)*χ x
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hNorm : ‖orderedWordJet axis χ x m‖ ≤ (2:ℝ)^m * B := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hB)).mp
    calc
      _ = ∑ w : Fin m → Fin 3, ‖orderedDerivative ((List.ofFn w).map axis) χ x‖^2 := by
        simp only [PiLp.norm_sq_eq_of_L2,orderedWordJet,List.map_ofFn]
      _ ≤ ∑ _w : Fin m → Fin 3, B^2 := by
        apply sum_le_sum
        intro w _
        have he := norm_orderedDerivative_conjugatingWeight_relative_le ha hR m (List.ofFn w) (by simp) x
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [B,χ,Real.norm_of_nonneg hχ] using he) 2
      _ = (3:ℝ)^m * B^2 := by
        simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      _ ≤ (4:ℝ)^m * B^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (sq_nonneg _)
      _ = ((2:ℝ)^m)^2 * B^2 := by
        have hp : ((2:ℝ)^m)^2 = (4:ℝ)^m := by
          rw [← pow_mul,Nat.mul_comm m 2,pow_mul]
          norm_num
        rw [hp]
      _ = ((2:ℝ)^m * B)^2 := (mul_pow _ _ _).symm
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hCube : ((m:ℝ)+1)^3 ≤ 8*(m:ℝ)^3 := by
    calc
      _ ≤ (2*(m:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hm₁]) 3
      _ = _ := by ring
  have h₁ : (m:ℝ) ≤ (m:ℝ)^16 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hm₁ (show (1:ℕ) ≤ 16 by decide))
  have h₃ : (m:ℝ)^3 ≤ (m:ℝ)^16 := pow_le_pow_right₀ hm₁ (by decide)
  let d : ℕ := m+4*(m+1)^3
  have he : (d : ℝ) ≤ A*(m:ℝ)^16 := by
    dsimp only [d]
    push_cast
    have hh := mul_le_mul_of_nonneg_right hA (pow_nonneg (show (0:ℝ) ≤ m by positivity) 16)
    nlinarith only [hCube,h₁,h₃,hh]
  have hTwo : (2:ℝ) ≤ Real.exp 1 := by
    convert Real.add_one_le_exp (1:ℝ) using 1 <;> norm_num
  have hExp : (2:ℝ)^d ≤ Real.exp (A*(m:ℝ)^16) := by
    calc
      _ ≤ (Real.exp 1)^d := pow_le_pow_left₀ (by norm_num) hTwo _
      _ = Real.exp (d : ℝ) := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr he
  have hPre : 1 ≤ r^m * (m.factorial:ℝ)^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hr) (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos m))
  refine hNorm.trans ?_
  calc
    (2:ℝ)^m*B = χ x*(2:ℝ)^(m+4*(m+1)^3) := by rw [pow_add]; dsimp only [B]; ring
    _ ≤ χ x * Real.exp (A*(m:ℝ)^16) := mul_le_mul_of_nonneg_left hExp hχ
    _ ≤ χ x * weight m A r := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.exp_pos _).le hPre) hχ

set_option maxHeartbeats 6500000 in
/-- Conjugate the actual spatial function at a fixed closed time. The
time count and any earlier derivative offset are carried in the input. -/
theorem memLp_and_lpNorm_conjugated_orderedWordJet_le_totalWeight
    {a R A r C : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hC : 0 ≤ C)
    {u : Space → E} (hu : ContDiff ℝ ∞ u) (m k o : ℕ) :
    let χ := conjugatingWeight a R
    let μ := densityMeasure (fun x => (χ x)^2)
    let U (i : ℕ) (x : Space) := orderedWordJet axis u x i
    (∀ i ≤ m, MemLp (U i) 2 μ ∧ lpNorm (U i) 2 μ ≤ C * weight (i+k+o) A r) →
    let W (x : Space) := orderedWordJet axis (fun y => χ y • u y) x m
    MemLp W 2 volume ∧ lpNorm W 2 volume ≤ 3*C*weight (m+k+o) (max A 33) r := by
  intro χ μ U hU W
  let A' := max A 33
  let L : ℝ →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ E)
  let B := L ∘ χ
  let J (i : ℕ) (x : Space) := χ x • U i x
  let b (i : ℕ) := weight i A' r
  have hχ₀ (x : Space) : 0 ≤ χ x := (conjugatingWeight_pos a R x).le
  have hχ : ContDiff ℝ ∞ χ := conjugatingWeight_contDiff a R
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun s => by
    change ‖s • ContinuousLinearMap.id ℝ E‖ ≤ _
    rw [norm_smul,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have hB : ContDiff ℝ ∞ B := L.contDiff.comp hχ
  have hB₀ (x : Space) : ‖B x‖ ≤ χ x := by
    refine (L.le_opNorm (χ x)).trans ?_
    rw [Real.norm_of_nonneg (hχ₀ x)]
    exact mul_le_of_le_one_left (hχ₀ x) hL
  have hBJet (i : ℕ) (x : Space) : ‖orderedWordJet axis B x i‖ ≤ χ x * b i :=
    (norm_orderedWordJet_map_le axis L hχ i x).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
        (norm_orderedWordJet_conjugatingWeight_le_relativeWeight ha hR (le_max_right _ _) hr i x))
  have hA' : 0 ≤ A' := hA.trans (le_max_left _ _)
  have hr' : 0 ≤ r := zero_le_one.trans hr
  have hb (i : ℕ) : 0 ≤ b i := by dsimp only [b,weight]; positivity
  have hJ (i : ℕ) (hi : i ≤ m) : MemLp (J i) 2 volume ∧
      lpNorm (J i) 2 volume ≤ C*weight (i+k+o) A' r := by
    have hc : Continuous (U i) := by
      simpa only [one_smul] using continuous_orderedWordJet_smul axis 1 hu i
    obtain ⟨hm,he⟩ := memLp_and_lpNorm_weight_smul_eq_density_two hχ.continuous hχ₀ hc (hU i hi).1
    refine ⟨hm,he.trans_le ((hU i hi).2.trans (mul_le_mul_of_nonneg_left ?_ hC))⟩
    unfold weight
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (by positivity)
  have hW : AEStronglyMeasurable W volume := by
    have hχu : ContDiff ℝ ∞ (fun y : Space => χ y • u y) := hχ.smul hu
    have hc : Continuous W := by
      simpa only [W,one_smul] using continuous_orderedWordJet_smul axis 1 hχu m
    exact hc.aestronglyMeasurable
  have hPoint (x : Space) : ‖W x‖ ≤ ‖J m x‖ + ∑ i ∈ range m,
      ((m.choose (i+1):ℝ)*b (i+1))*‖J (m-(i+1)) x‖ := by
    have he : (fun y => B y (u y)) = fun y => χ y • u y := rfl
    have h := norm_smul_orderedWordJet_clm_apply_le isOpen_univ (mem_univ x)
      axis B u hB.contDiffOn hu.contDiffOn 1 m
    rw [he,one_smul] at h
    refine h.trans (add_le_add ?_ (sum_le_sum fun i _ => ?_))
    · simpa only [J,norm_smul,Real.norm_of_nonneg (hχ₀ x),one_smul] using
        mul_le_mul_of_nonneg_right (hB₀ x) (norm_nonneg (U m x))
    · calc
        _ ≤ ((m.choose (i+1):ℝ)*(χ x*b (i+1)))*‖U (m-(i+1)) x‖ := by
          simpa only [one_smul] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hBJet (i+1) x) (Nat.cast_nonneg _))
            (norm_nonneg (U (m-(i+1)) x))
        _ = _ := by simp only [J,norm_smul,Real.norm_of_nonneg (hχ₀ x)]; ring
  obtain ⟨hMem,hBound⟩ := memLp_and_lpNorm_le_of_orderedLeibniz (by norm_num : (1:ℝ≥0∞) ≤ 2)
    m W (J m) J b hW (hJ m le_rfl).1 (fun i hi => (hJ i hi.le).1) hb hPoint
  refine ⟨hMem,hBound.trans ?_⟩
  let term (i : ℕ) := (m.choose i:ℝ)*b i*(C*weight (m-i+k+o) A' r)
  have hTerms : lpNorm (J m) 2 volume + ∑ i ∈ range m,
      ((m.choose (i+1):ℝ)*b (i+1))*lpNorm (J (m-(i+1))) 2 volume ≤
      ∑ i ∈ range (m+1), term i := by
    rw [sum_range_succ']
    have hZero : term 0 = C*weight (m+k+o) A' r := by simp [term,b,weight]
    rw [hZero]
    refine (add_le_add (hJ m le_rfl).2 (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hJ _ (Nat.sub_le _ _)).2
        (mul_nonneg (Nat.cast_nonneg _) (hb _)))).trans_eq (add_comm _ _)
  refine hTerms.trans ?_
  have hSplit := sum_mixedLeibniz_split_weights_le hA' hr' m k 0 0 o (Nat.zero_le _)
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,add_zero,Nat.sub_zero] at hSplit
  calc
    _ = C * ∑ i ∈ range (m+1), (m.choose i:ℝ)*weight i A' r*weight (m-i+k+o) A' r := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by dsimp only [term,b]; ring
    _ ≤ C * (3 * weight (m+k+o) A' r) := mul_le_mul_of_nonneg_left hSplit hC
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
