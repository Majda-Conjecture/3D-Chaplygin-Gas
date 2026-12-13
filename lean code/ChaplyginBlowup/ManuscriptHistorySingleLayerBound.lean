import ChaplyginBlowup.ManuscriptNewtonHistoryTrace

/-! The earlier interval sees the leading oscillation, the mean, and
the exact correction in the same physical Sobolev norm. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem history_three_terms_le_inv_frequency {f A B C : ℝ} (hf : 4 ≤ f)
    (hA : A ≤ f^(-2:ℝ)) (hB : B ≤ f^(-7/4:ℝ)) (hC : C ≤ f^(-3:ℝ)) :
    A+B+C ≤ f⁻¹ := by
  have hf₁ : 1 ≤ f := (by norm_num : (1:ℝ) ≤ 4).trans hf
  have hf₀ : 0 < f := zero_lt_one.trans_le hf₁
  have hInv : f⁻¹ ≤ 1/4 := (inv_anti₀ (by norm_num : (0:ℝ) < 4) hf).trans_eq (by norm_num)
  have hInv₀ : 0 ≤ f⁻¹ := inv_nonneg.mpr hf₀.le
  have hSqrt : f^(-(1/2):ℝ) ≤ 1/2 := calc
    _ ≤ (4:ℝ)^(-(1/2):ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hf (by norm_num)
    _ = _ := by
      have h := Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
      rw [show (4:ℝ) = 2^2 by norm_num,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,h]
      norm_num
  have hA' : A ≤ (1/4)*f⁻¹ := hA.trans (calc
    _ = f⁻¹*f⁻¹ := by
      rw [show (-2:ℝ) = -1+(-1) by norm_num,Real.rpow_add hf₀,Real.rpow_neg_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hInv hInv₀)
  have hB' : B ≤ (1/2)*f⁻¹ := hB.trans (calc
    _ = f^(-3/4:ℝ)*f⁻¹ := by
      rw [show (-7/4:ℝ) = -3/4+(-1) by norm_num,Real.rpow_add hf₀,Real.rpow_neg_one]
    _ ≤ f^(-(1/2):ℝ)*f⁻¹ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hf₁ (by norm_num)) hInv₀
    _ ≤ _ := mul_le_mul_of_nonneg_right hSqrt hInv₀)
  have hC' : C ≤ (1/16)*f⁻¹ := hC.trans (calc
    _ = (f⁻¹*f⁻¹)*f⁻¹ := by
      rw [show (-3:ℝ) = (-1+(-1))+(-1) by norm_num,Real.rpow_add hf₀,
        Real.rpow_add hf₀,Real.rpow_neg_one]
    _ ≤ ((1/4)*(1/4))*f⁻¹ := mul_le_mul_of_nonneg_right
      (mul_le_mul hInv hInv hInv₀ (by norm_num)) hInv₀
    _ = _ := by ring)
  linarith only [hA',hB',hC',hInv₀]

set_option maxHeartbeats 18000000 in
theorem exists_manuscriptHistorySingleLayerBound
    {S T a R f leading mean : ℝ} (hS : 0 ≤ S) (hST : S ≤ T)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 4 ≤ f) (m : ℕ)
    (old : Icc (0:ℝ) S → Space → AcousticFibre)
    (approx updated : Icc (0:ℝ) T → Space → AcousticFibre)
    (A : List Space → Trace S EnergySpace) (U : List Space → Trace T EnergySpace)
    (hA : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => A l t))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    let j (t : Icc (0:ℝ) S) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
    let L := (2:ℝ)^(m+1)*(2:ℝ)^m
    let W := (2:ℝ)^(2*m)*(2:ℝ)^(4*(m+1)^3)
    (∀ t, (A [] t : Space → AcousticFibre) =ᵐ[volume] fun x => approx (j t) x-old t x) →
    (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (updated t x-approx t x)) →
    ‖spatialSobolevTraceSize A m‖ ≤ leading+mean →
    L*leading ≤ f^(-2:ℝ) → L*mean ≤ f^(-7/4:ℝ) →
    L*(W*‖spatialSobolevTraceSize U m‖) ≤ f^(-3:ℝ) →
    ∃ (B : List Space → Trace S (HilbertSpatialL2 ℝ))
      (V : List Space → Trace S (HilbertSpatialL2 Space)),
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => B l t)) ∧
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t)) ∧
      (∀ t, (B [] t : Space → ℝ) =ᵐ[volume] fun x => (updated (j t) x-old t x).fst) ∧
      (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => (updated (j t) x-old t x).snd) ∧
      ‖spatialSobolevTraceSize B m‖+‖spatialSobolevTraceSize V m‖ ≤ f⁻¹ := by
  intro j L W hA₀ hU₀ hApprox hLead hMean hCorr
  obtain ⟨Z,hZ,hZ₀,hZnorm⟩ :=
    exists_manuscriptNewtonHistoryTrace_of_weighted_correction hS hST ha ha' hR old approx updated A U
      hA hU hA₀ hU₀
  obtain ⟨B,V,hB,hV,hB₀,hV₀,hSplit⟩ :=
    exists_soundHistory_componentTraces Z hZ (fun t x => updated (j t) x-old t x) hZ₀
  refine ⟨B,V,hB,hV,hB₀,hV₀,?_⟩
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  calc
    _ ≤ (2:ℝ)^(m+1)*‖spatialSobolevTraceSize Z m‖ := hSplit m
    _ ≤ L*(‖spatialSobolevTraceSize A m‖+W*‖spatialSobolevTraceSize U m‖) := by
      dsimp only [L]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hZnorm m) (by positivity)
    _ ≤ L*(leading+mean+W*‖spatialSobolevTraceSize U m‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hApprox le_rfl) hL
    _ = L*leading+L*mean+L*(W*‖spatialSobolevTraceSize U m‖) := by ring
    _ ≤ _ := history_three_terms_le_inv_frequency hf hLead hMean hCorr

end ChaplyginBlowup.Acoustic
