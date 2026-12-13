import ChaplyginBlowup.SeedWeightedSpatialJets
import ChaplyginBlowup.L2MeasureComparison

/-! The same spatial fields are used at a new packet radius in the
proof of eq:round7-relaxed-array-bound. The radius comparison costs
one scalar factor for both the weighted spatial norm and pointwise bound. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

theorem conjugatingWeight_le_of_new_radius {a R Rold : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (hOld : 0 < Rold) (x : Space) :
    conjugatingWeight a R x ≤ (max 1 (Rold/R))^a * conjugatingWeight a Rold x := by
  let k := max 1 (Rold/R)
  have hk : 1 ≤ k := le_max_left _ _
  have hk₀ := zero_le_one.trans hk
  have hBase : 1+‖x‖^2/R^2 ≤ k^2*(1+‖x‖^2/Rold^2) := by
    have hIdentity : ‖x‖^2/R^2 = (Rold/R)^2*(‖x‖^2/Rold^2) := by
      field_simp [hR.ne',hOld.ne']
    rw [hIdentity,mul_add,mul_one]
    exact add_le_add (one_le_pow₀ hk) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hOld.le hR.le) (le_max_right (1:ℝ) (Rold/R)) 2) (by positivity))
  unfold conjugatingWeight
  refine (Real.rpow_le_rpow (by positivity) hBase (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (sq_nonneg k) (by positivity),← Real.rpow_two,
    ← Real.rpow_mul hk₀,show (2:ℝ)*(a/2) = a by ring]

theorem WeightedSpatialJets.change_radius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R Rold A r H : ℝ} {F : Space → E}
    (ha : 0 ≤ a) (hR : 0 < R) (hOld : 0 < Rold)
    (h : WeightedSpatialJets a Rold A r H F) :
    WeightedSpatialJets a R A r ((max 1 (Rold/R))^a*H) F := by
  let k : ℝ := (max 1 (Rold/R))^a
  have hk : 1 ≤ k := Real.one_le_rpow (le_max_left _ _) ha
  have hk₀ := zero_le_one.trans hk
  let μ := densityMeasure fun x => conjugatingWeight a Rold x^2
  let ν := densityMeasure fun x => conjugatingWeight a R x^2
  have hCompare : ν ≤ ENNReal.ofReal (k^2) • μ := by
    dsimp only [μ,ν,densityMeasure]
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    refine Eventually.of_forall fun x : Space => ?_
    change ENNReal.ofReal (conjugatingWeight a R x^2) ≤
      ENNReal.ofReal (k^2)*ENNReal.ofReal (conjugatingWeight a Rold x^2)
    rw [← ENNReal.ofReal_mul (sq_nonneg k),← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (conjugatingWeight_pos a R x).le
      (conjugatingWeight_le_of_new_radius ha hR hOld x) 2)
  intro m
  let U := iteratedFDeriv ℝ m F
  obtain ⟨mem,cap,point⟩ := h m
  have hMem : MemLp U 2 ν := (mem.smul_measure ENNReal.ofReal_ne_top).mono_measure hCompare
  have size : lpNorm U 2 ν ≤ k*lpNorm U 2 μ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk₀ lpNorm_nonneg)).mp
    rw [ofReal_lpNorm hMem,ENNReal.ofReal_mul hk₀,ofReal_lpNorm mem]
    calc
      _ ≤ eLpNorm U 2 (ENNReal.ofReal (k^2) • μ) := eLpNorm_mono_measure _ hCompare
      _ = _ := by
        rw [eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul]
        have exp : ((1/2:ℝ≥0∞).toReal) = (1:ℝ)/2 := by norm_num
        rw [exp,ENNReal.ofReal_rpow_of_nonneg (sq_nonneg k) (by norm_num),
          ← Real.sqrt_eq_rpow,Real.sqrt_sq hk₀]
  refine ⟨hMem,size.trans ((mul_le_mul_of_nonneg_left cap hk₀).trans_eq (mul_assoc _ _ _).symm),?_⟩
  intro x
  calc
    _ ≤ (k*conjugatingWeight a Rold x)*‖U x‖ :=
      mul_le_mul_of_nonneg_right (conjugatingWeight_le_of_new_radius ha hR hOld x) (norm_nonneg _)
    _ = k*(conjugatingWeight a Rold x*‖U x‖) := mul_assoc _ _ _
    _ ≤ (k*H)*weight m A r := (mul_le_mul_of_nonneg_left (point x) hk₀).trans_eq (mul_assoc _ _ _).symm

end ChaplyginBlowup.Seed
