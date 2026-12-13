import ChaplyginBlowup.ConjugatingWeight
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Exact radial moments for the majorant used in the outer iteration.
This is the same function of the spatial radius used to bound the inverse
conjugating weight and the sharp ball cutoff in the manuscript. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

def radialPowerEnvelope (a R r : ℝ) : ℝ :=
  (max 1 (r/R))^(-a)

theorem radialPowerEnvelope_pos (a R r : ℝ) : 0 < radialPowerEnvelope a R r :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _

theorem radialPowerEnvelope_continuous (a R : ℝ) : Continuous (radialPowerEnvelope a R) :=
  (continuous_const.max (continuous_id.div_const R)).rpow_const
    (fun _ => Or.inl (zero_lt_one.trans_le (le_max_left _ _)).ne')

theorem radialPowerEnvelope_antitone {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) :
    Antitone (radialPowerEnvelope a R) := by
  intro r s hrs
  exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (le_max_left _ _))
    (max_le_max le_rfl (div_le_div_of_nonneg_right hrs hR.le)) (neg_nonpos.mpr ha)

theorem inverse_conjugatingWeight_le_radialPowerEnvelope {a R : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (x : Space) :
    (conjugatingWeight a R x)⁻¹ ≤ radialPowerEnvelope a R ‖x‖ := by
  let k := max 1 (‖x‖/R)
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
  have hQ : k^2 ≤ 1+‖x‖^2/R^2 := by
    simp only [k,max_def]
    split_ifs <;> rw [← div_pow] <;> nlinarith only [sq_nonneg (‖x‖/R)]
  have hn : -(a/2) ≤ 0 := by linarith
  have h := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hk) hQ hn
  have hkPow : (k^(2:ℕ))^(-(a/2)) = k^(-a) := by
    rw [← Real.rpow_natCast k 2,← Real.rpow_mul hk.le]
    congr 1
    push_cast
    ring
  rw [hkPow,Real.rpow_neg (show 0 ≤ 1+‖x‖^2/R^2 by positivity)] at h
  exact h

set_option maxHeartbeats 5800000 in
theorem radialPowerEnvelope_moment {a R p : ℝ} (hR : 0 < R)
    (hap : 1 < a*p) :
    let f (r : ℝ) := (radialPowerEnvelope a R r)^p
    IntegrableOn f (Ioi (0:ℝ)) ∧
      (∫ r in Ioi (0:ℝ), f r) = R*(1+(a*p-1)⁻¹) := by
  intro f
  let e := -(a*p)
  have he : e < -1 := by dsimp only [e]; linarith
  have hf (r : ℝ) : f r = (max 1 (r/R))^e := by
    rw [show e = (-a)*p by dsimp only [e]; ring,Real.rpow_mul (zero_le_one.trans (le_max_left _ _))]
    rfl
  have h₁ : EqOn f (fun _ => 1) (Ioc 0 R) := by
    intro r hr
    have hb : r/R ≤ 1 := (div_le_one hR).2 hr.2
    rw [hf,max_eq_left hb,Real.one_rpow]
  have h₂ : EqOn f (fun r => R^(-e)*r^e) (Ioi R) := by
    intro r hr
    have h₀ : 0 < r := hR.trans (mem_Ioi.mp hr)
    have hb : 1 ≤ r/R := (one_le_div hR).2 hr.le
    change f r = R^(-e)*r^e
    rw [hf,max_eq_right hb,Real.div_rpow h₀.le hR.le,div_eq_mul_inv,
      show R^(-e) = (R^e)⁻¹ from Real.rpow_neg hR.le e,mul_comm]
  have hI₁ : IntegrableOn f (Ioc 0 R) :=
    (integrableOn_const (by simp [Real.volume_Ioc]) :
      IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 R)).congr_fun h₁.symm measurableSet_Ioc
  have hI₂ : IntegrableOn f (Ioi R) := by
    have hInt : IntegrableOn (fun r => R^(-e)*r^e) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt he hR).const_mul _
    exact hInt.congr_fun h₂.symm measurableSet_Ioi
  have hI : Ioc 0 R ∪ Ioi R = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi hR.le
  have hMass : (∫ r in Ioc 0 R, f r) = R := by
    rw [setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_const,measureReal_def,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal hR.le,smul_eq_mul,mul_one]
  have hTail : (∫ r in Ioi R, f r) = R/(a*p-1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi h₂,integral_const_mul,integral_Ioi_rpow_of_lt he hR]
    calc
      _ = -(R^(-e)*R^(e+1))/(e+1) := by ring
      _ = _ := by
        rw [← Real.rpow_add hR,show -e+(e+1)=1 by ring,Real.rpow_one,
          show e+1 = -(a*p-1) by dsimp only [e]; ring,div_neg_eq_neg_div,neg_div,neg_neg]
  refine ⟨hI ▸ hI₁.union hI₂,?_⟩
  rw [← hI,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI₁ hI₂,hMass,hTail]
  ring

theorem eLpNorm_radialPowerEnvelope {a R : ℝ} {p : ℝ≥0∞} (hR : 0 < R)
    (hp : 0 < p.toReal) (hap : 1 < a*p.toReal) :
    eLpNorm (radialPowerEnvelope a R) p (volume.restrict (Ioi (0:ℝ))) =
      ENNReal.ofReal ((R*(1+(a*p.toReal-1)⁻¹))^(1/p.toReal)) := by
  obtain ⟨hi,he⟩ := radialPowerEnvelope_moment hR hap
  have h₀ : p ≠ 0 := fun h => by simp [h] at hp
  have hTop : p ≠ ⊤ := fun h => by simp [h] at hp
  have hE : (∫⁻ r in Ioi (0:ℝ), ‖radialPowerEnvelope a R r‖ₑ^p.toReal) =
      ENNReal.ofReal (R*(1+(a*p.toReal-1)⁻¹)) := by
    rw [← he,ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun r => Real.rpow_nonneg (radialPowerEnvelope_pos a R r).le _)]
    apply lintegral_congr
    intro r
    rw [Real.enorm_of_nonneg (radialPowerEnvelope_pos a R r).le,
      ENNReal.ofReal_rpow_of_nonneg (radialPowerEnvelope_pos a R r).le hp.le]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ hTop,hE,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp.le)]

theorem indicator_ball_le_radialPowerEnvelope (a : ℝ) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    (Iio R).indicator (fun _ => (1:ℝ)) r ≤ radialPowerEnvelope a R r := by
  by_cases hr : r ∈ Iio R
  · rw [indicator_of_mem hr,radialPowerEnvelope,
      max_eq_left ((div_le_one hR).2 (mem_Iio.mp hr).le),Real.one_rpow]
  · rw [indicator_of_notMem hr]
    exact (radialPowerEnvelope_pos a R r).le

theorem eLpNorm_radialPowerEnvelope_sum {A : Type*} (s : Finset A) {a : ℝ} {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp : 0 < p.toReal) (hap : 1 < a*p.toReal) (d R : A → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hR : ∀ i ∈ s, 0 < R i) :
    eLpNorm (∑ i ∈ s, d i • radialPowerEnvelope a (R i)) p (volume.restrict (Ioi (0:ℝ))) ≤
      ENNReal.ofReal (((1+(a*p.toReal-1)⁻¹)^(1/p.toReal))*
        (∑ i ∈ s, d i*(R i)^(1/p.toReal))) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let C := (1+(a*p.toReal-1)⁻¹)^(1/p.toReal)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hTerm (i : A) (hi : i ∈ s) :
      eLpNorm (d i • radialPowerEnvelope a (R i)) p μ =
        ENNReal.ofReal (C*(d i*(R i)^(1/p.toReal))) := by
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (hd i hi),eLpNorm_radialPowerEnvelope (hR i hi) hp hap,
      ← ENNReal.ofReal_mul (hd i hi),Real.mul_rpow (hR i hi).le (by positivity)]
    congr 1
    dsimp only [C]
    ring
  apply (eLpNorm_sum_le (fun i _ => ((radialPowerEnvelope_continuous a (R i)).const_smul (d i)).aestronglyMeasurable)
    hp₁).trans
  change ∑ i ∈ s, eLpNorm (d i • radialPowerEnvelope a (R i)) p μ ≤
    ENNReal.ofReal (C*(∑ i ∈ s, d i*(R i)^(1/p.toReal)))
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg hC
    (mul_nonneg (hd i hi) (Real.rpow_nonneg (hR i hi).le _)))]
  exact Finset.sum_le_sum fun i hi => (hTerm i hi).le

end ChaplyginBlowup.Acoustic
