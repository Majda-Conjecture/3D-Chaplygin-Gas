import ChaplyginBlowup.SeedInitialDensityComposition
import ChaplyginBlowup.SeedInitialPhaseSobolev

/-! The reciprocal density has the same initial Sobolev frequency
power as the sound-speed profile. The reciprocal is composed before
taking the actual initial phase trace. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

theorem exists_hsSq_initialDensityGraph_real_bound {p s L : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hL : 1 ≤ L) (m : ℕ) (hsm : s < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {freq B : ℝ}, 1 ≤ freq → 0 ≤ B →
      ∀ {q : Space × ℝ → ℝ}, ContDiff ℝ ∞ q →
      (∀ x θ, |q (x,θ)| ≤ 1/2) →
      (∀ x, Function.Periodic (fun θ => q (x,θ)) p) →
      (∃ K : Set Space, IsCompact K ∧ ∀ x θ, x ∉ K → q (x,θ) = 0) →
      (∀ k ≤ m+1, ∀ z, ‖iteratedFDeriv ℝ k q z‖ ≤ L) →
      (∀ k ≤ m+1, eLpNorm (iteratedFDeriv ℝ k q) 2
        ((volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))) ≤
          ENNReal.ofReal (B*(freq⁻¹)^2)) →
      (hsSq s (fun x => (1+q (x,freq*x 0))⁻¹-1))^(1/2:ℝ) ≤
        ENNReal.ofReal (C*B*freq^(s-2)) := by
  obtain ⟨D,hD,hDensity⟩ := exists_initialDensity_jet_l2_bound (m+1) hL
  obtain ⟨A,hA,hGraph⟩ := exists_hsSq_initialPhaseGraph_real_bound hp hs m hsm
  let C := Real.sqrt A*D
  have hC : 0 < C := mul_pos (Real.sqrt_pos.2 hA) hD
  refine ⟨C,hC,?_⟩
  intro freq B hfreq hB q hq hSmall hPeriod hSupp hSup hL2
  let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
  let R (z : Space × ℝ) := (1+q z)⁻¹-1
  have hFreq : 0 < freq := zero_lt_one.trans_le hfreq
  have hSize : 0 ≤ B*(freq⁻¹)^2 := mul_nonneg hB (sq_nonneg _)
  obtain ⟨hR,hRB⟩ := hDensity ν hSize hq (fun z => hSmall z.1 z.2) hSup hL2
  have hP (x : Space) : Function.Periodic (fun θ => R (x,θ)) p := by
    intro θ
    dsimp only [R]
    rw [show q (x,θ+p) = q (x,θ) from hPeriod x θ]
  have hK : ∃ K : Set Space, IsCompact K ∧ ∀ x θ, x ∉ K → R (x,θ) = 0 := by
    obtain ⟨K,hK,hZero⟩ := hSupp
    refine ⟨K,hK,fun x θ hx => ?_⟩
    simp only [R,hZero x θ hx,add_zero,inv_one,sub_self]
  have hβ : 0 ≤ D*(B*(freq⁻¹)^2) := mul_nonneg hD.le hSize
  have h := hGraph hfreq hβ hR hP hK hRB
  have hFreqSq : (freq^s)^2 = freq^(2*s) := by
    rw [← Real.rpow_mul_natCast hFreq.le]
    congr 1
    push_cast
    ring
  have hNeg : (freq⁻¹)^2 = freq^(-2:ℝ) := by
    rw [Real.rpow_neg hFreq.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,inv_pow]
  have hProd : (freq⁻¹)^2*freq^s = freq^(s-2) := by
    rw [hNeg,← Real.rpow_add hFreq]
    congr 1
    ring
  have hSquare : A*(D*(B*(freq⁻¹)^2))^2*freq^(2*s) = (C*B*freq^(s-2))^2 := by
    rw [← hFreqSq,← hProd]
    dsimp only [C]
    simp only [mul_pow,Real.sq_sqrt hA.le]
    ring
  have hNonneg : 0 ≤ C*B*freq^(s-2) :=
    mul_nonneg (mul_nonneg hC.le hB) (Real.rpow_nonneg hFreq.le _)
  change (hsSq s (fun x => R (x,freq*x 0)))^(1/2:ℝ) ≤ _
  rw [hSquare] at h
  have ha := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq hNonneg] at ha
  exact ha

end ChaplyginBlowup.Seed
