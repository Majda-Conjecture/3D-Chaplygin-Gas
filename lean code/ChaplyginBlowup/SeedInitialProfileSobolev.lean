import ChaplyginBlowup.SeedInitialPhaseSobolev
import ChaplyginBlowup.SobolevInitialTriangle

/-! The finite initial profile sum retains the leading inverse
frequency. In the manuscript this is the first velocity level and
the second sound-speed level. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

theorem exists_seedInitial_profileSeriesHs_le {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (m : ℕ) (hsm : s < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {freq B : ℝ}, 1 ≤ freq → 0 ≤ B →
      ∀ (k N : ℕ) (F : ℕ → Space × ℝ → ℝ),
      (∀ j, ContDiff ℝ ∞ (F j)) →
      (∀ j x, Function.Periodic (fun a => F j (x,a)) p) →
      (∀ j, ∃ K : Set Space, IsCompact K ∧ ∀ x a, x ∉ K → F j (x,a) = 0) →
      (∀ j ∈ Finset.Icc k N, ∀ n ≤ m+1, eLpNorm (iteratedFDeriv ℝ n (F j)) 2
        ((volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))) ≤ ENNReal.ofReal B) →
      (hsSq s (fun x => ∑ j ∈ Finset.Icc k N, (freq⁻¹)^j * F j (x,freq*x 0)))^(1/2:ℝ) ≤
        ENNReal.ofReal ((↑(Finset.Icc k N).card:ℝ)*(C*B*freq^(s-(k:ℝ)))) := by
  obtain ⟨C,hC,hGraph⟩ := exists_hsSq_initialPhaseGraph_real_bound hp hs m hsm
  refine ⟨Real.sqrt C,Real.sqrt_pos.2 hC,?_⟩
  intro freq B hFreq hB k N F hF hPeriod hSupport hJets
  have hP : 0 < freq := zero_lt_one.trans_le hFreq
  let G (j : ℕ) (x : Space) := F j (x,freq*x 0)
  let U (j : ℕ) (x : Space) := (freq⁻¹)^j*G j x
  have hG (j : ℕ) : ContDiff ℝ ∞ (G j) :=
    (hF j).comp (contDiff_id.prodMk ((contDiff_const (c := freq)).mul
      (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).contDiff))
  have hGc (j : ℕ) : HasCompactSupport (G j) := by
    obtain ⟨K,hK,hKzero⟩ := hSupport j
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (hKzero x (freq*x 0) hn)
  have hUc (j : ℕ) : HasCompactSupport (U j) :=
    (hGc j).mul_left (f := fun _ => (freq⁻¹)^j)
  have hU (j : ℕ) : ContDiff ℝ ∞ (U j) := (contDiff_const (c := (freq⁻¹)^j)).mul (hG j)
  let A := Real.sqrt C*B
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg C) hB
  have hFreq_sq : (freq^s)^2 = freq^(2*s) := by
    rw [← Real.rpow_mul_natCast hP.le]
    congr 1
    push_cast
    ring
  have hSquare : C*B^2*freq^(2*s) = (A*freq^s)^2 := by
    dsimp only [A]
    rw [mul_pow,mul_pow,Real.sq_sqrt hC.le,hFreq_sq]
  have hPower (j : ℕ) (hj : j ∈ Finset.Icc k N) : (freq⁻¹)^j*freq^s ≤ freq^(s-(k:ℝ)) := by
    have hkj : (k:ℝ) ≤ (j:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    rw [← Real.rpow_natCast,Real.inv_rpow hP.le,← Real.rpow_neg hP.le,← Real.rpow_add hP]
    exact Real.rpow_le_rpow_of_exponent_le hFreq (by linarith only [hkj])
  have hUnit (j : ℕ) (hj : j ∈ Finset.Icc k N) :
      (hsSq s (U j))^(1/2:ℝ) ≤ ENNReal.ofReal (A*freq^(s-(k:ℝ))) := by
    have hJ : hsSq s (G j) ≤ ENNReal.ofReal ((A*freq^s)^2) := by
      rw [← hSquare]
      exact hGraph hFreq hB (hF j) (hPeriod j) (hSupport j) (hJets j hj)
    have hPos : 0 ≤ A*freq^s := mul_nonneg hA (Real.rpow_nonneg hP.le _)
    have hNorm := ENNReal.rpow_le_rpow hJ (by norm_num : (0:ℝ) ≤ 1/2)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),← Real.sqrt_eq_rpow,Real.sqrt_sq hPos] at hNorm
    have hd : 0 ≤ (freq⁻¹)^j := pow_nonneg (inv_nonneg.mpr hP.le) _
    change (hsSq s (fun x => (freq⁻¹)^j*G j x))^(1/2:ℝ) ≤ _
    rw [hsSq_half_const_mul,abs_of_nonneg hd]
    refine (mul_le_mul' le_rfl hNorm).trans ?_
    rw [← ENNReal.ofReal_mul hd]
    apply ENNReal.ofReal_le_ofReal
    calc
      (freq⁻¹)^j*(A*freq^s) = A*((freq⁻¹)^j*freq^s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPower j hj) hA
  have hSum := (hsSq_half_finset_sum_le s (Finset.Icc k N) U hU hUc).2.2
  have he : (fun x => ∑ j ∈ Finset.Icc k N, (freq⁻¹)^j * F j (x,freq*x 0)) =
      (∑ j ∈ Finset.Icc k N, U j) := by
    funext x
    rw [Finset.sum_apply]
  rw [he]
  refine hSum.trans ((sum_le_sum hUnit).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end ChaplyginBlowup.Seed
