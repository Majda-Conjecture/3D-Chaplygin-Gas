import ChaplyginBlowup.NonlinearCoefficientComposition
import ChaplyginBlowup.SobolevTaylorIncrementL2
import ChaplyginBlowup.CompactInitialFourierSize

/-! The low-frequency remainder uses the counted composition estimate
on the same smoothed field, with the unweighted measure. -/

noncomputable section

open MeasureTheory Finset Set Filter
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

theorem exists_lowFrequencyComposition_fourier_bound (m : ℕ) {U A : ℝ}
    (hU : 1 ≤ U) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : ℝ → ℝ), ContDiff ℝ ∞ G → G 0 = 0 →
      (∀ x, ‖fderiv ℝ G x‖ ≤ A) → (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ A) →
      ∀ {u : Space → ℝ}, ContDiff ℝ ∞ u → MemLp u ∞ volume → lpNorm u ∞ volume ≤ U →
      ∀ {V : ℝ}, 0 ≤ V → (∀ k ≤ m, MemLp (iteratedFDeriv ℝ k u) 2 volume) →
      (∀ k ≤ m, lpNorm (iteratedFDeriv ℝ k u) 2 volume ≤ V) →
      ∃ x g : SpatialL2, (x : Space → ℂ) =ᵐ[volume] (fun y => (G (u y) : ℂ)) ∧
        IsWeightedTransform m x g ∧ ‖g‖ ≤ C*V := by
  let Ck (k : ℕ) := (Fintype.card (OrderedFinpartition k):ℝ)*A*(3:ℝ)^k*(2*(k:ℝ))^((k:ℝ)^2/2)*U^k
  have hCk (k : ℕ) : 0 ≤ Ck k := by dsimp only [Ck]; positivity [zero_le_one.trans hU]
  let C := A+∑ k ∈ range (m+1), Ck k
  have hC : 0 ≤ C := add_nonneg hA (sum_nonneg fun k _ => hCk k)
  refine ⟨(2:ℝ)^m*C,mul_nonneg (by positivity) hC,?_⟩
  intro G hG hG₀ hDG jets u hu hMemU hUSup V hV hMem hCap
  let w (_ : Space) : ℝ := 1
  have hVol : densityMeasure w = (volume : Measure Space) := by
    have e : (fun x : Space => ENNReal.ofReal (w x)) = (1 : Space → ℝ≥0∞) :=
      funext fun _ => ENNReal.ofReal_one
    rw [densityMeasure,e,withDensity_one]
  have hDw (i : Fin 3) (x : Space) : ‖directional (axis i) w x‖ ≤ 0*w x := by
    simp [directional,w]
  have hGC : ContDiff ℝ ∞ (G ∘ u) := hG.comp hu
  have hkC (k : ℕ) (hk : k ≤ m) : Ck k ≤ C :=
    (single_le_sum (f := Ck) (fun n _ => hCk n) (mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_add_of_nonneg_left hA)
  have tensor (k : ℕ) (hk : k ≤ m) :
      eLpNorm (iteratedFDeriv ℝ k (G ∘ u)) 2 (volume : Measure Space) ≤ ENNReal.ofReal (C*V) := by
    cases k with
    | zero =>
      have hm := hMem 0 (Nat.zero_le _)
      have hRead (x : Space) : ‖iteratedFDeriv ℝ 0 u x‖ = ‖u x‖ := norm_iteratedFDeriv_zero
      have hAux : eLpNorm u 2 volume = eLpNorm (iteratedFDeriv ℝ 0 u) 2 volume :=
        eLpNorm_congr_norm_ae (Eventually.of_forall fun x => (hRead x).symm)
      have hu₂ : MemLp u 2 volume :=
        ⟨hu.continuous.aestronglyMeasurable,hAux.trans_lt hm.eLpNorm_lt_top⟩
      have e : lpNorm u 2 volume = lpNorm (iteratedFDeriv ℝ 0 u) 2 volume := by
        rw [← toReal_eLpNorm hu₂.1,← toReal_eLpNorm hm.1]
        exact congrArg ENNReal.toReal hAux
      obtain ⟨hLp,norm⟩ := taylorIncrement_memLp_and_norm_le G (hG.of_le (by simp)) hA
        (fun _ : Space => 0) u aestronglyMeasurable_const hu.continuous.aestronglyMeasurable
        (by simpa only [sub_zero] using hu₂) (Eventually.of_forall fun x t _ => hDG (0+t • (u x-0)))
      have f : (fun x => G (u x)-G 0) = G ∘ u := by ext x; simp only [hG₀,sub_zero,Function.comp_apply]
      rw [f] at hLp norm
      have hLip : lpNorm (G ∘ u) 2 volume ≤ A*lpNorm u 2 volume := by
        simpa only [sub_zero] using norm
      have e' : eLpNorm (iteratedFDeriv ℝ 0 (G ∘ u)) 2 volume = eLpNorm (G ∘ u) 2 volume :=
        eLpNorm_congr_norm_ae (Eventually.of_forall fun _ => norm_iteratedFDeriv_zero)
      rw [e',← ofReal_lpNorm hLp]
      exact ENNReal.ofReal_le_ofReal (hLip.trans ((mul_le_mul_of_nonneg_left
        (e.le.trans (hCap 0 (Nat.zero_le _))) hA).trans (mul_le_mul_of_nonneg_right
           (le_add_of_nonneg_right (sum_nonneg fun j _ => hCk j)) hV)))
    | succ k =>
      let n := k+1
      have bounds (ε : ℝ) (hε : 0 < ε) :
          MemLp (iteratedFDeriv ℝ n (G ∘ u)) 2 volume ∧
            lpNorm (iteratedFDeriv ℝ n (G ∘ u)) 2 volume ≤ Ck n*(V+ε) := by
        have h : MemLp (iteratedFDeriv ℝ n (G ∘ u)) 2 (densityMeasure w) ∧
            lpNorm (iteratedFDeriv ℝ n (G ∘ u)) 2 (densityMeasure w) ≤ Ck n*(V+ε) := by
          simpa only [Ck,add_zero] using lpNorm_nonlinearCoefficient_iteratedFDeriv hu G
            (fun x => hG.contDiffAt) (w := w) contDiff_const (fun _ => zero_le_one) le_rfl hDw
            (Nat.succ_pos k) hU (add_pos_of_nonneg_of_pos hV hε) hA
            (hVol.symm ▸ hMemU) (hVol.symm ▸ hUSup)
            (fun i hi => hVol.symm ▸ hMem i (hi.trans hk))
            (fun i hi => hVol.symm ▸ (hCap i (hi.trans hk)).trans (le_add_of_nonneg_right hε.le))
            (fun i hi x => jets i (hi.trans hk) (u x))
        rwa [hVol] at h
      have measured := (bounds 1 zero_lt_one).1
      rw [← ofReal_lpNorm measured]
      apply ENNReal.ofReal_le_ofReal
      refine (le_of_forall_pos_le_add fun ε hε => ?_).trans (mul_le_mul_of_nonneg_right (hkC n hk) hV)
      let δ := ε/(1+Ck n)
      have hδ : 0 < δ := div_pos hε (by linarith only [hCk n])
      have pay : Ck n*δ ≤ ε := calc
        _ ≤ (1+Ck n)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
        _ = ε := by dsimp only [δ]; field_simp [show 1+Ck n ≠ 0 by linarith only [hCk n]]
      exact (bounds δ hδ).2.trans (by rw [mul_add]; linarith only [pay])
  obtain ⟨x,g,hRep,hGx,hg⟩ := Gluing.exists_weightedProjection_of_tensor_bounds hGC
    (ContinuousLinearMap.id ℝ ℝ) (fun _ => le_rfl) m (mul_nonneg hC hV) tensor
  exact ⟨x,g,hRep,hGx,hg.trans_eq (mul_assoc _ _ _).symm⟩

end ChaplyginBlowup.Sobolev
