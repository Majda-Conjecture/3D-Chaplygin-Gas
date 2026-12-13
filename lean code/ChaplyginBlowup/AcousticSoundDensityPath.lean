import ChaplyginBlowup.PhysicalDensity

/-! The density used in the pressure feedback is the inverse of the actual
sound speed. Its normalized coefficient varies continuously in L∞. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Helmholtz

private theorem sound_inv_diff_bound {a b cMin : ℝ} (hMin : 0 < cMin)
    (ha : cMin ≤ a) (hb : cMin ≤ b) :
    |a⁻¹-b⁻¹| ≤ (cMin^2)⁻¹*|a-b| := by
  have ha₀ := hMin.trans_le ha
  have hb₀ := hMin.trans_le hb
  rw [show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp [ha₀.ne',hb₀.ne'] <;> ring,
    abs_div,abs_sub_comm b a,abs_of_pos (mul_pos ha₀ hb₀)]
  have hd : cMin^2 ≤ a*b := by rw [pow_two]; gcongr
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hMin) hd).trans_eq
    (by rw [div_eq_mul_inv,mul_comm])

set_option maxHeartbeats 4300000 in
theorem densityCoefficient_inv_sound_continuousOn {c : ℝ → Space → ℝ} {T cMin C : ℝ}
    (hMin : 0 < cMin) (hC₀ : 0 ≤ C)
    (hC : ∀ t x, |c t x| ≤ C) (hLo : ∀ t x, cMin ≤ c t x)
    (hρ : ∀ t, AEMeasurable (fun x => (c t x)⁻¹) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (fun x => (c t x)⁻¹) x| ≤ 1/2)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      |c t x-c s x| ≤ L*dist t s) :
    ContinuousOn (fun t => densityCoefficient (fun x => (c t x)⁻¹) (hρ t) (hSmall t)) (Icc 0 T) := by
  let M : ℝ≥0 := ⟨(cMin⁻¹ + C*(cMin^2)⁻¹)*L,by positivity⟩
  apply LipschitzOnWith.continuousOn (K := M)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  let a := densityCoefficient (fun x => (c t x)⁻¹) (hρ t) (hSmall t)
  let b := densityCoefficient (fun x => (c s x)⁻¹) (hρ s) (hSmall s)
  change dist a.val b.val ≤ M * dist t s
  rw [dist_eq_norm]
  have e (r : ℝ) (x : Space) :
      relativeDensity (fun x => (c r x)⁻¹) x = c r 0 * (c r x)⁻¹ - 1 := by
    unfold relativeDensity
    rw [div_inv_eq_mul,mul_comm]
  have hDiff (x : Space) :
      |relativeDensity (fun x => (c t x)⁻¹) x-relativeDensity (fun x => (c s x)⁻¹) x| ≤
        M*dist t s := by
    rw [e,e,show c t 0*(c t x)⁻¹-1-(c s 0*(c s x)⁻¹-1) =
      (c t 0-c s 0)*(c t x)⁻¹ + c s 0*((c t x)⁻¹-(c s x)⁻¹) by ring]
    have hInv : |(c t x)⁻¹| ≤ cMin⁻¹ := by
      rw [abs_of_nonneg (inv_nonneg.mpr (hMin.le.trans (hLo t x)))]
      exact (inv_le_inv₀ (hMin.trans_le (hLo t x)) hMin).2 (hLo t x)
    have hInvDiff := (sound_inv_diff_bound hMin (hLo t x) (hLo s x)).trans
      (mul_le_mul_of_nonneg_left (hL t ht s hs x) (by positivity))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hPos : 0 ≤ (cMin^2)⁻¹*(L*dist t s) := by positivity
    calc
      _ ≤ (L*dist t s)*cMin⁻¹ + C*((cMin^2)⁻¹*(L*dist t s)) :=
        add_le_add (mul_le_mul (hL t ht s hs 0) hInv (abs_nonneg _) (by positivity))
          (mul_le_mul (hC s 0) hInvDiff (abs_nonneg _) hC₀)
      _ = (M:ℝ)*dist t s := by
        change _ = ((cMin⁻¹+C*(cMin^2)⁻¹)*(L:ℝ))*dist t s
        ring
  have hAe : ∀ᵐ x ∂(volume : Measure Space), ‖(a.val-b.val) x‖ ≤ M*dist t s := by
    filter_upwards [Lp.coeFn_sub a.val b.val,
      densityCoefficient_ae (fun x => (c t x)⁻¹) (hρ t) (hSmall t),
      densityCoefficient_ae (fun x => (c s x)⁻¹) (hρ s) (hSmall s)] with x hx ht' hs'
    change a.val x = _ at ht'
    change b.val x = _ at hs'
    simpa only [hx,Pi.sub_apply,ht',hs',Real.norm_eq_abs] using hDiff x
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hAe)
  simpa only [Lp.norm_def,eLpNorm_exponent_top,
    ENNReal.toReal_ofReal (mul_nonneg M.coe_nonneg dist_nonneg)] using h

end ChaplyginBlowup.Helmholtz
