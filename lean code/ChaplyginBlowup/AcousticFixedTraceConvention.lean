import ChaplyginBlowup.AcousticOriginalTraceOrderReadout
import ChaplyginBlowup.AcousticFixedFluxCoefficientCap
import ChaplyginBlowup.FixedContinuousSobolevMultiplier

/-! The fixed-order conversion between the kinetic and symmetric acoustic traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 18000000 in
/-- Supply the actual two sound-square multipliers together with their
polynomial norm bound on any fixed-order trace. -/
theorem exists_fixed_soundSquareTraceMultiplier_bound (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ}, 2 ≤ P →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ s, HasSpatialWeakDerivativesTo (b+4) (fun l => B l s)) →
    (∀ s, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    ∀ {n : ℕ}, n ≤ b → ∀ {p : ℝ}, p = 2 ∨ p = -2 →
    let P₀ := (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    let A (s : I) (x : Space) := ContinuousLinearMap.id ℝ AcousticFibre+((c (s,x))^p-1) • P₀
    (∀ s, ContDiff ℝ ∞ (A s)) ∧ HasContinuousBoundedSpatialDerivativesTo n A ∧
    ∀ (U W : List Space → Trace T EnergySpace),
      (∀ s, HasSpatialWeakDerivativesTo n (fun l => U l s)) →
      (∀ s, HasSpatialWeakDerivativesTo n (fun l => W l s)) →
      (∀ s : I, ∀ᵐ x ∂(volume : Measure Space), W [] s x = A s x (U [] s x)) →
      ‖spatialSobolevTraceSize W n‖ ≤ P^d*‖spatialSobolevTraceSize U n‖ := by
  let Id := ContinuousLinearMap.id ℝ AcousticFibre
  let P₀ := (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖Id‖+2*‖P₀‖) (by norm_num : (1:ℝ)<2)
  obtain ⟨d,hCap⟩ := exists_fixed_acousticFluxCoefficient_cap b a₀
  refine ⟨2*b+(d+k),?_⟩
  intro T P hP c γ v I hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hLo n hn p hp P₀' A
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hMin : 0 < P⁻¹ := inv_pos.mpr hP₀
  have hC (s : I) (x : Space) : c (s,x) ≠ 0 := (hMin.trans_le (hRange s x).1).ne'
  have hSmooth (s : I) : ContDiff ℝ ∞ (A s) :=
    contDiff_const.add ((((hc s).rpow_const_of_ne (hC s)).sub contDiff_const).smul contDiff_const)
  have hJets : HasContinuousBoundedSpatialDerivativesTo n A :=
    soundSquareMultiplier_finite_spatial_coefficients_of_background n hMin hp c v hc hv
      (fun t x => (hRange t x).1) B (fun s l d hl => hB s l d (by omega)) hB₀ Id P₀
  refine ⟨hSmooth,hJets,?_⟩
  intro U W hU hW hRep
  have hpp : |p| ≤ 3 := by rcases hp with h | h <;> rw [h] <;> norm_num
  have hPow : 1 ≤ P^d := one_le_pow₀ hP₁
  have hCoeff (w : List (Fin 3)) (hw : w.length ≤ n) (t : I) (x : Space) :
      ‖orderedDerivative (w.map axis) (A t) x‖ ≤ P^(d+k) := by
    let D := w.map axis
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight P₀
    let g (y : Space) := (c (t,y))^p
    have hg : ContDiff ℝ ∞ g := (hc t).rpow_const_of_ne (hC t)
    have hSound : ‖orderedDerivative D g x‖ ≤ P^d :=
      (hCap hP c γ v hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hLo t w (by omega) x).2.2.2 p hpp
    have hConst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F) :
        ‖orderedDerivative D (fun _ : Space => a) x‖ ≤ ‖a‖ := by
      by_cases hD : D = []
      · simp [hD,orderedDerivative]
      · rw [orderedDerivative_const_nonempty a D hD]
        simp only [Pi.zero_apply,norm_zero]
        exact norm_nonneg a
    have hDiff : ‖orderedDerivative D (fun y => g y-1) x‖ ≤ P^d+1 := by
      rw [orderedDerivative_sub isOpen_univ D hg.contDiffOn contDiffOn_const (mem_univ x)]
      exact (norm_sub_le _ _).trans (add_le_add hSound (by simpa only [norm_one] using hConst (F := ℝ) (1:ℝ)))
    have hSmoothL : ContDiff ℝ ∞ (L ∘ fun y => g y-1) := L.contDiff.comp (hg.sub contDiff_const)
    change ‖orderedDerivative D (fun y => Id+(L ∘ fun z => g z-1) y) x‖ ≤ _
    rw [orderedDerivative_add isOpen_univ D contDiffOn_const hSmoothL.contDiffOn (mem_univ x)]
    change ‖orderedDerivative D (fun _ : Space => Id) x+
      orderedDerivative D (L ∘ fun y => g y-1) x‖ ≤ _
    rw [orderedDerivative_map isOpen_univ D L (hg.sub (contDiff_const (c := (1:ℝ)))).contDiffOn (mem_univ x)]
    have hL : ‖L‖ ≤ ‖P₀‖ := by
      apply L.opNorm_le_bound (norm_nonneg P₀)
      intro r
      change ‖r • P₀‖ ≤ ‖P₀‖*‖r‖
      rw [norm_smul,mul_comm]
    calc
      _ ≤ ‖Id‖+‖P₀‖*(P^d+1) := (norm_add_le _ _).trans (add_le_add (hConst Id)
        ((L.le_opNorm _).trans (mul_le_mul hL hDiff (norm_nonneg _) (norm_nonneg _))))
      _ ≤ P^d*(‖Id‖+2*‖P₀‖) := by
        have hId := mul_nonneg (sub_nonneg.mpr hPow) (norm_nonneg Id)
        have hProj := mul_nonneg (sub_nonneg.mpr hPow) (norm_nonneg P₀)
        nlinarith only [hId,hProj]
      _ ≤ P^d*P^k := mul_le_mul_of_nonneg_left (hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  have h := norm_spatialSobolevTraceSize_le_of_fixedMultiplier A hSmooth hJets (pow_nonneg hP₀.le _)
    hCoeff U W hU hW hRep
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [pow_add P (2*b) (d+k)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hP₀.le _)
  exact (pow_le_pow_left₀ zero_le_two hP _).trans (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left 2 hn))

end ChaplyginBlowup.Acoustic
