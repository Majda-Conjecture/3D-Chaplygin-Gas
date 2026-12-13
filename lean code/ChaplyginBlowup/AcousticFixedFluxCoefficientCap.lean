import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.AcousticPhysicalCoefficientNorms
import ChaplyginBlowup.AcousticSoundPowerTraceBudget

/-! Uniform coefficient bounds for the fixed-order scalar and vector fluxes. -/

noncomputable section

open Set Finset Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 24000000 in
/-- The lower flux remainder at fixed order `m ≤ b` uses coefficients
through order `m+1`. The uniform coefficient bounds use at most the
original fixed background order and are independent of the solution.
The sound-power estimate also covers the inverse square in the scalar source. -/
theorem exists_fixed_acousticFluxCoefficient_cap (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ}, 2 ≤ P →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => B l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    ∀ (t : I) (w : List (Fin 3)), w.length ≤ b+1 → ∀ x,
      ‖orderedDerivative (w.map axis) (fun y => (c (t,y))^3) x‖ ≤ P^d ∧
      ‖orderedDerivative (w.map axis) (fun y => (c (t,y))⁻¹) x‖ ≤ P^d ∧
      (∀ i : Fin 3, ‖orderedDerivative (w.map axis) (fun y => v (t,y) i) x‖ ≤ P^d) ∧
      ∀ p : ℝ, |p| ≤ 3 → ‖orderedDerivative (w.map axis) (fun y => (c (t,y))^p) x‖ ≤ P^d := by
  obtain ⟨Cs,hCs,hSup⟩ := exists_twoDerivative_spatialCoefficient_sup_bound (E := ℝ)
  let e := Real.exp (8*((b:ℝ)+4)^3)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1+12*Cs+12*Cs*e) (by norm_num : (1:ℝ)<2)
  let d₀ := 4*(b+4)+a₀
  refine ⟨d₀+k,?_⟩
  intro T P hP c γ v I hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hLow t w hw x
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  let N := (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E
  have hBack := pressureBackground_derivative_norms_of_SobolevTrace (b+2) B Γ E hB hΓ
    hB₀ hΓ₀ hv hc hγ
  have hN : 0 < N := mul_pos (by positivity) (zero_lt_one.trans_le hBack.1)
  have hV := (hBack.2 t).1
  let X (s : I) (y : Space) := energyPairMap (c (s,y)-1,v (s,y))
  let f := WithLp.fstL 2 ℝ ℝ Space
  have hX (s : I) : ContDiff ℝ ∞ (X s) :=
    energyPairMap.contDiff.comp (((hc s).sub contDiff_const).prodMk (hv s))
  have hf : ‖f‖ ≤ 1 := f.opNorm_le_bound zero_le_one fun y => by
    change ‖y.fst‖ ≤ 1*‖y‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) y
  have hBnorm : ‖spatialSobolevTraceSize B (b+4)‖ ≤ weightedInverseBackgroundSobolevNorm (b+2) B Γ E := by
    unfold weightedInverseBackgroundSobolevNorm
    linarith only [norm_nonneg (spatialSobolevTraceSize Γ (b+3)),norm_nonneg (spatialSobolevTraceSize E (b+2))]
  have hC (j : ℕ) (hj : j ≤ b+3) : MemLp (iteratedFDeriv ℝ j (fun y => c (t,y)-1)) 2
      (volume : Measure Space) ∧ lpNorm (iteratedFDeriv ℝ j (fun y => c (t,y)-1)) 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace
      (hj.trans (Nat.le_succ _)) f B X hX hB hB₀ t
    exact ⟨h.1,h.2.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hj)
      (((mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_eq (one_mul _)).trans hBnorm)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))⟩
  have hTotal : 1+12*Cs+12*Cs*e ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hLow' : N ≤ P^a₀ := hLow
  have hScale : P^(4*(b+4))*N ≤ P^d₀ :=
    (mul_le_mul_of_nonneg_left hLow' (by positivity)).trans_eq (pow_add _ _ _).symm
  have hK : 1 ≤ P^d₀ := one_le_pow₀ hP₁
  have hBasic {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) {A : ℝ} (hA : 0 ≤ A)
      (hG : ∀ l : List (Fin 3), l.length ≤ b+3 →
        MemLp (orderedDerivative (l.map axis) g) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (l.map axis) g) 2 volume ≤ A) :
      ‖orderedDerivative (w.map axis) g x‖ ≤ 12*Cs*A := by
    let f := orderedDerivative (w.map axis) g
    have hf : ContDiff ℝ ∞ f :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (w.map axis) hg.contDiffOn)
    have h₀ := hG w (hw.trans (by omega))
    have h₁ (i : Fin 3) := hG (i::w) (by simp only [List.length_cons]; omega)
    have h₂ (i : Fin 3) := hG (i::i::w) (by simp only [List.length_cons]; omega)
    calc
      _ ≤ _ := hSup hf h₀.1 (fun i => (h₁ i).1) (fun i => (h₂ i).1) x
      _ ≤ Cs*∑ _ : Fin 3, (A+2*A+A) := mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => add_le_add (add_le_add h₀.2
          (mul_le_mul_of_nonneg_left (h₁ i).2 (by norm_num))) (h₂ i).2) hCs.le
      _ = 12*Cs*A := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hPower {p : ℝ} (hp : |p| ≤ 3) :
      ‖orderedDerivative (w.map axis) (fun y => (c (t,y))^p) x‖ ≤ P^(d₀+k) := by
    let g (y : Space) := (c (t,y))^p-1
    have hc₀ (y : Space) : c (t,y) ≠ 0 := ((inv_pos.mpr hP₀).trans_le (hRange t y).1).ne'
    have hg : ContDiff ℝ ∞ g := ((hc t).rpow_const_of_ne hc₀).sub contDiff_const
    let A := P^(4*(b+4))*e*N
    have hA : 0 ≤ A := by dsimp only [A,e]; positivity
    have hG (l : List (Fin 3)) (hl : l.length ≤ b+3) :
        MemLp (orderedDerivative (l.map axis) g) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (l.map axis) g) 2 volume ≤ A := by
      have h := Sobolev.lpNorm_positiveSound_power_coordinates hp hP (hc t) (hRange t)
        (m := b+3) (by omega) hN
        (fun j hj => (hC j hj).1) (fun j hj => (hC j hj).2) l hl
      simpa only [g,A,e,show (((b+3:ℕ):ℝ)+1) = (b:ℝ)+4 by push_cast; ring] using h
    have hBounds := hBasic hg hA hG
    have hStatic : ‖orderedDerivative (w.map axis) (fun _ : Space => (1:ℝ)) x‖ ≤ 1 := by
      cases w with
      | nil => simp [orderedDerivative]
      | cons i l =>
        rw [orderedDerivative_const_nonempty (1:ℝ) ((i::l).map axis) (by simp)]
        simp
    have hval : (fun y => (c (t,y))^p) = fun y => g y+1 := funext fun _ => (sub_add_cancel _ _).symm
    rw [hval,orderedDerivative_add isOpen_univ _ hg.contDiffOn contDiffOn_const (mem_univ x)]
    refine (norm_add_le _ _).trans ((add_le_add hBounds hStatic).trans ?_)
    have hA' : A ≤ P^d₀*e := by
      calc
        _ = (P^(4*(b+4))*N)*e := by dsimp only [A]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hScale (by dsimp only [e]; positivity)
    calc
      _ ≤ 12*Cs*(P^d₀*e)+P^d₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hA' (by positivity)) hK
      _ = P^d₀*(1+12*Cs*e) := by ring
      _ ≤ P^d₀*P^k := mul_le_mul_of_nonneg_left
        ((by linarith only [hCs] : 1+12*Cs*e ≤ 1+12*Cs+12*Cs*e).trans hTotal) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  refine ⟨?_,?_,?_,fun p hp => hPower hp⟩
  · simpa only [Real.rpow_ofNat] using hPower (p := 3) (by norm_num)
  · simpa only [Real.rpow_neg_one] using hPower (p := -1) (by norm_num)
  · intro i
    let f : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have hOp : ‖f‖ ≤ 1 := by
      apply f.opNorm_le_bound zero_le_one
      intro y
      change ‖y i‖ ≤ 1*‖y‖
      simpa only [one_mul] using PiLp.norm_apply_le y i
    have hg : ContDiff ℝ ∞ (fun y => v (t,y) i) := f.contDiff.comp (hv t)
    have hG (l : List (Fin 3)) (hl : l.length ≤ b+3) :
        MemLp (orderedDerivative (l.map axis) (fun y => v (t,y) i)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (l.map axis) (fun y => v (t,y) i)) 2 volume ≤ N := by
      have hVword := orderedCoordinate_norm_le_iterated (hv t) l (hV l.length hl).1
      have he : orderedDerivative (l.map axis) (fun y => v (t,y) i) =
          f ∘ orderedDerivative (l.map axis) (fun y => v (t,y)) := by
        funext y
        exact orderedDerivative_map isOpen_univ (l.map axis) f (hv t).contDiffOn (mem_univ y)
      rw [he]
      have hMem := hVword.1
      have hNorm : lpNorm (f ∘ orderedDerivative (l.map axis) (fun y => v (t,y))) 2 volume ≤
          lpNorm (orderedDerivative (l.map axis) (fun y => v (t,y))) 2 volume := by
        have h := lpNorm_mono_real hMem.norm (fun y =>
          (f.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hOp (norm_nonneg _)).trans_eq (one_mul _)))
        exact h.trans_eq (lpNorm_norm hMem.1 2)
      exact ⟨f.comp_memLp' hMem,hNorm.trans (hVword.2.trans (hV l.length hl).2)⟩
    have hN' : N ≤ P^d₀ := hLow'.trans (pow_le_pow_right₀ hP₁ (by dsimp only [d₀]; omega))
    have hSmallConstant : 12*Cs ≤ 1+12*Cs+12*Cs*e := by
      have hPos : 0 ≤ 12*Cs*e := by dsimp only [e]; positivity
      linarith only [hPos]
    have hk' : 12*Cs ≤ P^k := hSmallConstant.trans hTotal
    calc
      _ ≤ 12*Cs*N := hBasic hg hN.le hG
      _ ≤ P^k*P^d₀ := mul_le_mul hk' hN' hN.le (by positivity)
      _ = _ := by rw [← pow_add,Nat.add_comm]

end ChaplyginBlowup.Acoustic
