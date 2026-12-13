import ChaplyginBlowup.AcousticPressureSobolevReadout
import ChaplyginBlowup.AcousticPressureSoundSpeedBudget
import ChaplyginBlowup.AcousticPressureOrderCost
import ChaplyginBlowup.AcousticCommutatorPotentials

/-! The predecessor pressure bound (3.73), in the same
    mass projection and with the original inverse sound speed. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 17000000 in
theorem exists_predecessorPressure_Sobolev_bound :
    ∃ K C₀ : ℝ, 0 < K ∧ 0 < C₀ ∧
    ∀ {T P κ : ℝ} (hP : 2 ≤ P) (hκ : 0 < κ) {n b m a : ℕ},
      4 ≤ b → b ≤ m → m ≤ n → 8 ≤ a →
    ∀ (c : SpaceTime → ℝ),
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    (∀ t ∈ Icc 0 T, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H S F),
    ∀ {N₀ N₁ M : ℝ}, 0 < N₀ → 0 < N₁ → 0 ≤ M →
    (∀ t ∈ Icc 0 T,
      let f (x : Space) := c (t,x)-1
      ContDiff ℝ ∞ (fun x => c (t,x)) ∧
      (∀ j ≤ max m (b+2), MemLp (iteratedFDeriv ℝ j f) 2 (volume : Measure Space)) ∧
      (∀ j ≤ b+2, lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤ N₀) ∧
      ∀ j ≤ m, lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤ N₁) →
    let B (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)
    κ⁻¹ ≤ P^a → κ+P ≤ P^a → K ≤ P^a →
    B b*N₀ ≤ P^a → C₀*(B (b+2)*N₀) ≤ P^a →
    N₁ ≤ (3:ℝ)^m*M →
    let C := 12*a+((3*a+b)*(1+2*b)+a)+2*(b+1)+13+a+1
    labelTimeSobolevNorm Y.gradient m ≤
      P^(C*(m+1))*Real.exp ((C:ℝ)*((m:ℝ)+1)^4)*
        (labelTimeSobolevNorm Y.raw m+M*labelTimeSobolevNorm Y.raw b) := by
  obtain ⟨K,hK,hPressure⟩ := exists_acousticPressure_Sobolev_bound
  obtain ⟨C₀,hC₀,hDerivative⟩ := exists_densityOperator_fixedDerivativeCap
  refine ⟨K,C₀,hK,hC₀,?_⟩
  intro T P κ hP hκ n b m a hb hbm hmn ha c ρ hRange hρ H S F Y N₀ N₁ M hN₀ hN₁ hM
    hSound B hκP hκDP hKP hB₀P hBsupP hN₁P C
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hB (k : ℕ) : 0 < B k := mul_pos (pow_pos hP₀ _) (Real.exp_pos _)
  have hB₀ : 0 < B b*N₀ := mul_pos (hB b) hN₀
  have hB₁ : 0 ≤ B m*N₁ := (mul_pos (hB m) hN₁).le
  have hBsup : 0 ≤ C₀*(B (b+2)*N₀) := by positivity
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0:ℝ) T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
      (fun _ ht => Ioc_subset_Icc_self ht)
  have hSlab := ae_on_time_cylinder measurableSet_Icc hTime
  have hρBound : ∀ᵐ z ∂labelSlabMeasure T, ‖densityOperator (ρ z.1) z.2‖ ≤ P := by
    filter_upwards [hSlab] with z hz
    have hp : 0 < c z := (inv_pos.mpr hP₀).trans_le (hRange _ hz.1 _).1
    change ‖(c z)⁻¹ • (1:Space →L[ℝ] Space)‖ ≤ P
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),norm_one,mul_one]
    simpa only [inv_inv] using
      (inv_le_inv₀ hp (inv_pos.mpr hP₀)).mpr (hRange _ hz.1 _).1
  have hDer (J : List (Fin 3)) (hJ : J ≠ []) (hLen : J.length ≤ b) :
      ∀ᵐ z ∂labelSlabMeasure T, ‖orderedDerivative (J.map axis) (densityOperator (ρ z.1)) z.2‖ ≤
        C₀*(B (b+2)*N₀) := by
    filter_upwards [hSlab] with z hz
    obtain ⟨hc,hMem,hLow,_⟩ := hSound z.1 hz.1
    have hL := inverseSoundDensity_coefficient_bounds (b := b+2) (m := b+2) hP (by omega)
      le_rfl (hRange z.1 hz.1) hc hN₀ hN₀ (fun j hj => hMem j (hj.trans (le_max_right _ _))) hLow hLow
    exact hDerivative (b := b) (ρ := ρ z.1) (mul_pos (hB (b+2)) hN₀).le hL.1
      (fun J' hJ' => ⟨hL.2.1 _ (by simpa only [List.length_map] using hJ'),hL.2.2.2 J' hJ'⟩) J hJ hLen z.2
  have hPressureBound := hPressure hκ hb hbm hmn Y hP₀.le hB₀ hB₁ hBsup hρBound hDer (by
    filter_upwards [hTime] with t ht
    obtain ⟨hc,hMem,hLow,hHigh⟩ := hSound t ht
    exact inverseSoundDensity_coefficient_bounds hP (by omega) hbm (hRange t ht) hc hN₀ hN₁
      (fun j hj => hMem j (hj.trans (le_max_left _ _))) (fun j hj => hLow j (by omega)) hHigh)
  let x := (m:ℝ)+1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hP₁ := one_le_two.trans hP
  have hFour : x^3 ≤ x^4 := by
    calc
      _ ≤ x^3*x := le_mul_of_one_le_right (by positivity) hx
      _ = _ := by ring
  have hExp : Real.exp (8*x^3) ≤ Real.exp ((a:ℝ)*x^4) := by
    have hA : (8:ℝ) ≤ a := by exact_mod_cast ha
    exact Real.exp_le_exp.mpr (mul_le_mul hA hFour (by positivity) (by positivity))
  have h3 : (3:ℝ)^m ≤ P^(2*m) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    exact (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP 2)
  have hPpow : P^(4*(m+1))*(3:ℝ)^m ≤ P^(a*(m+1)) := calc
    _ ≤ P^(4*(m+1))*P^(2*m) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = P^(4*(m+1)+2*m) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hP₁ (by
      have h := Nat.mul_le_mul_right (m+1) (show 6 ≤ a by omega)
      omega)
  have hB₁P : B m*N₁ ≤ P^(a*(m+1))*Real.exp ((a:ℝ)*((m:ℝ)+1)^4)*M := calc
    _ ≤ B m*((3:ℝ)^m*M) := mul_le_mul_of_nonneg_left hN₁P (hB m).le
    _ = (P^(4*(m+1))*(3:ℝ)^m)*Real.exp (8*x^3)*M := by dsimp only [B,x]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hPpow hExp (Real.exp_pos _).le (by positivity)) hM
  exact hPressureBound.trans (acousticPressure_Sobolev_coefficientGrowth hκ hP₀.le hP hK.le
    hB₀.le hB₁ hBsup (labelTimeSobolevNorm_nonneg Y.raw b) (labelTimeSobolevNorm_monotone Y.raw hbm)
    hM (by omega) hκP hκDP hKP hB₀P hBsupP hB₁P)

end ChaplyginBlowup.Acoustic
