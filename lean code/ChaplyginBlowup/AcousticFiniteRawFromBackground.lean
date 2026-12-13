import ChaplyginBlowup.AcousticFiniteFeedbackFromBackground
import ChaplyginBlowup.AcousticPressureFeedbackConstants
import ChaplyginBlowup.AcousticFiniteFeedbackTwoOrders
import ChaplyginBlowup.AcousticPressureCoefficientCost

/-! Raw pressure estimates for the same predecessor solution, with every
feedback coefficient supplied by the original background. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 23000000 in
theorem exists_finiteRawPressure_Sobolev_twoOrders_of_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre) (b a₀ : ℕ)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ d : ℕ, 2 ≤ d ∧
    ∀ {T κ a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    ∀ {m : ℕ}, b ≤ m → (b < m → 4 ≤ b) →
    ∀ {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {H : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {p : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T m κ ρ hρ H S p),
    ∀ {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space},
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+3) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ → Real.sqrt T ≤ P^a₀ →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) →
    ∀ (J : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo m J →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (Y.raw []) t x = weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) ((traceToLp hT.le (W []) t x).fst,(traceToLp hT.le (W []) t x).snd)) →
    let V (j : ℕ) := ‖coupledSobolevTraceSize j U W‖
    let J₀ := weightedInverseSourceSobolevNorm J
    let M := P^(d*(m+1))*Real.exp ((d:ℝ)*((m:ℝ)+1)^orderPower)
    labelTimeSobolevNorm Y.raw b ≤ M*(J₀ b+V b) ∧
    labelTimeSobolevNorm Y.raw m ≤ M*(J₀ m+V m+B (m+1)*V b) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hData⟩ := exists_finitePressureFeedback_multiplierData_of_background A
  obtain ⟨C,hC,hPressure⟩ := exists_finiteRawPressure_Sobolev_twoOrders_of_feedback_norms A
  let Cc := C*‖hilbertMatrixAction A‖
  have hCc : 0 ≤ Cc := mul_nonneg hC.le (norm_nonneg (hilbertMatrixAction A))
  obtain ⟨q,hq,hBudget⟩ := exists_pressureFeedback_constants_growth hC₀ hC₁ hCc b a₀ orderPower hOrderPower
  refine ⟨11*q,by omega,?_⟩
  intro T κ a R P hT hR hP ha m hbm hb ρ hρ H S p Y c γ f v u F I hRange hv hc hγ G Γ E
    hG hΓ hG₀ hΓ₀ B hLow hTlow U W hU hW J hJ hu hJ₀ hRaw V J₀ M
  have hR' := zero_lt_one.trans_le hR
  have hP' := zero_lt_two.trans_le hP
  obtain ⟨hK,hQ,Mk,Mq,hMR,hNR,hMP,hNP,hDs,hKBound,hQBound⟩ := hData hT.le hR' hP hbm
    (fun h => by have := hb h; omega) c γ v hRange hv hc hγ G Γ E hG hΓ hG₀ hΓ₀
  let N (k : ℕ) := (3:ℝ)^(k+1)*B k
  let D := (max ‖staticScalarFeedbackMap‖ ‖staticPressureFeedbackMap‖)*
    (|a| * (max 1 (R⁻¹))^(b+1)*(2:ℝ)^((b+1)^2))+
      C₁*((max 1 (R⁻¹))^(b+3)*acousticFeedbackDerivativeFactor a P (b+2))*N (b+2)
  let L (k : ℕ) := C₀*((max 1 (R⁻¹))^(k+1)*acousticFeedbackDerivativeFactor a P k)*N k
  let X := P^(q*(m+1))*Real.exp ((q:ℝ)*((m:ℝ)+1)^orderPower)
  have hB (k : ℕ) : 1 ≤ B k := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize G (k+2)),norm_nonneg (spatialSobolevTraceSize Γ (k+1)),
      norm_nonneg (spatialSobolevTraceSize E k)]
  have hN (k : ℕ) : 0 < N k := mul_pos (by positivity) (zero_lt_one.trans_le (hB k))
  have hMon := weightedInverseBackgroundSobolevNorm_monotone G Γ E
  have hNb : N b ≤ P^a₀ := (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : b+1 ≤ b+3))
    (hMon (by omega : b ≤ b+2)) (zero_le_one.trans (hB b)) (by positivity)).trans hLow
  have hNm : N m ≤ (3:ℝ)^(m+1)*B (m+1) := mul_le_mul_of_nonneg_left (hMon (Nat.le_succ m)) (by positivity)
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hDs [] (Nat.zero_le _) t₀).1
  have hs₀ : D ∈ Icc 0 D := ⟨hD₀,le_rfl⟩
  have ht₀ : D ∈ Icc 0 D := hs₀
  obtain ⟨hD,hA,hA₀,hQ₀,hB₀,hE,hTs,hB₁,hB₁X⟩ := hBudget hP hR ha hbm (hB (m+1))
    (hN b).le hNb (hN m).le hNm (hN (b+2)).le hLow hTlow hs₀ ht₀
  have hL (k : ℕ) : 0 < L k := by
    have hNk := hN k
    dsimp only [L,acousticFeedbackDerivativeFactor]
    positivity
  have hc₀ (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : c (t,x) ≠ 0 :=
    (lt_of_lt_of_le (inv_pos.mpr hP') (hRange ⟨t,ht⟩ x).1).ne'
  have hEst := hPressure (a := a) (R := R) hT hR' hb hbm Y hc₀ U W hU hW J hJ hu hJ₀ hRaw
    hK hQ Mk Mq hMP hNP hMR hNR hD.1 (hL b) (hL m).le hDs hKBound hQBound
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have h₃ : (3:ℝ)^(m+1) ≤ X := calc
    _ ≤ (P^q)^(m+1) := pow_le_pow_left₀ (by norm_num)
      (((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP 2)).trans
        (pow_le_pow_right₀ hP₁ hq)) _
    _ = P^(q*(m+1)) := (pow_mul P q (m+1)).symm
    _ ≤ X := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have h₂ : (2:ℝ)^m ≤ X := ((pow_le_pow_left₀ zero_le_two (by norm_num : (2:ℝ) ≤ 3) m).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.le_succ m))).trans h₃
  have hX : 2 ≤ X := le_trans ((by norm_num : (2:ℝ) ≤ 3).trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show 1 ≤ m+1 by omega)))) h₃
  obtain ⟨hRaw₀,hRaw₁⟩ := acousticRawPressure_growth_of_coefficient_bounds hX hbm h₂ h₃
    hD hA hA₀ hQ₀ hB₀ hE hTs (zero_le_one.trans (hB (m+1))) hB₁ hB₁X
    (weightedInverseSourceSobolevNorm_nonneg J b) (weightedInverseSourceSobolevNorm_nonneg J m)
    (norm_nonneg (coupledSobolevTraceSize b U W)) (norm_nonneg (coupledSobolevTraceSize m U W))
  have hX₁ : X^11 = M := by
    dsimp only [X,M]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
    congr 1
    · congr 1
      ring
    · congr 1
      push_cast
      ring
  rw [hX₁] at hRaw₀ hRaw₁
  exact ⟨hEst.1.trans hRaw₀,hEst.2.trans hRaw₁⟩

end ChaplyginBlowup.Acoustic
