import ChaplyginBlowup.AcousticFiniteKineticNorm
import ChaplyginBlowup.AcousticFiniteSoundSquareCoefficients
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.AcousticPhysicalCoefficientNorms
import ChaplyginBlowup.AcousticPressureCoefficientCost
import ChaplyginBlowup.SpatialCoefficientTraceContinuity

/-! Compare the actual kinetic and symmetric acoustic traces of the
predecessor solution using the original background Sobolev norms. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 22000000 in
/-- Actual square and inverse-square comparison with finite background
regularity and high coefficient norms only on the fixed low field. -/
theorem exists_soundSquarePair_finiteSobolev_bounds_of_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ d : ℕ, 2 ≤ d ∧
    ∀ {T P q : ℝ}, 0 ≤ T → 2 ≤ P → (q = 2 ∨ q = -2) → ∀ {m : ℕ}, b ≤ m →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (U : List Space → Trace T SpatialL2) (W V : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t)) →
    let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    let Afar := ContinuousLinearMap.id ℝ AcousticFibre
    (∀ t : I, ∀ᵐ x ∂(volume : Measure Space),
      V [] t x = (Afar+((c (t,x))^q-1) • P₀) (W [] t x)) →
    let L (j : ℕ) := ‖coupledSobolevTraceSize j U W‖
    let M := P^(d*(m+1))*Real.exp ((d:ℝ)*((m:ℝ)+1)^orderPower)
    ‖coupledSobolevTraceSize b U V‖ ≤ M*L b ∧
      ‖coupledSobolevTraceSize m U V‖ ≤ M*(L m+B m*L b) := by
  let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
    (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  let Afar := ContinuousLinearMap.id ℝ AcousticFibre
  obtain ⟨C₀,hC₀,hSup⟩ := exists_soundPower_fixedDerivative_cap A Afar P₀
  obtain ⟨C₁,hC₁,hKin⟩ := exists_soundPowerPair_finiteSobolev_bounds A
  let e := Real.exp (8*((b:ℝ)+3)^3)
  let Q := ‖Afar‖+C₀+C₁+e
  have he : 0 < e := Real.exp_pos _
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt Q (by norm_num : (1:ℝ) < 2)
  let p := 4*(b+3)+2*b+2*k+a₀+11
  have hp : 8 ≤ p := by dsimp only [p]; omega
  refine ⟨6*p,by omega,?_⟩
  intro T P q hT hP hq m hbm c γ v I hRange hv hc hγ G Γ E hG hΓ hG₀ hΓ₀ B hLow
    U W V hW hV P₀' Afar' hRep L M
  let D (t : I) (x : Space) := Afar+((c (t,x))^q-1) • P₀
  let N (j : ℕ) := (3:ℝ)^j*B j
  let S (j : ℕ) := ‖Afar‖+C₀*(P^(4*(j+3))*Real.exp (8*((j:ℝ)+3)^3)*N (j+2))
  let H (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)*(3:ℝ)^j
  let X := P^(p*(m+1))*Real.exp ((p:ℝ)*((m:ℝ)+1)^orderPower)
  let _ : Nonempty I := ⟨⟨0,le_rfl,hT⟩⟩
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hB (j : ℕ) : 1 ≤ B j := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize G (j+2)),
      norm_nonneg (spatialSobolevTraceSize Γ (j+1)),
      norm_nonneg (spatialSobolevTraceSize E j)]
  have hBack (j : ℕ) (hj : j ≤ max m (b+2)) :=
    pressureBackground_derivative_norms_of_SobolevTrace j G Γ E
      (fun t l e hl => hG t l e (hl.trans_le (by omega)))
      (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hG₀ hΓ₀ hv hc hγ
  have hQ : |q| ≤ 3 := by rcases hq with rfl | rfl <;> norm_num
  have hJets : HasContinuousBoundedSpatialDerivativesTo m D :=
    soundSquareMultiplier_finite_spatial_coefficients_of_background m (inv_pos.mpr hP₀)
      hq c v hc hv (fun t x => (hRange t x).1) G
      (fun t l e hl => hG t l e (hl.trans_le (le_max_left _ _))) hG₀ Afar P₀
  have hN (j : ℕ) : 0 < N j := mul_pos (by positivity) (zero_lt_one.trans_le (hB j))
  have hS (j : ℕ) : 0 ≤ S j :=
    add_nonneg (norm_nonneg _) (mul_nonneg hC₀.le
      (mul_nonneg (mul_nonneg (pow_nonneg hP₀.le _) (Real.exp_pos _).le) (hN (j+2)).le))
  have hH (j : ℕ) : 0 ≤ H j :=
    mul_nonneg (mul_nonneg (pow_nonneg hP₀.le _) (Real.exp_pos _).le) (by positivity)
  have hSpt (t : I) (l : List (Fin 3)) (hl : l.length ≤ b) (x : Space) :
      ‖orderedDerivative (l.map axis) (D t) x‖ ≤ S b :=
    hSup hP hQ b (fun x => c (t,x)) (hc t) (hRange t)
      (hN (b+2)) ((hBack (b+2) (le_max_right _ _)).2 t).2.1 l hl x
  have hCoord (t : I) (l : List (Fin 3)) {j : ℕ} (hj : j ≤ m) (hl : l.length ≤ j) :
      let u := orderedDerivative (l.map axis) (fun x => c (t,x)-1)
      MemLp u 2 (volume : Measure Space) ∧ lpNorm u 2 volume ≤ N j := by
    intro u
    have h := ((hBack j (hj.trans (le_max_left _ _))).2 t).2.1 l.length hl
    have h' := orderedCoordinate_norm_le_iterated ((hc t).sub contDiff_const) l h.1
    exact ⟨h'.1,h'.2.trans h.2⟩
  have hEst := hKin hP hQ hb hbm c hc hRange U W V hW hV hRep hJets
    (hN b) (hN m) (hS b) (fun l hl t x => hSpt t l hl x)
    (fun t l hl => (hCoord t l le_rfl hl).1)
    (fun t l hl => (hCoord t l hbm hl).2)
    (fun t l hl => (hCoord t l le_rfl hl).2)
  have hQP : Q ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hAfarP : ‖Afar‖ ≤ P^k := le_trans (show ‖Afar‖ ≤ Q by dsimp only [Q]; linarith) hQP
  have hC₀P : C₀ ≤ P^k := le_trans (show C₀ ≤ Q by dsimp only [Q]; linarith only [norm_nonneg Afar,hC₁,he]) hQP
  have hC₁P : C₁ ≤ P^k := le_trans (show C₁ ≤ Q by dsimp only [Q]; linarith only [norm_nonneg Afar,hC₀,he]) hQP
  have heP : e ≤ P^k := le_trans (show e ≤ Q by dsimp only [Q]; linarith only [norm_nonneg Afar,hC₀,hC₁]) hQP
  have horder : p ≤ p*(m+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (Nat.succ_le_succ (Nat.zero_le m))
  have hPX : P^p ≤ X := (pow_le_pow_right₀ hP₁ horder).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hToX {j : ℕ} (hj : j ≤ p) : P^j ≤ X := (pow_le_pow_right₀ hP₁ hj).trans hPX
  have hSbudget : S b ≤ X := calc
    _ ≤ P^k+P^k*(P^(4*(b+3))*P^k*P^a₀) := add_le_add hAfarP
      (mul_le_mul hC₀P (mul_le_mul (mul_le_mul_of_nonneg_left heP (pow_nonneg hP₀.le _)) hLow
        (hN (b+2)).le (by positivity))
        (mul_nonneg (mul_nonneg (pow_nonneg hP₀.le _) (Real.exp_pos _).le) (hN (b+2)).le)
        (pow_nonneg hP₀.le _))
    _ ≤ P^(p-1)+P^(p-1) := by
      apply add_le_add (pow_le_pow_right₀ hP₁ (by dsimp only [p]; omega))
      rw [← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ hP₁ (by dsimp only [p]; omega)
    _ = (2:ℝ)*P^(p-1) := (two_mul _).symm
    _ ≤ P*P^(p-1) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = P^p := by
      rw [← pow_succ']
      congr 1
    _ ≤ X := hPX
  have hMon := weightedInverseBackgroundSobolevNorm_monotone G Γ E
  have hNb : N b ≤ P^a₀ := (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : b ≤ b+2))
    (hMon (by omega : b ≤ b+2)) (zero_le_one.trans (hB b)) (by positivity)).trans hLow
  have hThree (j : ℕ) : (3:ℝ)^j ≤ P^(2*j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) _
  have hB₀ : H b*N b ≤ X := calc
    _ ≤ P^(4*(b+3))*P^k*P^(2*b)*P^a₀ := mul_le_mul
      (mul_le_mul (mul_le_mul (pow_le_pow_right₀ hP₁ (by omega))
        ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith : (b:ℝ)+1 ≤ (b:ℝ)+3) 3) (by norm_num))).trans heP)
        (Real.exp_pos _).le (by positivity)) (hThree b) (by positivity) (by positivity))
      hNb (hN b).le (by positivity)
    _ = P^(4*(b+3)+k+2*b+a₀) := by simp only [pow_add]
    _ ≤ X := hToX (by
      dsimp only [p]
      omega)
  have hB₁ : H m*N m ≤ X*B m := calc
    _ = (P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3)*((3:ℝ)^m*(3:ℝ)^m))*B m := by dsimp only [H,N]; ring
    _ ≤ (P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3)*(P^(2*m)*P^(2*m)))*B m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul (hThree m) (hThree m) (by positivity) (by positivity))
          (by positivity)) (zero_le_one.trans (hB m))
    _ = (P^(4*(m+1)+2*m+2*m)*Real.exp (8*((m:ℝ)+1)^3))*B m := by simp only [pow_add]; ring
    _ ≤ X*B m := by
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (hB m))
      apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
      · have h := Nat.mul_le_mul_right (m+1) hp
        exact pow_le_pow_right₀ hP₁ (by omega)
      · apply Real.exp_le_exp.mpr
        have hm₁ : (1:ℝ) ≤ (m:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm₁ hOrderPower)
          (by norm_num : (0:ℝ) ≤ 8)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity))
  have h₂ : (2:ℝ)^m ≤ X := ((pow_le_pow_left₀ zero_le_two hP m).trans
    (pow_le_pow_right₀ hP₁ (by
      have h := Nat.mul_le_mul_right (m+1) hp
      omega))).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hX : 2 ≤ X := (hP.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hP₁ (show 1 ≤ p by omega)))).trans hPX
  obtain ⟨hK₀,hK₁⟩ := acousticKineticTrace_growth_of_coefficient_bounds hX hbm h₂
    ⟨hS b,hSbudget⟩ ⟨hC₁.le,hC₁P.trans (hToX (by dsimp only [p]; omega))⟩
    ⟨mul_nonneg (hH b) (hN b).le,hB₀⟩ (mul_nonneg (hH m) (hN m).le) hB₁ (hB m)
    (norm_nonneg (coupledSobolevTraceSize b U W)) (norm_nonneg (coupledSobolevTraceSize m U W))
  have hXM : X^6 = M := by
    dsimp only [X,M]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
    congr 1
    · congr 1
      ring
    · congr 1
      push_cast
      ring
  rw [hXM] at hK₀ hK₁
  exact ⟨hEst.1.trans hK₀,hEst.2.trans hK₁⟩


end ChaplyginBlowup.Acoustic
