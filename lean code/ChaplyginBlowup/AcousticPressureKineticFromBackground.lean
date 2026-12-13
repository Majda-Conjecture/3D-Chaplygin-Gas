import ChaplyginBlowup.AcousticPressureKineticNorm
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
theorem exists_soundPowerPair_Sobolev_bounds_of_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ d : ℕ, 2 ≤ d ∧
    ∀ {T P q : ℝ}, 0 ≤ T → 2 ≤ P → |q| ≤ 3 → ∀ {m : ℕ}, b ≤ m →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ n t, HasSpatialWeakDerivativesTo n (fun l => G l t)) →
    (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Γ l t)) →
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
  obtain ⟨C₁,hC₁,hKin⟩ := exists_soundPowerPair_Sobolev_bounds A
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
  have hD (t : I) : ContDiff ℝ ∞ (D t) := by
    have hPow := (hc t).rpow_const_of_ne (p := q) (fun x =>
      ((inv_pos.mpr hP₀).trans_le (hRange t x).1).ne')
    exact contDiff_const.add ((hPow.sub contDiff_const).smul contDiff_const)
  have hBack (j : ℕ) := pressureBackground_derivative_norms_of_SobolevTrace j G Γ E
    (hG (j+2)) (hΓ (j+1)) hG₀ hΓ₀ hv hc hγ
  have hN (j : ℕ) : 0 < N j := mul_pos (by positivity) (zero_lt_one.trans_le (hBack j).1)
  have hS (j : ℕ) : 0 ≤ S j :=
    add_nonneg (norm_nonneg _) (mul_nonneg hC₀.le
      (mul_nonneg (mul_nonneg (pow_nonneg hP₀.le _) (Real.exp_pos _).le) (hN (j+2)).le))
  have hH (j : ℕ) : 0 ≤ H j :=
    mul_nonneg (mul_nonneg (pow_nonneg hP₀.le _) (Real.exp_pos _).le) (by positivity)
  have hSpt (t : I) (l : List (Fin 3)) {j : ℕ} (hl : l.length ≤ j) (x : Space) :
      ‖orderedDerivative (l.map axis) (D t) x‖ ≤ S j :=
    hSup hP hq j (fun x => c (t,x)) (hc t) (hRange t)
      (hN (j+2)) ((hBack (j+2)).2 t).2.1 l hl x
  obtain ⟨s,hs,hsCap⟩ := exists_uniformSpatialDerivativeCaps_of_coordinateCap hD S
    (fun l t x => hSpt t l le_rfl x)
  have hCoord (t : I) (l : List (Fin 3)) {j : ℕ} (hl : l.length ≤ j) :
      let u := orderedDerivative (l.map axis) (fun x => c (t,x)-1)
      MemLp u 2 (volume : Measure Space) ∧ lpNorm u 2 volume ≤ N j := by
    intro u
    have h := ((hBack j).2 t).2.1 l.length hl
    have h' := orderedCoordinate_norm_le_iterated ((hc t).sub contDiff_const) l h.1
    exact ⟨h'.1,h'.2.trans h.2⟩
  have hEst := hKin hP hq hb hbm c hc hRange U W V hW hV hRep s hs (hN b) (hN m) (hS b)
    (fun l hl => hsCap _ _ (fun t x => hSpt t l hl x))
    (fun t l hl => (hCoord t l hl).1) (fun t l hl => (hCoord t l hl).2) (fun t l hl => (hCoord t l hl).2)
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
    _ = P^p := by rw [← pow_succ'] <;> congr 1 <;> omega
    _ ≤ X := hPX
  have hMon := weightedInverseBackgroundSobolevNorm_monotone G Γ E
  have hNb : N b ≤ P^a₀ := (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : b ≤ b+2))
    (hMon (by omega : b ≤ b+2)) (zero_le_one.trans (hBack b).1) (by positivity)).trans hLow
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
          (by positivity)) (zero_le_one.trans (hBack m).1)
    _ = (P^(4*(m+1)+2*m+2*m)*Real.exp (8*((m:ℝ)+1)^3))*B m := by simp only [pow_add]; ring
    _ ≤ X*B m := by
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (hBack m).1)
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
    ⟨mul_nonneg (hH b) (hN b).le,hB₀⟩ (mul_nonneg (hH m) (hN m).le) hB₁ (hBack m).1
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

set_option maxHeartbeats 18000000 in
/-- Read the physical acoustic norm from the highest-order kinetic words.
Lower kinetic derivatives come from the preceding physical norm, and the
high sound-speed coefficient is paired with the fixed low norm. -/
theorem exists_acousticPhysicalTrace_bound_of_kineticTop
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d : ℕ, 2 ≤ d ∧
    ∀ {T P : ℝ} {hT : 0 < T}, 2 ≤ P → ∀ {m : ℕ}, b < m →
    ∀ {c f γ : SpaceTime → ℝ} {v J : SpaceTime → Space}
      (Z : AcousticDriveSolution T hT c v f J),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ n t, HasSpatialWeakDerivativesTo n (fun l => G l t)) →
    (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (U : List Space → Trace T SpatialL2) (V W : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t)) → V [] = Z.energyTrace →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) →
    (∀ t : I, (Z.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    let L (j : ℕ) := ‖coupledSobolevTraceSize j U W‖
    ∀ {K : ℝ}, 0 ≤ K →
    (∀ i : Fin m → Fin 3, ‖V ((List.ofFn i).map axis)‖ ≤ K) →
    ‖spatialSobolevTraceSize W m‖ ≤
      P^(d*(m+1))*Real.exp ((d:ℝ)*((m:ℝ)+1)^4)*
        (‖spatialSobolevTraceSize U m‖+K+L (m-1)+B m*L b) := by
  obtain ⟨d,hd,hPower⟩ := exists_soundPowerPair_Sobolev_bounds_of_background A b a₀ hb
  refine ⟨4*d,by omega,?_⟩
  intro T P hT hP m hbm c f γ v J Z I hRange hv hc hγ G Γ E hG hΓ hG₀ hΓ₀ B hLow
    U V W hV hV₀ hW hRep L K hK hTop
  let S := (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  let C (k : ℕ) := P^(d*(k+1))*Real.exp ((d:ℝ)*((k:ℝ)+1)^4)
  let D := ‖spatialSobolevTraceSize U m‖+K+L (m-1)+B m*L b
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hC₀ (k : ℕ) : 0 ≤ C k := by dsimp only [C]; positivity
  have hCMon : Monotone C := by
    intro k l hkl
    apply mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left d (Nat.succ_le_succ hkl)))
      _ (Real.exp_pos _).le (by positivity)
    have hkl₀ : (k:ℝ) ≤ (l:ℝ) := by exact_mod_cast hkl
    have hkl' : (k:ℝ)+1 ≤ (l:ℝ)+1 := add_le_add hkl₀ le_rfl
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hkl' 4) (by positivity))
  have hPowBudget (k : ℕ) (hk : k ≤ d*(m+1)) : P^k ≤ C m :=
    (pow_le_pow_right₀ hP₁ hk).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hdM : m+1 ≤ d*(m+1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (m+1) (show 1 ≤ d by omega)
  have hC₂ : 2 ≤ C m :=
    hP.trans (by simpa only [pow_one] using hPowBudget 1 (by omega))
  have hTwo : (2:ℝ)^m ≤ C m :=
    (pow_le_pow_left₀ zero_le_two hP m).trans (hPowBudget m (by omega))
  have hB (k : ℕ) : 0 ≤ B k := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hD : 0 ≤ D := add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) hK) (norm_nonneg _))
    (mul_nonneg (hB _) (norm_nonneg _))
  have hBgD : B m*L b ≤ D :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg (norm_nonneg _) hK) (norm_nonneg _))
  have hUD : ‖spatialSobolevTraceSize U m‖ ≤ D := by
    dsimp only [D]
    linarith only [hK,norm_nonneg (coupledSobolevTraceSize (m-1) U W),
      mul_nonneg (hB m) (norm_nonneg (coupledSobolevTraceSize b U W))]
  have hKD : K ≤ D := by
    dsimp only [D]
    linarith only [norm_nonneg (spatialSobolevTraceSize U m),
      norm_nonneg (coupledSobolevTraceSize (m-1) U W),
      mul_nonneg (hB m) (norm_nonneg (coupledSobolevTraceSize b U W))]
  have hNonzero (t : I) (x : Space) : c (t,x) ≠ 0 :=
    ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange t x).1).ne'
  have hPos (t : I) (x : Space) : 0 ≤ c (t,x) :=
    (inv_nonneg.mpr (zero_le_one.trans hP₁)).trans (hRange t x).1
  have hKinetic (t : I) : ∀ᵐ x ∂(volume : Measure Space),
      V [] t x = (ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^(-2:ℝ)-1) • S) (W [] t x) := by
    rw [hV₀]
    exact Z.kineticTrace_eq_soundPowerMultiplier (W []) hPos hRep t
  have hPhysical (t : I) : ∀ᵐ x ∂(volume : Measure Space),
      W [] t x = (ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^(2:ℝ)-1) • S) (V [] t x) := by
    rw [hV₀]
    exact Z.symmetricTrace_eq_soundPowerMultiplier (W []) hNonzero hRep t
  have hLowKinetic := (hPower hT.le hP (q := (-2:ℝ)) (by norm_num) hbm.le c γ v
    hRange hv hc hγ G Γ E hG hΓ hG₀ hΓ₀ hLow U W V hW hV hKinetic).1
  have hPrevKinetic := (hPower hT.le hP (q := (-2:ℝ)) (by norm_num)
    (show b ≤ m-1 by omega) c γ v hRange hv hc hγ G Γ E hG hΓ hG₀ hΓ₀ hLow U W V
    (fun t l e hl => hW t l e (hl.trans_le (Nat.sub_le m 1)))
    (fun t l e hl => hV t l e (hl.trans_le (Nat.sub_le m 1))) hKinetic).2
  have hBMono := weightedInverseBackgroundSobolevNorm_monotone G Γ E
  have hPrevD : L (m-1)+B (m-1)*L b ≤ D := by
    have h := mul_le_mul_of_nonneg_right (hBMono (Nat.sub_le m 1))
      (norm_nonneg (coupledSobolevTraceSize b U W))
    dsimp only [D]
    linarith only [h,hK,norm_nonneg (spatialSobolevTraceSize U m)]
  have hPrev : ‖spatialSobolevTraceSize V (m-1)‖ ≤ C m*D :=
    (norms_le_coupledSobolevTraceSize (m-1) U V).2.trans (hPrevKinetic.trans
      (mul_le_mul (hCMon (Nat.sub_le m 1)) hPrevD
        (add_nonneg (norm_nonneg _) (mul_nonneg (hB _) (norm_nonneg _))) (hC₀ m)))
  have hWords (k : ℕ) (hk : k ≤ m) (i : Fin k → Fin 3) :
      ‖V ((List.ofFn i).map axis)‖ ≤ C m*D := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact (hTop i).trans (hKD.trans (le_mul_of_one_le_left hD (one_le_two.trans hC₂)))
    · exact (norm_coordinate_traceWord_le_sobolevTraceSize V
        (show k ≤ m-1 by omega) i).trans hPrev
  have hSize : ‖spatialSobolevTraceSize V m‖ ≤ (C m)^2*D :=
    (spatialSobolevTraceSize_le_of_wordBounds m V (mul_nonneg (hC₀ m) hD) hWords).trans
      ((mul_le_mul_of_nonneg_right hTwo (mul_nonneg (hC₀ m) hD)).trans_eq (by ring))
  have hBgLow : B m*‖coupledSobolevTraceSize b U V‖ ≤ C m*D := calc
    _ ≤ B m*(C m*L b) := mul_le_mul_of_nonneg_left hLowKinetic (hB m)
    _ = C m*(B m*L b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBgD (hC₀ m)
  have hRecover := (hPower hT.le hP (q := (2:ℝ)) (by norm_num) hbm.le c γ v
    hRange hv hc hγ G Γ E hG hΓ hG₀ hΓ₀ hLow U V W hV hW hPhysical).2
  have hSum : 1+(C m)^2+C m ≤ (C m)^3 := calc
    _ ≤ (C m)^2+(C m)^2 := by
      have h := mul_le_mul_of_nonneg_right hC₂ (hC₀ m)
      nlinarith only [hC₂,h]
    _ = 2*(C m)^2 := by ring
    _ ≤ C m*(C m)^2 := mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _)
    _ = _ := by ring
  have hFactor : (C m)^4 =
      P^((4*d)*(m+1))*Real.exp (((4*d:ℕ):ℝ)*((m:ℝ)+1)^4) := by
    dsimp only [C]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
    congr 1
    · congr 1
      ring
    · congr 1
      push_cast
      ring
  calc
    _ ≤ C m*(‖coupledSobolevTraceSize m U V‖+B m*‖coupledSobolevTraceSize b U V‖) :=
      (norms_le_coupledSobolevTraceSize m U W).2.trans hRecover
    _ ≤ C m*((D+(C m)^2*D)+C m*D) :=
      mul_le_mul_of_nonneg_left (add_le_add ((norm_coupledSobolevTraceSize_le m U V).trans
        (add_le_add hUD hSize)) hBgLow) (hC₀ m)
    _ = C m*((1+(C m)^2+C m)*D) := by ring
    _ ≤ C m*((C m)^3*D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSum hD) (hC₀ m)
    _ = _ := by rw [← hFactor]; ring

end ChaplyginBlowup.Acoustic
