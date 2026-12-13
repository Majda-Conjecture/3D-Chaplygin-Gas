import ChaplyginBlowup.AcousticCommutatorPotentials
import ChaplyginBlowup.AcousticFiniteDensityCommutator
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.AcousticPressureSoundSpeedBudget
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! The density commutator in the actual pressure equation uses only
preceding derivatives of the pressure and raw forcing. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational

set_option maxHeartbeats 22300000 in
/-- A finite background through order `m+2` suffices for the order `m`
density commutator; both physical fields need only order `m-1`. -/
theorem exists_densityCommutator_bound_of_finite_background
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ {m : ℕ}, b < m →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    (∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (H : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
      (raw gradient : List Space → spaceFirstL2 T),
    HasSpatialWeakDerivativesTo (m-1) raw → HasSpatialWeakDerivativesTo (m-1) gradient →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), Γ [] t x = γ (t,x)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^b*B b ≤ P^a₀ →
    ∀ hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T),
    let A := piolaSlabMultiplierTo m H
    let V := raw-gradient
    let R (j : ℕ) := labelTimeSobolevNorm raw j+labelTimeSobolevNorm gradient j
    ∀ i : Fin m → Fin 3, let l := (List.ofFn i).map axis
      ‖spaceFirstSlabMultiplier hInv (spatialWeakCommutator A V l)‖ ≤
        P^(d*(m+1))*Real.exp ((d:ℝ)*((m:ℝ)+1)^4)*(R (m-1)+B m*R b) := by
  obtain ⟨K,hK,hEst⟩ := exists_tame_densityCommutator_norm_of_predecessor
  let e := Real.exp (8*((b:ℝ)+1)^3)
  have he : 0 < e := Real.exp_pos _
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (K+e) (by norm_num : (1:ℝ) < 2)
  let p := 8+4*(b+1)+k+a₀
  refine ⟨5*p,?_⟩
  intro T P hP m hbm c γ v ρ hRange H raw gradient hRaw hGrad G Γ E hG hΓ hG₀ hΓ₀ hv hc hγ
    B hLow hInv A V R i l
  let N (j : ℕ) := (3:ℝ)^j*B j
  let D (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)
  let X := P^(p*(m+1))*Real.exp ((p:ℝ)*((m:ℝ)+1)^4)
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hBack (j : ℕ) (hj : j ≤ m) := pressureBackground_derivative_norms_of_SobolevTrace j G Γ E
    (fun t l e hl => hG t l e (by omega))
    (fun t l e hl => hΓ t l e (by omega)) hG₀ hΓ₀ hv hc hγ
  have hB (j : ℕ) : 0 ≤ B j := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    positivity
  have hN (j : ℕ) : 0 < N j := by
    dsimp only [N,B,weightedInverseBackgroundSobolevNorm]
    positivity
  have hD (j : ℕ) : 0 < D j := by dsimp only [D]; positivity
  have hR (j : ℕ) : 0 ≤ R j := add_nonneg (labelTimeSobolevNorm_nonneg _ _) (labelTimeSobolevNorm_nonneg _ _)
  have hV (k j : ℕ) (hk : k ≤ j) : spatialWordMaximum V k ≤ R j := by
    apply sup'_le
    intro w _
    change ‖raw ((List.ofFn w).map axis)-gradient ((List.ofFn w).map axis)‖ ≤ R j
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_weakWord_le_maximum raw w).trans (spatialWordMaximum_le_labelTimeSobolevNorm raw hk))
      ((norm_weakWord_le_maximum gradient w).trans (spatialWordMaximum_le_labelTimeSobolevNorm gradient hk)))
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0:ℝ) T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hSlab := ae_on_time_cylinder measurableSet_Icc hTime
  have hInvNorm : ‖spaceFirstSlabMultiplier hInv‖ ≤ P := by
    have hPoint : ∀ᵐ z ∂labelSlabMeasure T,
        ‖densityOperator (fun x => (ρ z.1 x)⁻¹) z.2‖ ≤ P := by
      filter_upwards [hSlab] with z hz
      obtain ⟨hc₁,hc₂⟩ := hRange z.1 hz.1 z.2
      change ‖((c z)⁻¹)⁻¹ • (1:Space →L[ℝ] Space)‖ ≤ P
      rw [inv_inv,norm_smul,Real.norm_of_nonneg ((inv_nonneg.mpr hP₀).trans hc₁),norm_one,mul_one]
      exact hc₂
    apply ContinuousLinearMap.opNorm_le_bound _ hP₀
    intro w
    obtain ⟨f,rfl⟩ := (spaceFirstSlabEquiv T).surjective w
    simp only [spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
    exact (boundedL2Multiplier hInv).le_of_opNorm_le (boundedL2Multiplier_norm_le hInv hP₀ hPoint) f
  have hField : HasSpatialWeakDerivativesTo (m-1) V :=
    fun l e hl => (hRaw l e hl).sub (hGrad l e hl)
  have hComm := hEst hb hbm H V hField (mul_pos (hD b) (hN b)) (mul_pos (hD m) (hN m)).le
    (hR b) (hR (m-1)) (fun j hj => hV j b hj) (fun j hj => hV j (m-1) hj) (by
      filter_upwards [hTime] with t ht
      let t₀ : Icc (0:ℝ) T := ⟨t,ht⟩
      have hL := ((hBack b hbm.le).2 t₀).2.1
      have hM := ((hBack m le_rfl).2 t₀).2.1
      exact inverseSoundDensity_coefficient_bounds hP (by omega) hbm.le (hRange t ht) (hc t₀)
        (hN b) (hN m) (fun j hj => (hM j hj).1) (fun j hj => (hL j hj).2) (fun j hj => (hM j hj).2)
    ) i
  have hKP : K+e ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)
  have hkP : K ≤ P^k := (le_add_of_nonneg_right he.le).trans hKP
  have heP : e ≤ P^k := (le_add_of_nonneg_left hK.le).trans hKP
  have hPX : P^(p*(m+1)) ≤ X := le_mul_of_one_le_right (pow_nonneg hP₀ _)
    (Real.one_le_exp (by positivity))
  have hToX {c : ℕ} (hc : c ≤ p*(m+1)) : P^c ≤ X := (pow_le_pow_right₀ hP₁ hc).trans hPX
  have hFixed (c : ℕ) (hc : c ≤ p) : P^c ≤ X := hToX (hc.trans (by
    simpa only [mul_one] using Nat.mul_le_mul_left p (show 1 ≤ m+1 by omega)))
  have hX₀ : 0 ≤ X := by dsimp only [X]; positivity
  have hThree {c : ℕ} (hc : c ≤ m) : (3:ℝ)^c ≤ X := calc
    _ ≤ (P^2)^c := pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP 2)) _
    _ = P^(2*c) := (pow_mul _ _ _).symm
    _ ≤ X := hToX (by
      have hp : 8*(m+1) ≤ p*(m+1) := Nat.mul_le_mul_right _ (by dsimp only [p]; omega)
      omega)
  have hDl : D b*N b ≤ X := calc
    _ ≤ (P^(4*(b+1))*P^k)*P^a₀ := mul_le_mul
      (mul_le_mul_of_nonneg_left heP (pow_nonneg hP₀ _)) hLow (hN b).le (by positivity)
    _ = P^(4*(b+1)+k+a₀) := by simp only [pow_add]
    _ ≤ X := hFixed _ (by dsimp only [p]; omega)
  have hDh : D m*N m ≤ X*B m := calc
    _ = (P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3)*(3:ℝ)^m)*B m := by dsimp only [D,N]; ring
    _ ≤ (P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3)*(P^2)^m)*B m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans
          (pow_le_pow_left₀ zero_le_two hP 2)) _) (by positivity)) (hB m)
    _ = (P^(4*(m+1)+2*m)*Real.exp (8*((m:ℝ)+1)^3))*B m := by
      rw [show (P^2)^m = P^(2*m) from (pow_mul P 2 m).symm,pow_add P (4*(m+1)) (2*m)]
      ring
    _ ≤ X*B m := by
      apply mul_le_mul_of_nonneg_right _ (hB m)
      apply mul_le_mul (pow_le_pow_right₀ hP₁ _) _ (Real.exp_pos _).le (by positivity)
      · have hp : 8*(m+1) ≤ p*(m+1) := Nat.mul_le_mul_right _ (by dsimp only [p]; omega)
        omega
      · apply Real.exp_le_exp.mpr
        have hm : 1 ≤ (m:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
        exact mul_le_mul (by exact_mod_cast (show 8 ≤ p by dsimp only [p]; omega))
          (pow_le_pow_right₀ hm (by decide : (3:ℕ) ≤ 4)) (by positivity) (by positivity)
  have hTwo : (2:ℝ)^m ≤ X := (pow_le_pow_left₀ zero_le_two (by norm_num : (2:ℝ) ≤ 3) m).trans
    (hThree le_rfl)
  have hExp : X^5 = P^((5*p)*(m+1))*Real.exp (((5*p:ℕ):ℝ)*((m:ℝ)+1)^4) := by
    dsimp only [X]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
    congr 1
    · congr 1
      ring
    · congr 1
      push_cast
      ring
  calc
    _ ≤ P*‖spatialWeakCommutator A V l‖ := (spaceFirstSlabMultiplier hInv).le_of_opNorm_le hInvNorm _
    _ ≤ P*(K*(2:ℝ)^m*((D m*N m)*((3:ℝ)^(b+1)*R b)+(D b*N b)*((3:ℝ)^m*R (m-1)))) :=
      mul_le_mul_of_nonneg_left hComm hP₀
    _ ≤ X*(X*X*((X*B m)*(X*R b)+X*(X*R (m-1)))) := by
      have hRlow : 0 ≤ (3:ℝ)^(b+1)*R b := mul_nonneg (by positivity) (hR b)
      have hRprev : 0 ≤ (3:ℝ)^m*R (m-1) := mul_nonneg (by positivity) (hR (m-1))
      have hSum : 0 ≤ (D m*N m)*((3:ℝ)^(b+1)*R b)+(D b*N b)*((3:ℝ)^m*R (m-1)) :=
        add_nonneg (mul_nonneg (mul_pos (hD m) (hN m)).le hRlow)
          (mul_nonneg (mul_pos (hD b) (hN b)).le hRprev)
      refine mul_le_mul (by simpa only [pow_one] using hFixed 1 (by dsimp only [p]; omega)) ?_
        (mul_nonneg (mul_nonneg hK.le (by positivity)) hSum) hX₀
      refine mul_le_mul (mul_le_mul (hkP.trans (hFixed k (by dsimp only [p]; omega))) hTwo
        (by positivity) hX₀) ?_ hSum (mul_nonneg hX₀ hX₀)
      exact add_le_add (mul_le_mul hDh
        (mul_le_mul_of_nonneg_right (hThree (by omega : b+1 ≤ m)) (hR b)) hRlow (mul_nonneg hX₀ (hB m)))
        (mul_le_mul hDl (mul_le_mul_of_nonneg_right (hThree le_rfl) (hR (m-1))) hRprev hX₀)
    _ = X^5*(R (m-1)+B m*R b) := by ring
    _ = _ := by rw [hExp]

end ChaplyginBlowup.Acoustic
