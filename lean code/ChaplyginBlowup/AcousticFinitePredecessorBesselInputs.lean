import ChaplyginBlowup.AcousticJacobiValueSobolev
import ChaplyginBlowup.AcousticFiniteKineticFromBackground
import ChaplyginBlowup.AcousticPredecessorBesselInputs
import ChaplyginBlowup.FiniteTraceSpatialMultiplier

/-! On the same predecessor acoustic solution, form σ/c, cσ and the
potential gradient with finite Sobolev data, then take their time-L²
slices. The sound coefficient uses its actual first power or reciprocal. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz HasContinuousBoundedSpatialDerivativesTo

private theorem finiteSoundUnitPowerMultiplier_of_background
    (m : ℕ) {T cMin q : ℝ} (hcMin : 0 < cMin) (hq : q = -1 ∨ q = 1)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (Afar P₀ : AcousticFibre →L[ℝ] AcousticFibre) :
    HasContinuousBoundedSpatialDerivativesTo m
      (fun (t : Icc (0:ℝ) T) x => Afar+((c (t,x))^q-1) • P₀) := by
  let I := Icc (0:ℝ) T
  let c₀ (t : I) (x : Space) := c (t,x)
  let g (t : I) (x : Space) := energyPairMap (c₀ t x-1,v (t,x))
  have hg (t : I) : ContDiff ℝ ∞ (g t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hJ := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace
    (n := m) le_rfl G g hg hG hG₀
  have hC := hJ.map (WithLp.fstL 2 ℝ ℝ Space) hg
  have hC' : HasContinuousBoundedSpatialDerivativesTo m c₀ := by
    change HasContinuousBoundedSpatialDerivativesTo m (fun t x => c₀ t x-1) at hC
    simpa only [sub_add_cancel] using hC.add
      (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
  have hPow : HasContinuousBoundedSpatialDerivativesTo m (fun t x => (c₀ t x)^q) := by
    rcases hq with rfl | rfl
    · simpa only [Real.rpow_neg_one] using hC'.inv hcMin hc hLo
    · simpa only [Real.rpow_one] using hC'
  have hPowDiff (t : I) : ContDiff ℝ ∞ (fun x => (c₀ t x)^q) :=
    (hc t).rpow_const_of_ne (fun x => (hcMin.trans_le (hLo t x)).ne')
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight P₀
  have hPert := (hPow.sub (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
    hPowDiff (fun _ => contDiff_const)).map L (fun t => (hPowDiff t).sub contDiff_const)
  exact (HasContinuousBoundedSpatialDerivativesTo.const Afar).add hPert
    (fun _ => contDiff_const) (fun t => L.contDiff.comp ((hPowDiff t).sub contDiff_const))

set_option maxHeartbeats 22000000 in
/-- Actual sound and inverse-sound comparison with finite background
regularity and high coefficient norms only on the fixed low field. -/
private theorem exists_soundUnitPair_finiteSobolev_bounds_of_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ d : ℕ, 2 ≤ d ∧
    ∀ {T P q : ℝ}, 0 ≤ T → 2 ≤ P → (q = -1 ∨ q = 1) → ∀ {m : ℕ}, b ≤ m →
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
    finiteSoundUnitPowerMultiplier_of_background m (inv_pos.mpr hP₀)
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


set_option maxHeartbeats 13000000 in
theorem AcousticDriveSolution.exists_finitePredecessorSoundPowerTrace_of_slices
    {T cMin : ℝ} {hT : 0 < T} (hcMin : 0 < cMin)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (n : ℕ)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (W : List Space → Trace T EnergySpace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t))
    (hW₀ : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd))
    {s : ℝ} (hs : s = -1 ∨ s = 1) :
    let P : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    let A (t : Icc (0:ℝ) T) (x : Space) :=
      ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^s-1) • P
    ∃ V : List Space → Trace T EnergySpace,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), V [] t x = A t x (W [] t x)) ∧
      ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = energyPairMap
          ((if s = -1 then c (t,x)*Y.state.p (t,x) else c (t,x)^3*Y.state.p (t,x)),
            Y.state.q (t,x)) := by
  intro P A
  let I := Icc (0:ℝ) T
  let c₀ (t : I) (x : Space) := c (t,x)
  have hcs (t : I) : ContDiff ℝ ∞ (c₀ t) := hc t
  have hAcont := finiteSoundUnitPowerMultiplier_of_background n hcMin hs c v hcs hv hLo G hG hG₀
    (ContinuousLinearMap.id ℝ AcousticFibre) P
  have hA (t : I) : ContDiff ℝ ∞ (A t) :=
    contDiff_const.add ((((hcs t).rpow_const_of_ne (fun x => (hcMin.trans_le (hLo t x)).ne')).sub
      contDiff_const).smul contDiff_const)
  obtain ⟨V,hV,hV₀⟩ := exists_finite_trace_spatialJets_of_continuousMultiplier n A hA hAcont W hW
  refine ⟨V,hV,hV₀,?_⟩
  intro t
  filter_upwards [hV₀ t,hW₀ t,Y.trace_rep t] with x hVx hWx hYx
  have hState := hYx.trans hWx
  have hP : Y.state.p (t,x) = ((c (t,x))^2)⁻¹*(W [] t x).fst :=
    congrArg (fun z : AcousticFibre => z.fst) hState
  have hQ : Y.state.q (t,x) = (W [] t x).snd :=
    congrArg (fun z : AcousticFibre => z.snd) hState
  have hcne : c (t,x) ≠ 0 := (hcMin.trans_le (hLo t x)).ne'
  have hScalar : (W [] t x).fst = (c (t,x))^2*Y.state.p (t,x) := by
    rw [hP,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hcne),one_mul]
  rw [hVx,hQ]
  change (ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^s-1) • P) (W [] t x) = _
  rw [add_apply,id_apply,smul_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (W [] t x).fst+((c (t,x))^s-1)*(W [] t x).fst =
      if s = -1 then c (t,x)*Y.state.p (t,x) else c (t,x)^3*Y.state.p (t,x)
    rw [hScalar]
    rcases hs with h | h
    · rw [h,if_pos rfl,Real.rpow_neg_one]
      field_simp [hcne]
      <;> ring
    · rw [h,if_neg (by norm_num : (1:ℝ) ≠ -1),Real.rpow_one]
      ring
  · change (W [] t x).snd+((c (t,x))^s-1) • (0:Space) = (W [] t x).snd
    rw [smul_zero,add_zero]

set_option maxHeartbeats 13000000 in
theorem AcousticDriveSolution.exists_finitePredecessorSoundPowerTrace
    {T cMin : ℝ} {hT : 0 < T} (hcMin : 0 < cMin)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (n : ℕ)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (W : List Space → Trace T EnergySpace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t))
    (hW₀ : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd))
    {s : ℝ} (hs : s = -1 ∨ s = 1) :
    let P : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    let A (t : Icc (0:ℝ) T) (x : Space) :=
      ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^s-1) • P
    ∃ V : List Space → Trace T EnergySpace,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), V [] t x = A t x (W [] t x)) ∧
      ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = energyPairMap
          ((if s = -1 then c (t,x)*Y.state.p (t,x) else c (t,x)^3*Y.state.p (t,x)),
            Y.state.q (t,x)) := by
  have hcSlice (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => c (t,x)) :=
    contDiffOn_univ.mp (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  exact Y.exists_finitePredecessorSoundPowerTrace_of_slices hcMin hcSlice hLo hv G n hG hG₀ W hW hW₀ hs

set_option maxHeartbeats 11000000 in
private theorem exists_finitePredecessorSoundComponent_timeJets {T : ℝ} (hT : 0 < T) {n : ℕ}
    (V : List Space → Trace T EnergySpace) (hV : ∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t))
    (L : AcousticFibre →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1)
    (g : SpaceTime → ℝ) (G : TimeL2 T ScalarL2)
    (hTrace : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), L (V [] t x) = (g (t,x):ℂ))
    (hG : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), G t x = g (t,x)) :
    ∃ Z : List Space → TimeL2 T Sobolev.SpatialL2,
      Z [] = (complexifySpatialL2.compLpL 2 (timeMeasure T)) G ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧
      ∀ k : ℕ, ∀ I : List (Fin 3), I.length ≤ k →
        ‖Z (I.map axis)‖ ≤ Real.sqrt T*‖spatialSobolevTraceSize V k‖ := by
  let I := Icc (0:ℝ) T
  let L₂ := L.compLpL 2 (volume : Measure Space)
  let W (l : List Space) : Trace T Sobolev.SpatialL2 := L₂.compLeftContinuous ℝ I (V l)
  let Z (l : List Space) := traceToLp hT.le (W l)
  have hW (t : I) : HasSpatialWeakDerivativesTo n (fun l => W l t) :=
    fun l e hl => (hV t l e hl).compLpL L
  have hZ : HasTimeL2SpatialWeakDerivativesTo n Z := (predecessor_traceToLp_spatialWord_bound hT.le W hW).1
  have hL₂ : ‖L₂‖ ≤ 1 := L.norm_compLpL_le.trans hL
  have hWnorm (l : List Space) : ‖W l‖ ≤ ‖V l‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖L₂ (V l t)‖ ≤ ‖V l‖
    exact ((L₂.le_of_opNorm_le hL₂ (V l t)).trans_eq (one_mul _)).trans ((V l).norm_coe_le_norm t)
  let B : Trace T Sobolev.SpatialL2 →L[ℝ] TimeL2 T Sobolev.SpatialL2 := traceToLp hT.le
  have hB : ‖B‖ ≤ Real.sqrt T := by
    unfold B traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  refine ⟨Z,?_,hZ,?_⟩
  · let E := complexifySpatialL2.compLpL 2 (timeMeasure T)
    have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0:ℝ) T :=
      (ae_timeInterior T).mono fun _ ht => Ioo_subset_Icc_self ht
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le (W []),complexifySpatialL2.coeFn_compLpL G,hTime,hG]
      with t hZt hEt ht hGt
    let t₀ : I := ⟨t,ht⟩
    change Z [] t = W [] (projIcc 0 T hT.le t) at hZt
    change E G t = complexifySpatialL2 (G t) at hEt
    rw [hZt,hEt,show projIcc 0 T hT.le t = t₀ from projIcc_of_mem hT.le ht]
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (V [] t₀),Complex.ofRealCLM.coeFn_compLpL (G t),hTrace t₀,hGt]
      with x hVx hEx hTraceX hGx
    change L₂ (V [] t₀) x = complexifySpatialL2 (G t) x
    rw [show L₂ (V [] t₀) x = L (V [] t₀ x) from hVx,hTraceX]
    change (g (t,x):ℂ) = complexifySpatialL2 (G t) x
    rw [show complexifySpatialL2 (G t) x = (G t x:ℂ) from hEx,hGx]
  · intro k w hw
    let l := w.map axis
    have hVword : ‖V l‖ ≤ ‖spatialSobolevTraceSize V k‖ := by
      simpa only [l,List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize V hw w.get
    exact (B.le_of_opNorm_le hB (W l)).trans
      (mul_le_mul_of_nonneg_left ((hWnorm l).trans hVword) (Real.sqrt_nonneg _))

set_option maxHeartbeats 22500000 in
theorem AcousticDriveSolution.exists_finitePredecessorBesselInput_timeSobolev_of_slices
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a : ℕ) (hb : 4 ≤ b)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ dFixed d : ℕ,
    ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → Real.sqrt T ≤ P^a → ∀ {n : ℕ}, b ≤ n →
    ∀ {c f γ : SpaceTime → ℝ} {v J : SpaceTime → Space},
    ∀ (Y : AcousticDriveSolution T hT c v f J),
    let I := Icc (0:ℝ) T
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) → (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+1) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    ∀ (Z₀ H₀ : TimeL2 T ScalarL2) (Q₀ : Fin 3 → TimeL2 T ScalarL2),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Z₀ t x = c (t,x)*Y.state.p (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, H₀ t x = c (t,x)^3*Y.state.p (t,x)) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Q₀ i t x = Y.state.q (t,x) i) →
    let L := complexifySpatialL2.compLpL 2 (timeMeasure T)
    let Aco (j : ℕ) := ‖coupledSobolevTraceSize j U W‖
    let Low := P^dFixed*Aco b
    let High := P^(d*(n+1))*Real.exp ((d:ℝ)*((n:ℝ)+1)^orderPower)*(Aco n+B n*Aco b)
    ∃ (Z H : List Space → TimeL2 T Sobolev.SpatialL2)
      (Q : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2),
      Z [] = L Z₀ ∧ H [] = L H₀ ∧ (∀ i, Q i [] = L (Q₀ i)) ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧ HasTimeL2SpatialWeakDerivativesTo n H ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Z [] t x = (c (t,x)*Y.state.p (t,x):ℝ)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, H [] t x = (c (t,x)^3*Y.state.p (t,x):ℝ)) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Q i [] t x = (Y.state.q (t,x) i:ℂ)) ∧
      (∀ (l : List (Fin 3)), l.length ≤ b → ‖Z (l.map axis)‖ ≤ Low ∧ ‖H (l.map axis)‖ ≤ Low ∧
        ∀ i, ‖Q i (l.map axis)‖ ≤ Low) ∧
      (∀ (l : List (Fin 3)), l.length ≤ n → ‖Z (l.map axis)‖ ≤ High ∧ ‖H (l.map axis)‖ ≤ High ∧
        ∀ i, ‖Q i (l.map axis)‖ ≤ High) ∧
      ∃ V : (Bool × Fin 3) → List Space → Trace T Sobolev.SpatialL2,
        (∀ j t, HasSpatialWeakDerivativesTo n (fun l => V j l t)) ∧
        (∀ j, V j [] (leftEndpoint hT.le) = 0) ∧
        (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (V (true,j) []) t = L Z₀ t) ∧
        (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (V (false,j) []) t = L (Q₀ j) t) ∧
        (∀ j t k, k ≤ b → Real.sqrt T * spatialWordMaximum (fun l => V j l t) k ≤ Low) ∧
        ∀ j t k, k ≤ n → Real.sqrt T * spatialWordMaximum (fun l => V j l t) k ≤ High := by
  obtain ⟨d,_,hSound⟩ := exists_soundUnitPair_finiteSobolev_bounds_of_background A b a hb orderPower hOrderPower
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.exp ((d:ℝ)*((b:ℝ)+1)^orderPower)) (by norm_num : (1:ℝ) < 2)
  refine ⟨d*(b+1)+k+a,d+a,?_⟩
  intro T P hT hP hTs n hbn c f γ v J Y I hc hRange hv hγ G Γ E hG hΓ hG₀ hΓ₀ B hLow U W hW hW₀
    Z₀ H₀ Q₀ hZ₀ hH₀ hQ₀ L Aco Low High
  have hPpos := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hcMin : 0 < P⁻¹ := inv_pos.mpr hPpos
  have hcLo (t : I) (x : Space) : P⁻¹ ≤ c (t,x) := (hRange t x).1
  have hcSpatial (t : I) : ContDiff ℝ ∞ (fun x : Space => c (t,x)) := hc t
  obtain ⟨Vinv,hVinv,hVinvop,hVinv₀⟩ := Y.exists_finitePredecessorSoundPowerTrace_of_slices hcMin hc hcLo hv G n
    (fun t l e hl => hG t l e (hl.trans_le (le_max_left _ _))) hG₀ W hW hW₀ (s := -1) (Or.inl rfl)
  obtain ⟨Vdirect,hVdirect,hVdirectop,hVdirect₀⟩ := Y.exists_finitePredecessorSoundPowerTrace_of_slices hcMin hc hcLo hv G n
    (fun t l e hl => hG t l e (hl.trans_le (le_max_left _ _))) hG₀ W hW hW₀ (s := 1) (Or.inr rfl)
  let Rₛ : AcousticFibre →L[ℝ] ℂ := Complex.ofRealCLM.comp (WithLp.fstL 2 ℝ ℝ Space)
  let Rᵥ (i : Fin 3) : AcousticFibre →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space))
  have hRₛ : ‖Rₛ‖ ≤ 1 := by
    apply Rₛ.opNorm_le_bound zero_le_one
    intro u
    change ‖(u.fst:ℂ)‖ ≤ 1*‖u‖
    simpa only [Complex.norm_real,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) u
  have hRᵥ (i : Fin 3) : ‖Rᵥ i‖ ≤ 1 := by
    apply (Rᵥ i).opNorm_le_bound zero_le_one
    intro u
    change ‖(u.snd i:ℂ)‖ ≤ 1*‖u‖
    simpa only [Complex.norm_real,one_mul] using
      (PiLp.norm_apply_le u.snd i).trans (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u)
  have hZrep (t : I) : ∀ᵐ x ∂volume, Rₛ (Vinv [] t x) = ((c (t,x)*Y.state.p (t,x):ℝ):ℂ) :=
    (hVinv₀ t).mono fun x hx => by rw [hx,if_pos rfl] <;> rfl
  have hHrep (t : I) : ∀ᵐ x ∂volume, Rₛ (Vdirect [] t x) = ((c (t,x)^3*Y.state.p (t,x):ℝ):ℂ) :=
    (hVdirect₀ t).mono fun x hx => by
      rw [hx,if_neg (by norm_num : (1:ℝ) ≠ -1)] <;> rfl
  have hQrep (i : Fin 3) (t : I) : ∀ᵐ x ∂volume, Rᵥ i (Vinv [] t x) = (Y.state.q (t,x) i:ℂ) :=
    (hVinv₀ t).mono fun x hx => by rw [hx] <;> rfl
  obtain ⟨Z,hZBase,hZ,hZbound⟩ := exists_finitePredecessorSoundComponent_timeJets hT Vinv hVinv Rₛ hRₛ
    (fun z => c z*Y.state.p z) Z₀ hZrep hZ₀
  obtain ⟨H,hHBase,hH,hHbound⟩ := exists_finitePredecessorSoundComponent_timeJets hT Vdirect hVdirect Rₛ hRₛ
    (fun z => c z^3*Y.state.p z) H₀ hHrep hH₀
  choose Q hQBase hQ hQbound using fun i =>
    exists_finitePredecessorSoundComponent_timeJets hT Vinv hVinv (Rᵥ i) (hRᵥ i)
      (fun z => Y.state.q z i) (Q₀ i) (hQrep i) (hQ₀ i)
  let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
    (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  have hPower (V : List Space → Trace T EnergySpace) {s : ℝ} (hs : s = -1 ∨ s = 1)
      (hV : ∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t))
      (hOp : ∀ (t : I), ∀ᵐ x ∂volume, V [] t x =
        (ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^s-1) • P₀) (W [] t x)) :
      Real.sqrt T*‖spatialSobolevTraceSize V b‖ ≤ Low ∧
      Real.sqrt T*‖spatialSobolevTraceSize V n‖ ≤ High := by
    have hB := hSound hT.le hP hs (le_rfl : b ≤ b) c γ v hRange hv hcSpatial hγ
      G Γ E (fun t l e hl => hG t l e (hl.trans_le (by omega)))
      (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hG₀ hΓ₀ hLow U W V
      (fun t l e hl => hW t l e (hl.trans_le hbn))
      (fun t l e hl => hV t l e (hl.trans_le hbn)) hOp
    have hN := hSound hT.le hP hs hbn c γ v hRange hv hcSpatial hγ
      G Γ E hG hΓ hG₀ hΓ₀ hLow U W V hW hV hOp
    have hFixed := ((norms_le_coupledSobolevTraceSize b U V).2).trans hB.1
    have hTop := ((norms_le_coupledSobolevTraceSize n U V).2).trans hN.2
    have hExp : Real.exp ((d:ℝ)*((b:ℝ)+1)^orderPower) ≤ P^k :=
      hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)
    constructor
    · calc
        _ ≤ P^a*(P^(d*(b+1))*Real.exp ((d:ℝ)*((b:ℝ)+1)^orderPower)*Aco b) :=
          mul_le_mul hTs hFixed (norm_nonneg _) (by positivity)
        _ ≤ P^a*(P^(d*(b+1))*P^k*Aco b) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (norm_nonneg _)) (by positivity)
        _ = Low := by dsimp only [Low]; simp only [pow_add]; ring
    · have hPa : P^a ≤ P^(a*(n+1)) := pow_le_pow_right₀ hP₁ (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ n+1 by omega))
      have hExpN : Real.exp ((d:ℝ)*((n:ℝ)+1)^orderPower) ≤ Real.exp (((d+a:ℕ):ℝ)*((n:ℝ)+1)^orderPower) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right d a) (by positivity)
      have hRhs : 0 ≤ Aco n+B n*Aco b := add_nonneg (norm_nonneg _)
        (mul_nonneg (by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity) (norm_nonneg _))
      calc
        _ ≤ P^(a*(n+1))*(P^(d*(n+1))*Real.exp ((d:ℝ)*((n:ℝ)+1)^orderPower)*(Aco n+B n*Aco b)) :=
          mul_le_mul (hTs.trans hPa) hTop (norm_nonneg _) (by positivity)
        _ ≤ P^(a*(n+1))*(P^(d*(n+1))*Real.exp (((d+a:ℕ):ℝ)*((n:ℝ)+1)^orderPower)*(Aco n+B n*Aco b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hExpN (by positivity)) hRhs) (by positivity)
        _ = High := by dsimp only [High]; rw [Nat.add_mul,pow_add]; ring
  obtain ⟨hVinvlow,hVinvhigh⟩ := hPower Vinv (s := -1) (Or.inl rfl) hVinv hVinvop
  obtain ⟨hVdirectlow,hVdirecthigh⟩ := hPower Vdirect (s := 1) (Or.inr rfl) hVdirect hVdirectop
  have hRepresentation {V : List Space → TimeL2 T Sobolev.SpatialL2} {S : TimeL2 T ScalarL2}
      (hV : V [] = L S) {g : SpaceTime → ℝ}
      (hS : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, S t x = g (t,x)) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, V [] t x = (g (t,x):ℂ) := by
    rw [hV]
    filter_upwards [complexifySpatialL2.coeFn_compLpL S,hS] with t ht hs
    change L S t = complexifySpatialL2 (S t) at ht
    rw [ht]
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (S t),hs] with x hx hg
    change complexifySpatialL2 (S t) x = _
    exact (show complexifySpatialL2 (S t) x = (S t x:ℂ) from hx).trans (congrArg Complex.ofReal hg)
  refine ⟨Z,H,Q,hZBase,hHBase,hQBase,hZ,hH,hQ,
    hRepresentation (g := fun z => c z*Y.state.p z) hZBase hZ₀,
    hRepresentation (g := fun z => c z^3*Y.state.p z) hHBase hH₀,
    fun i => hRepresentation (g := fun z => Y.state.q z i) (hQBase i) (hQ₀ i),?_,?_,?_⟩
  · exact fun l hl => ⟨(hZbound b l hl).trans hVinvlow,(hHbound b l hl).trans hVdirectlow,
      fun i => (hQbound i b l hl).trans hVinvlow⟩
  · exact fun l hl => ⟨(hZbound n l hl).trans hVinvhigh,(hHbound n l hl).trans hVdirecthigh,
      fun i => (hQbound i n l hl).trans hVinvhigh⟩
  · let C (j : Bool × Fin 3) : AcousticFibre →L[ℝ] ℂ := if j.1 then Rₛ else Rᵥ j.2
    let C₂ (j : Bool × Fin 3) := (C j).compLpL 2 (volume : Measure Space)
    let V (j : Bool × Fin 3) (l : List Space) := (C₂ j).compLeftContinuous ℝ I (Vinv l)
    have hC (j : Bool × Fin 3) : ‖C₂ j‖ ≤ 1 := by
      refine (C j).norm_compLpL_le.trans ?_
      rcases j with ⟨flag,i⟩
      cases flag
      · exact hRᵥ i
      · exact hRₛ
    have hZero : Vinv [] (leftEndpoint hT.le) = 0 := by
      apply Lp.ext
      let t := leftEndpoint hT.le
      have h0 := Y.trace_rep t
      rw [Y.zero_trace] at h0
      filter_upwards [hVinv₀ t,h0,Lp.coeFn_zero AcousticFibre 2 (volume : Measure Space)]
        with x hx hE hZ
      have hE' : energyPairMap (Y.state.p (t,x),Y.state.q (t,x)) = (0:AcousticFibre) := hE.trans hZ
      have hP : Y.state.p (t,x) = 0 := congrArg (fun w : AcousticFibre => w.fst) hE'
      have hQ : Y.state.q (t,x) = 0 := congrArg (fun w : AcousticFibre => w.snd) hE'
      rw [hx,if_pos rfl,hP,hQ,mul_zero,hZ]
      exact map_zero energyPairMap
    have hRep (j : Bool × Fin 3) (t : I) :
        ∀ᵐ x ∂volume, V j [] t x =
          ((if j.1 then c (t,x)*Y.state.p (t,x) else Y.state.q (t,x) j.2):ℝ) := by
      filter_upwards [(C j).coeFn_compLpL (Vinv [] t),hZrep t,ae_all_iff.mpr (fun i => hQrep i t)]
        with x hx hZx hQx
      change V j [] t x = C j (Vinv [] t x) at hx
      rw [hx]
      rcases j with ⟨flag,i⟩
      cases flag
      · exact hQx i
      · exact hZx
    have hMax (j : Bool × Fin 3) (t : I) {k m : ℕ} (hk : k ≤ m) :
        spatialWordMaximum (fun l => V j l t) k ≤ ‖spatialSobolevTraceSize Vinv m‖ := by
      unfold spatialWordMaximum
      apply Finset.sup'_le
      intro d _
      let l := (List.ofFn d).map axis
      change ‖C₂ j (Vinv l t)‖ ≤ _
      exact (((C₂ j).le_of_opNorm_le (hC j) (Vinv l t)).trans_eq (one_mul _)).trans
        (((Vinv l).norm_coe_le_norm t).trans (norm_coordinate_traceWord_le_sobolevTraceSize Vinv hk d))
    refine ⟨V,fun j t l e hl => (hVinv t l e hl).compLpL (C j),?_,?_,?_,?_,?_⟩
    · intro j
      change C₂ j (Vinv [] (leftEndpoint hT.le)) = 0
      rw [hZero,map_zero]
    · intro j
      exact traceExtension_eq_complexify_timeL2_of_rep hT (V (true,j) []) Z₀
        (fun z => c z*Y.state.p z) (fun t => hRep (true,j) t) (hZ₀.mono fun _ h => Filter.EventuallyEq.symm h)
    · intro j
      exact traceExtension_eq_complexify_timeL2_of_rep hT (V (false,j) []) (Q₀ j)
        (fun z => Y.state.q z j) (fun t => hRep (false,j) t) ((hQ₀ j).mono fun _ h => Filter.EventuallyEq.symm h)
    · exact fun j t k hk => (mul_le_mul_of_nonneg_left (hMax j t hk) (Real.sqrt_nonneg _)).trans hVinvlow
    · exact fun j t k hk => (mul_le_mul_of_nonneg_left (hMax j t hk) (Real.sqrt_nonneg _)).trans hVinvhigh

set_option maxHeartbeats 22500000 in
theorem AcousticDriveSolution.exists_finitePredecessorBesselInput_timeSobolev
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a : ℕ) (hb : 4 ≤ b)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ dFixed d : ℕ,
    ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → Real.sqrt T ≤ P^a → ∀ {n : ℕ}, b ≤ n →
    ∀ {c f γ : SpaceTime → ℝ} {v J : SpaceTime → Space},
    ∀ (Y : AcousticDriveSolution T hT c v f J),
    let I := Icc (0:ℝ) T
    ContDiffOn ℝ ∞ c (I ×ˢ (univ : Set Space)) → (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+1) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    ∀ (Z₀ H₀ : TimeL2 T ScalarL2) (Q₀ : Fin 3 → TimeL2 T ScalarL2),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Z₀ t x = c (t,x)*Y.state.p (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, H₀ t x = c (t,x)^3*Y.state.p (t,x)) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Q₀ i t x = Y.state.q (t,x) i) →
    let L := complexifySpatialL2.compLpL 2 (timeMeasure T)
    let Aco (j : ℕ) := ‖coupledSobolevTraceSize j U W‖
    let Low := P^dFixed*Aco b
    let High := P^(d*(n+1))*Real.exp ((d:ℝ)*((n:ℝ)+1)^orderPower)*(Aco n+B n*Aco b)
    ∃ (Z H : List Space → TimeL2 T Sobolev.SpatialL2)
      (Q : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2),
      Z [] = L Z₀ ∧ H [] = L H₀ ∧ (∀ i, Q i [] = L (Q₀ i)) ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧ HasTimeL2SpatialWeakDerivativesTo n H ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Z [] t x = (c (t,x)*Y.state.p (t,x):ℝ)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, H [] t x = (c (t,x)^3*Y.state.p (t,x):ℝ)) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Q i [] t x = (Y.state.q (t,x) i:ℂ)) ∧
      (∀ (l : List (Fin 3)), l.length ≤ b → ‖Z (l.map axis)‖ ≤ Low ∧ ‖H (l.map axis)‖ ≤ Low ∧
        ∀ i, ‖Q i (l.map axis)‖ ≤ Low) ∧
      (∀ (l : List (Fin 3)), l.length ≤ n → ‖Z (l.map axis)‖ ≤ High ∧ ‖H (l.map axis)‖ ≤ High ∧
        ∀ i, ‖Q i (l.map axis)‖ ≤ High) ∧
      ∃ V : (Bool × Fin 3) → List Space → Trace T Sobolev.SpatialL2,
        (∀ j t, HasSpatialWeakDerivativesTo n (fun l => V j l t)) ∧
        (∀ j, V j [] (leftEndpoint hT.le) = 0) ∧
        (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (V (true,j) []) t = L Z₀ t) ∧
        (∀ j, ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (V (false,j) []) t = L (Q₀ j) t) ∧
        (∀ j t k, k ≤ b → Real.sqrt T * spatialWordMaximum (fun l => V j l t) k ≤ Low) ∧
        ∀ j t k, k ≤ n → Real.sqrt T * spatialWordMaximum (fun l => V j l t) k ≤ High := by
  obtain ⟨dFixed,d,h⟩ := AcousticDriveSolution.exists_finitePredecessorBesselInput_timeSobolev_of_slices
    A b a hb orderPower hOrderPower
  refine ⟨dFixed,d,?_⟩
  intro T P hT hP hTs n hbn c f γ v J Y I hc
  have hcSlice (t : I) : ContDiff ℝ ∞ (fun x => c (t,x)) :=
    contDiffOn_univ.mp (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  exact h hT hP hTs hbn (γ := γ) Y hcSlice

end ChaplyginBlowup.Acoustic
