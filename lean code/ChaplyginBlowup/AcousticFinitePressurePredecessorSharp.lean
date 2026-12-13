import ChaplyginBlowup.AcousticFiniteRawFromBackground
import ChaplyginBlowup.AcousticFiniteKineticFromBackground
import ChaplyginBlowup.AcousticFinitePressureFromSameProjection
import ChaplyginBlowup.AcousticFinitePressureJoin
import ChaplyginBlowup.AcousticFinitePredecessorPressureData
import ChaplyginBlowup.LagrangianMassTransport
import ChaplyginBlowup.AcousticFiniteKineticTrace
import ChaplyginBlowup.AcousticPressureSameKineticTrace

/-! The pressure term in G₀ is evaluated on the predecessor solution.
Its high background factor multiplies the fixed low external source. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 25000000 in
theorem exists_finitePredecessorPressure_raw_and_gradient_cubicLog_of_spatial_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d dFixed : ℕ, ∀ {T κ a R P r : ℝ} {hT : 0 < T}, 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ →
    ∀ {m n : ℕ}, b ≤ m → m ≤ n → ∀ {c f γ fₛ : SpaceTime → ℝ} {v u F Jₛ : SpaceTime → Space},
    (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Z : AcousticDriveSolution T hT c v fₛ Jₛ),
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) →
    (∀ t : Icc (0:ℝ) T, (Z.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    ∀ (J : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo m J →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    ∀ {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {H : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)},
    ρ =ᵐ[timeMeasure T] (fun t x => (c (t,x))⁻¹) →
    ∀ {Fraw : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ H Z.source Fraw),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Y.raw []) t x =
      weightedPressureBase a R v u F γ (t,x)+weightedPressureOperator a R c v (t,x)
        ((traceToLp hT.le Z.energyTrace t x).fst,(traceToLp hT.le Z.energyTrace t x).snd)) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+3) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    ∀ (rate displacement : List Space → spaceFirstL2 T),
    let W₀ (j : ℕ) := weightedInversePhysicalSobolevNorm j r U W rate displacement
    let F₀ := weightedInverseSourceSobolevNorm J
    W₀ b ≤ P^a₀*F₀ b →
    (labelTimeSobolevNorm Y.raw b ≤ P^dFixed*F₀ b ∧
      labelTimeSobolevNorm Y.gradient b ≤ P^dFixed*F₀ b) ∧
    labelTimeSobolevNorm Y.raw m ≤ P^(d*(m+2))*Real.exp ((d:ℝ)*(((m:ℝ)+2)^3*Real.log ((m:ℝ)+3)))*
      (F₀ m+W₀ m+B (m+1)*F₀ b) ∧
    labelTimeSobolevNorm Y.gradient m ≤ P^(d*(m+2))*Real.exp ((d:ℝ)*(((m:ℝ)+2)^3*Real.log ((m:ℝ)+3)))*
      (F₀ m+W₀ m+B (m+1)*F₀ b) := by
  have hRawOrder := exists_finiteRawPressure_Sobolev_twoOrders_of_background A b a₀ 3 (by decide)
  rcases hRawOrder with ⟨dR,_,hRaw⟩
  have hKineticOrder := exists_soundSquarePair_finiteSobolev_bounds_of_background A b a₀ hb 3 (by decide)
  rcases hKineticOrder with ⟨dK,_,hKin⟩
  have hProjectionOrder := exists_finitePressure_gradient_from_raw_cubic b a₀ (by omega)
  rcases hProjectionOrder with ⟨dP,hProj⟩
  let d₀ := max (max dR dK) (max (max dP 11) a₀)
  let d := 4*d₀+2
  have hFixedExp := pow_unbounded_of_one_lt (Real.exp ((d₀:ℝ)*((b:ℝ)+1)^3))
    (by norm_num : (1:ℝ)<2)
  rcases hFixedExp with ⟨k,hk⟩
  let s := d₀*(b+1)+k+a₀
  refine ⟨d,5*s+2,?_⟩
  intro T κ a R P r hT hR hP ha hTs m n hbm hmn c f γ fₛ v u F Jₛ
    hRange hv hc hγ Z U W hU hW hRep hu J hJ hJ₀ ρ hρ H hρeq Fraw Y hRawEq
    G Γ E hG hΓ hG₀ hΓ₀ B hLow rate displacement W₀ F₀ hBase
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hKineticJets := Z.exists_kineticTraceJets_of_finite_spatial_background m (inv_pos.mpr hPpos) hc
    (fun t x => (hRange t x).1) G
    (fun t l e hl => hG t l e (hl.trans_le (by omega))) hG₀ hv W hW hRep
  rcases hKineticJets with ⟨V,hV₀,hV⟩
  let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
    (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  have hcPos (t : Icc (0:ℝ) T) (x : Space) : 0 ≤ c (t,x) :=
    (inv_nonneg.mpr hPpos.le).trans (hRange t x).1
  have hKineticRep (t : Icc (0:ℝ) T) : ∀ᵐ x ∂(volume : Measure Space),
      V [] t x = (ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^(-2:ℝ)-1) • P₀) (W [] t x) := by
    rw [hV₀]
    exact Z.kineticTrace_eq_soundPowerMultiplier (W []) hcPos hRep t
  have hRawRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Y.raw []) t x =
      weightedPressureBase a R v u F γ (t,x)+weightedPressureOperator a R c v (t,x)
        ((traceToLp hT.le (V []) t x).fst,(traceToLp hT.le (V []) t x).snd) := by
    simpa only [hV₀] using hRawEq
  have hRawBound := hRaw (a := a) (R := R) (m := m) (u := u) (F := F) (f := f) (γ := γ)
    hT hR hP ha hbm (fun _ => hb) (Y.restrictOrder hmn) hRange hv hc hγ
    G Γ E hG hΓ hG₀ hΓ₀ hLow hTs U V hU hV J hJ hu hJ₀ hRawRep
  have hB (j : ℕ) : 0 ≤ B j := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hLow' := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
    (show b+2 ≤ b+3 by omega)) (hB (b+2))).trans hLow
  have hK := hKin hT.le hP (q := (-2:ℝ)) (Or.inr rfl) hbm c γ v hRange hv hc hγ
    G Γ E (fun t l e hl => hG t l e (hl.trans_le (by omega)))
      (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hG₀ hΓ₀ hLow' U W V hW hV hKineticRep
  have hPj := hProj hT hP m hbm c γ v hRange G Γ E
    (fun t l e hl => hG t l e (hl.trans_le (by omega)))
    (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hG₀ hΓ₀
    hv hc hγ hLow' (Y.restrictOrder hmn) hρeq
  let θ (j : ℕ) := ((j:ℝ)+1)^3*Real.log ((j:ℝ)+2)
  have hTheta (j : ℕ) : 0 ≤ θ j :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) j]))
  have hLog : 1 ≤ Real.log ((m:ℝ)+2) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (m:ℝ)+2)).mpr
    have h₄ : (4:ℝ) ≤ m := by exact_mod_cast hb.trans hbm
    linarith only [Real.exp_one_lt_three,h₄]
  have hCubic : ((m:ℝ)+1)^3 ≤ θ m := le_mul_of_one_le_right (by positivity) hLog
  let C (q : ℕ) := P^(q*(m+1))*Real.exp ((q:ℝ)*θ m)
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hC : Monotone C := by
    intro i j hij
    exact mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right (m+1) hij))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (hTheta m)))
      (Real.exp_pos _).le (by positivity)
  have hC' {k : ℕ} (hk : k ≤ d₀) {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ C k*y) : x ≤ C d₀*y :=
    h.trans (mul_le_mul_of_nonneg_right (hC hk) hy)
  have hdR : dR ≤ d₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hdK : dK ≤ d₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hdP : dP ≤ d₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hd11 : 11 ≤ d₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hdA : a₀ ≤ d₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hCubicCap (k : ℕ) : P^(k*(m+1))*Real.exp ((k:ℝ)*((m:ℝ)+1)^3) ≤ C k :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCubic (Nat.cast_nonneg _)))
      (pow_nonneg hPpos.le _)
  have hLift {k : ℕ} (hk : k ≤ d₀) {x y : ℝ} (hy : 0 ≤ y)
      (h : x ≤ P^(k*(m+1))*Real.exp ((k:ℝ)*((m:ℝ)+1)^3)*y) : x ≤ C d₀*y :=
    hC' hk hy (h.trans (mul_le_mul_of_nonneg_right (hCubicCap k) hy))
  have hFixed : labelTimeSobolevNorm Y.raw b ≤ P^(5*s+2)*F₀ b ∧
      labelTimeSobolevNorm Y.gradient b ≤ P^(5*s+2)*F₀ b := by
    let Yb := Y.restrictOrder (hbm.trans hmn)
    have hRawb := (hRaw (a := a) (R := R) (m := b) (u := u) (F := F) (f := f) (γ := γ)
      hT hR hP ha (le_refl b) (fun _ => hb) Yb hRange hv hc hγ
      G Γ E (fun t l e hl => hG t l e (hl.trans_le (by omega)))
        (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hG₀ hΓ₀ hLow hTs U V (fun t l e hl => hU t l e (hl.trans_le hbm))
      (fun t l e hl => hV t l e (hl.trans_le hbm)) J (hJ.mono hbm) hu hJ₀ hRawRep).1
    have hKinb := (hKin hT.le hP (q := (-2:ℝ)) (Or.inr rfl) (le_refl b) c γ v hRange hv hc hγ
      G Γ E (fun t l e hl => hG t l e (hl.trans_le (by omega)))
        (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hG₀ hΓ₀ hLow' U W V (fun t l e hl => hW t l e (hl.trans_le hbm))
      (fun t l e hl => hV t l e (hl.trans_le hbm)) hKineticRep).1
    let M := P^s
    let F := F₀ b
    let Vp := ‖coupledSobolevTraceSize b U W‖
    let Vk := ‖coupledSobolevTraceSize b U V‖
    let Q := labelTimeSobolevNorm Y.raw b
    have hM : 1 ≤ M := one_le_pow₀ hP₁
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    have hF : 0 ≤ F := weightedInverseSourceSobolevNorm_nonneg J b
    have hQ : 0 ≤ Q := labelTimeSobolevNorm_nonneg _ _
    have hExp : Real.exp ((d₀:ℝ)*((b:ℝ)+1)^3) ≤ P^k :=
      hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)
    have hEnv (i : ℕ) (hi : i ≤ d₀) : P^(i*(b+1))*Real.exp ((i:ℝ)*((b:ℝ)+1)^3) ≤ M := calc
      _ ≤ P^(d₀*(b+1))*P^k := mul_le_mul
        (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ hi))
        ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity))).trans hExp)
        (Real.exp_pos _).le (by positivity)
      _ = P^(d₀*(b+1)+k) := (pow_add _ _ _).symm
      _ ≤ M := pow_le_pow_right₀ hP₁ (by dsimp only [s]; omega)
    have hA₀ : P^a₀ ≤ M := pow_le_pow_right₀ hP₁ (by dsimp only [s]; omega)
    have hVp : Vp ≤ W₀ b := by
      change Vp ≤ Vp+labelTimeSobolevNorm rate b+
        (Real.pi/T*Real.exp (-r/2))*labelTimeSobolevNorm displacement b
      exact (le_add_of_nonneg_right (labelTimeSobolevNorm_nonneg _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg
          (mul_nonneg (div_nonneg Real.pi_pos.le hT.le) (Real.exp_pos _).le)
          (labelTimeSobolevNorm_nonneg _ _)))
    have hVk : Vk ≤ M^2*F := calc
      _ ≤ M*Vp := hKinb.trans (mul_le_mul_of_nonneg_right (hEnv dK hdK) (norm_nonneg _))
      _ ≤ M*(M*F) := mul_le_mul_of_nonneg_left (hVp.trans
        (hBase.trans (mul_le_mul_of_nonneg_right hA₀ hF))) hM₀
      _ = _ := by ring
    have hRawNorm : Q ≤ P*M^3*F := calc
      _ ≤ M*(F+Vk) := hRawb.trans (mul_le_mul_of_nonneg_right (hEnv dR hdR) (by positivity))
      _ ≤ M*(M^2*F+M^2*F) := mul_le_mul_of_nonneg_left
        (add_le_add (le_mul_of_one_le_left hF (one_le_pow₀ hM)) hVk) hM₀
      _ = 2*(M^3*F) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hP (mul_nonneg (pow_nonneg hM₀ _) hF)).trans_eq (by ring)
    have hRawExp : P*M^3 ≤ P^(5*s+2) := calc
      _ = P^(s*3+1) := by dsimp only [M]; rw [pow_succ' P (s*3),pow_mul P s 3]
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by omega)
    refine ⟨hRawNorm.trans (mul_le_mul_of_nonneg_right hRawExp hF),?_⟩
    have hpBound : P^dP ≤ M := pow_le_pow_right₀ hP₁ (by
      dsimp only [s,M]
      have hd : d₀ ≤ d₀*(b+1) := by
        simpa only [Nat.mul_one] using (Nat.mul_le_mul_left d₀ (Nat.succ_pos b))
      omega)
    calc
      _ ≤ P^dP*Q := hPj.1
      _ ≤ M*(P*M^3*F) := mul_le_mul hpBound hRawNorm hQ hM₀
      _ = P^(s*4+1)*F := by dsimp only [M]; rw [pow_succ' P (s*4),pow_mul P s 4]; ring
      _ ≤ P^(5*s+2)*F := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by omega)) hF
  have hBasePower : a₀ ≤ a₀*(m+1) := calc
    _ = a₀*1 := (Nat.mul_one a₀).symm
    _ ≤ _ := Nat.mul_le_mul_left a₀ (Nat.succ_pos m)
  have hBaseCoeff : P^a₀ ≤ C a₀ :=
    (pow_le_pow_right₀ hP₁ hBasePower).trans
      (le_mul_of_one_le_right (pow_nonneg hPpos.le _) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hTheta m))))
  have hF₀ := weightedInverseSourceSobolevNorm_nonneg J b
  have hBase' : W₀ b ≤ C d₀*F₀ b :=
    hC' hdA hF₀ (hBase.trans (mul_le_mul_of_nonneg_right hBaseCoeff hF₀))
  have hKinTop : ‖coupledSobolevTraceSize m U V‖ ≤ (P^(dK*(m+1))*Real.exp ((dK:ℝ)*((m:ℝ)+1)^3))*
      (‖coupledSobolevTraceSize m U W‖+B (m+1)*‖coupledSobolevTraceSize b U W‖) := by
    refine hK.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) ?_)
    · exact mul_le_mul_of_nonneg_right
        (weightedInverseBackgroundSobolevNorm_monotone G Γ E (Nat.le_succ m)) (norm_nonneg _)
    · exact mul_nonneg (pow_nonneg hPpos.le _) (Real.exp_pos _).le
  have hProjected : labelTimeSobolevNorm Y.gradient m ≤ C d₀*
      (labelTimeSobolevNorm Y.raw m+B (m+1)*labelTimeSobolevNorm Y.raw b) := by
    apply hPj.2.trans
    apply mul_le_mul _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (weightedInverseBackgroundSobolevNorm_monotone G Γ E (Nat.le_succ m))
      (labelTimeSobolevNorm_nonneg _ _)))
      (add_nonneg (labelTimeSobolevNorm_nonneg _ _) (mul_nonneg (hB _) (labelTimeSobolevNorm_nonneg _ _)))
      (mul_nonneg (pow_nonneg hPpos.le _) (Real.exp_pos _).le)
    exact mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ hdP))
      (Real.exp_le_exp.mpr (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd11) (hTheta m)))
      (Real.exp_pos _).le (pow_nonneg hPpos.le _)
  have hRes := Y.raw_and_gradient_predecessor_bound_at_order_cost (a := d₀) (r := r) (b := b) (m := m)
    hT.le hP J U W V rate displacement G Γ E (hTheta m)
    hBase' (hLift hdK (norm_nonneg _) hK.1)
    (hLift hdK (add_nonneg (norm_nonneg _) (mul_nonneg (hB (m+1)) (norm_nonneg _))) hKinTop)
    (hLift hdR (add_nonneg (weightedInverseSourceSobolevNorm_nonneg _ _) (norm_nonneg _)) hRawBound.1)
    (hLift hdR (add_nonneg (add_nonneg (weightedInverseSourceSobolevNorm_nonneg _ _) (norm_nonneg _))
      (mul_nonneg (hB (m+1)) (norm_nonneg _))) hRawBound.2)
    hProjected
  have hArg : θ m ≤ ((m:ℝ)+2)^3*Real.log ((m:ℝ)+3) := by
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : (m:ℝ)+1 ≤ (m:ℝ)+2) 3)
      (Real.log_le_log (by positivity) (by linarith)) (zero_le_one.trans hLog) (by positivity)
  have hBnd : C d ≤ P^(d*(m+2))*Real.exp ((d:ℝ)*(((m:ℝ)+2)^3*Real.log ((m:ℝ)+3))) :=
    mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left _ (by omega)))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hArg (Nat.cast_nonneg _)))
      (Real.exp_pos _).le (pow_nonneg hPpos.le _)
  have hArgs : C d*(F₀ m+W₀ m+B (m+1)*F₀ b) ≤
      P^(d*(m+2))*Real.exp ((d:ℝ)*(((m:ℝ)+2)^3*Real.log ((m:ℝ)+3)))*(F₀ m+W₀ m+B (m+1)*F₀ b) :=
    mul_le_mul_of_nonneg_right hBnd
      (add_nonneg (add_nonneg (weightedInverseSourceSobolevNorm_nonneg _ _)
        (weightedInversePhysicalSobolevNorm_nonneg hT.le _ _ _ _ _))
        (mul_nonneg (hB (m+1)) (weightedInverseSourceSobolevNorm_nonneg _ _)))
  exact ⟨hFixed,hRes.1.trans hArgs,hRes.2.trans hArgs⟩


set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
/-- Compatibility entry for a jointly smooth sound speed. -/
theorem exists_finitePredecessorPressure_raw_and_gradient_cubicLog
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d dFixed : ℕ, ∀ {T κ a R P r : ℝ} {hT : 0 < T}, 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ →
    ∀ {m n : ℕ}, b ≤ m → m ≤ n → ∀ {c f γ fₛ : SpaceTime → ℝ} {v u F Jₛ : SpaceTime → Space},
    (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Z : AcousticDriveSolution T hT c v fₛ Jₛ),
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) →
    (∀ t : Icc (0:ℝ) T, (Z.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    ∀ (J : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo m J →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    ∀ {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {H : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)},
    ρ =ᵐ[timeMeasure T] (fun t x => (c (t,x))⁻¹) →
    ∀ {Fraw : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ H Z.source Fraw),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Y.raw []) t x =
      weightedPressureBase a R v u F γ (t,x)+weightedPressureOperator a R c v (t,x)
        ((traceToLp hT.le Z.energyTrace t x).fst,(traceToLp hT.le Z.energyTrace t x).snd)) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+3) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    ∀ (rate displacement : List Space → spaceFirstL2 T),
    let W₀ (j : ℕ) := weightedInversePhysicalSobolevNorm j r U W rate displacement
    let F₀ := weightedInverseSourceSobolevNorm J
    W₀ b ≤ P^a₀*F₀ b →
    (labelTimeSobolevNorm Y.raw b ≤ P^dFixed*F₀ b ∧
      labelTimeSobolevNorm Y.gradient b ≤ P^dFixed*F₀ b) ∧
    labelTimeSobolevNorm Y.raw m ≤ P^(d*(m+2))*Real.exp ((d:ℝ)*(((m:ℝ)+2)^3*Real.log ((m:ℝ)+3)))*
      (F₀ m+W₀ m+B (m+1)*F₀ b) ∧
    labelTimeSobolevNorm Y.gradient m ≤ P^(d*(m+2))*Real.exp ((d:ℝ)*(((m:ℝ)+2)^3*Real.log ((m:ℝ)+3)))*
      (F₀ m+W₀ m+B (m+1)*F₀ b) := by
  obtain ⟨d,dFixed,h⟩ := exists_finitePredecessorPressure_raw_and_gradient_cubicLog_of_spatial_background A b a₀ hb
  refine ⟨d,dFixed,?_⟩
  intro T κ a R P r hT hR hP ha hTs m n hbm hmn c f γ fₛ v u F Jₛ hRange hv hc
  exact h (κ := κ) (r := r) (hT := hT) (f := f) (γ := γ) (fₛ := fₛ)
    (u := u) (F := F) (Jₛ := Jₛ) hR hP ha hTs hbm hmn hRange hv
    (fun t => contDiffOn_univ.mp
      (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩)))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 6000000 in
/-- In the estimate of the Bessel pressure remainder, construct the pressure
from the weak equation for the actual driving field. Its fixed and higher
norms use the same pressure, velocity, acoustic state, and external force. -/
theorem AcousticDriveSolution.exists_finitePressureGradient_bound_from_spatial_sources
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d dFixed : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, b ≤ n →
    ∀ {c f γ f' : SpaceTime → ℝ} {v u F K : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f' K),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) → ContinuousOn c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+3) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
      (src : List Space → TimeL2 T EnergySpace) (rate displacement : List Space → spaceFirstL2 T),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = u (t,x)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let ρ (z : SpaceTime) := (c z)⁻¹
    let r := ∫ t, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞ (volume : Measure Space) ∂τ
    let S := weightedInverseSourceSobolevNorm src
    let V (j : ℕ) := weightedInversePhysicalSobolevNorm j r U W rate displacement
    V b ≤ P^a₀*S b →
    let H (z : SpaceTime) := weightedPressureBase a R v u F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => ρ (t,x)) H Y.source →
    let ρ' (t : ℝ) (x : Space) := (c (projIcc 0 T hT.le t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ' z.1)) z.2
    let C := P^(d*(n+2))*Real.exp ((d:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)))
    ∃ (hρ : ∀ t, MemLp (ρ' t) ∞ (volume : Measure Space))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T)) (base : spaceFirstL2 T)
      (Yp : AcousticFinitePressureSpatialData T n P⁻¹ ρ' hρ hD Y.source base),
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x = H (t,x)) ∧
      labelTimeSobolevNorm Yp.gradient b ≤ P^dFixed*S b ∧
      labelTimeSobolevNorm Yp.gradient n ≤ C*(S n+V n+B (n+1)*S b) := by
  obtain ⟨d,dFixed,hSharp⟩ := exists_finitePredecessorPressure_raw_and_gradient_cubicLog_of_spatial_background A b a₀ hb
  refine ⟨d,dFixed,?_⟩
  intro T a R P hT hR hP ha hTs n hbn c f γ f' v u F K Y I τ hRange hcCont hc hv hγ
    G Γ E hG hΓ hG₀ hΓ₀ B hLow U W src rate displacement hU hW hu hW₀ hSrc hSrc₀
    ρ r S V hBase H hMass ρ' D C
  have hs := hSrc
  obtain ⟨hρ,hD,base,Yp,hDens,hRaw⟩ := Y.exists_finitePressureData_of_preceding_spatial_fields
    (a := a) (f := f) (F := F) (u := u) (γ := γ)
    (zero_lt_one.trans_le hR) (zero_lt_two.trans_le hP) n hcCont hc hv hγ hRange
    G Γ (fun t l e hl => hG t l e (hl.trans_le (le_max_left _ _)))
      (fun t l e hl => hΓ t l e (hl.trans_le (le_max_left _ _))) hG₀ hΓ₀ U W src hU hW hu hW₀ hs hSrc₀ hMass
  have hSame : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x =
      weightedPressureBase a R v u F γ (t,x)+weightedPressureOperator a R c v (t,x)
        ((traceToLp hT.le Y.energyTrace t x).fst,(traceToLp hT.le Y.energyTrace t x).snd) := by
    filter_upwards [hRaw,Y.kineticTrace_ae] with t ht htY
    filter_upwards [ht,htY] with x hx hy
    rw [hy]
    change (slabSpatialSlices T).symm (Yp.raw []) t x =
      weightedPressureBase a R v u F γ (t,x)+weightedPressureOperator a R c v (t,x)
        (Y.state.p (t,x),Y.state.q (t,x))
    exact hx
  have h := hSharp (r := r) (hT := hT) (f := f) (u := u) (F := F) hR hP ha hTs hbn le_rfl
    hRange hv hc hγ Y U W hU hW hW₀ hu src hs hSrc₀ hDens Yp hSame
    G Γ E hG hΓ hG₀ hΓ₀ hLow rate displacement hBase
  exact ⟨hρ,hD,base,Yp,hRaw,h.1.2,h.2.2⟩

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
/-- Preserve the original smooth entry as a consequence of the spatial one. -/
theorem AcousticDriveSolution.exists_finitePressureGradient_bound_from_original_sources
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 4 ≤ b) :
    ∃ d dFixed : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, b ≤ n →
    ∀ {c f γ f' : SpaceTime → ℝ} {v u F K : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f' K),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) → ContDiffOn ℝ ∞ c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+3) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
      (src : List Space → TimeL2 T EnergySpace) (rate displacement : List Space → spaceFirstL2 T),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = u (t,x)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let ρ (z : SpaceTime) := (c z)⁻¹
    let r := ∫ t, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞ (volume : Measure Space) ∂τ
    let S := weightedInverseSourceSobolevNorm src
    let V (j : ℕ) := weightedInversePhysicalSobolevNorm j r U W rate displacement
    V b ≤ P^a₀*S b →
    let H (z : SpaceTime) := weightedPressureBase a R v u F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => ρ (t,x)) H Y.source →
    let ρ' (t : ℝ) (x : Space) := (c (projIcc 0 T hT.le t,x))⁻¹
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ' z.1)) z.2
    let C := P^(d*(n+2))*Real.exp ((d:ℝ)*(((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)))
    ∃ (hρ : ∀ t, MemLp (ρ' t) ∞ (volume : Measure Space))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T)) (base : spaceFirstL2 T)
      (Yp : AcousticFinitePressureSpatialData T n P⁻¹ ρ' hρ hD Y.source base),
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (Yp.raw []) t x = H (t,x)) ∧
      labelTimeSobolevNorm Yp.gradient b ≤ P^dFixed*S b ∧
      labelTimeSobolevNorm Yp.gradient n ≤ C*(S n+V n+B (n+1)*S b) := by
  obtain ⟨d,dFixed,h⟩ := AcousticDriveSolution.exists_finitePressureGradient_bound_from_spatial_sources A b a₀ hb
  refine ⟨d,dFixed,?_⟩
  intro T a R P hT hR hP ha hTs n hbn c f γ f' v u F K Y I τ hRange hc
  exact h (f := f) (γ := γ) (u := u) (F := F) hT hR hP ha hTs hbn Y hRange
    hc.continuousOn (fun t => contDiffOn_univ.mp
      (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩)))

end ChaplyginBlowup.Acoustic
