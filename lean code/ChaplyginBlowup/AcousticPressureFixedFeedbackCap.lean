import ChaplyginBlowup.AcousticPhysicalFeedbackTame
import ChaplyginBlowup.SpatialCoefficientSupBound
import ChaplyginBlowup.AcousticPressureBackgroundTrace

/-! Control the bounded multipliers at the fixed order using only
the fixed background norm and the derivatives of the spatial weight. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 16000000 in
theorem exists_physicalAcousticFeedback_fixedSup_of_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a R P N : ℝ}, 0 < R → 2 ≤ P → 0 < N →
    ∀ (t : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space) (b : ℕ),
    let V (x : Space) := v (t,x)
    let c₀ (x : Space) := c (t,x)
    let G (x : Space) := γ (t,x)
    ContDiff ℝ ∞ V → ContDiff ℝ ∞ c₀ → ContDiff ℝ ∞ G →
    (∀ x, c₀ x ∈ Icc P⁻¹ P) →
    (∀ j ≤ b+3, MemLp (iteratedFDeriv ℝ j V) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j V) 2 volume ≤ N) →
    (∀ j ≤ b+2, MemLp (iteratedFDeriv ℝ j (fun x => c₀ x-1)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => c₀ x-1)) 2 volume ≤ N) →
    (∀ j ≤ b+2, MemLp (iteratedFDeriv ℝ j G) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j G) 2 volume ≤ N) →
    ∀ (Q : Space → AcousticFibre →L[ℝ] AcousticFibre)
      (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre),
      ((Q = (fun x => weightedKineticPressureFeedback a R c v (t,x)) ∧ M = staticPressureFeedbackMap) ∨
        (Q = (fun x => weightedKineticScalarFeedback a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap) ∨
        (Q = (fun x => weightedVelocityAcousticSource a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap)) →
    ContDiff ℝ ∞ Q →
    ∀ I : List (Fin 3), I.length ≤ b → ∀ x,
      ‖orderedDerivative (I.map axis) Q x‖ ≤
        ‖M‖*(|a| * (max 1 (R⁻¹))^(b+1)*(2:ℝ)^((b+1)^2))+
          C*((max 1 (R⁻¹))^(b+3)*acousticFeedbackDerivativeFactor a P (b+2))*N := by
  obtain ⟨C₀,hC₀,hCoef⟩ := exists_physicalAcousticFeedback_spatialCoefficientNorm B
  obtain ⟨C₁,hC₁,hSup⟩ := exists_hilbertOperator_fixedDerivative_cap B
  refine ⟨C₁*C₀,mul_pos hC₁ hC₀,?_⟩
  intro a R P N hR hP hN t c γ v b V c₀ G hV hc hG hRange hV₂ hc₂ hG₂ Q M hForm hQ I hI x
  let A₀ := M ∘ conjugatingLogGradient a R
  let H := (max 1 (R⁻¹))^(b+3)*acousticFeedbackDerivativeFactor a P (b+2)
  let D := ‖M‖*(|a| * (max 1 (R⁻¹))^(b+1)*(2:ℝ)^((b+1)^2))
  have hg := conjugatingLogGradient_contDiff a hR
  have hA₀ : ContDiff ℝ ∞ A₀ := M.contDiff.comp hg
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hH : 0 ≤ H := by dsimp only [H,acousticFeedbackDerivativeFactor]; positivity
  have hPerturb (J : List (Fin 3)) (hJ : J.length ≤ b+2) :
      let f (x : Space) := hilbertOperatorEntries B (Q x-A₀ x)
      MemLp (Sobolev.coordinateJet f J) 2 (volume : Measure Space) ∧
        lpNorm (Sobolev.coordinateJet f J) 2 volume ≤ C₀*H*N :=
    hCoef (a := a) hR hP hN t c γ v (b+2) (by omega) hV hc hG hRange
      hV₂ hc₂ hG₂ Q M hForm J hJ
  have hStatic (J : List (Fin 3)) (hJ : J.length ≤ b) (y : Space) :
      ‖orderedDerivative (J.map axis) A₀ y‖ ≤ D := by
    rw [show orderedDerivative (J.map axis) A₀ y =
      M (orderedDerivative (J.map axis) (conjugatingLogGradient a R) y) from
        orderedDerivative_map isOpen_univ _ M hg.contDiffOn (mem_univ y)]
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR J hJ y) (norm_nonneg _))
  have h := hSup (b := b) (S := D) (mul_nonneg (mul_nonneg hC₀.le hH) hN.le)
    Q A₀ hQ hA₀ hPerturb hStatic I hI x
  exact h.trans_eq (by dsimp only [D,H]; ring)

set_option maxHeartbeats 15000000 in
/-- Read uniform fixed-order bounds on the actual scalar, pressure, and
velocity feedbacks from the manuscript's fixed background budget. -/
theorem exists_physicalAcousticFeedback_fixed_polynomial_cap
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T a R P : ℝ}, 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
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
    ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (Q : I → Space → AcousticFibre →L[ℝ] AcousticFibre),
    (∀ t, ContDiff ℝ ∞ (Q t)) →
    (∀ t,
      (Q t = (fun x => weightedKineticPressureFeedback a R c v (t,x)) ∧ M = staticPressureFeedbackMap) ∨
      (Q t = (fun x => weightedKineticScalarFeedback a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap) ∨
      (Q t = (fun x => weightedVelocityAcousticSource a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap)) →
    ∀ t (w : List (Fin 3)), w.length ≤ b → ∀ x, ‖orderedDerivative (w.map axis) (Q t) x‖ ≤ P^d := by
  obtain ⟨C,hC,hBound⟩ := exists_physicalAcousticFeedback_fixedSup_of_background basis
  let L := max ‖staticPressureFeedbackMap‖ ‖staticScalarFeedbackMap‖ * ((3:ℝ)/2*(2:ℝ)^((b+1)^2))
  let e := Real.exp (11*((b:ℝ)+3)^3)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L+C*8*e) (by norm_num : (1:ℝ)<2)
  let d₀ := 4*(b+3)+a₀
  refine ⟨d₀+k,?_⟩
  intro T a R P hR hP ha c γ v I hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ hLow M Q hQ hForm t w hw x
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  let N := (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E
  have hBack := pressureBackground_derivative_norms_of_SobolevTrace (b+2) B Γ E hB hΓ
    hB₀ hΓ₀ hv hc hγ
  have hN : 0 < N := mul_pos (by positivity) (zero_lt_one.trans_le hBack.1)
  have hScale : (3:ℝ)^(b+2)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ N :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
      (zero_le_one.trans hBack.1)
  obtain ⟨hV,hc₀,hΓ₁⟩ := hBack.2 t
  have hK := hBound (a := a) (R := R) (P := P) (N := N) (zero_lt_one.trans_le hR) hP hN t c γ v b
    (hv t) (hc t) (hγ t) (hRange t) hV
    (fun j hj => ⟨(hc₀ j hj).1,(hc₀ j hj).2.trans hScale⟩)
    (fun j hj => ⟨(hΓ₁ j hj).1,(hΓ₁ j hj).2.trans hScale⟩) (Q t) M (hForm t) (hQ t) w hw x
  have hR' : max 1 R⁻¹ = 1 := max_eq_left (by simpa only [inv_one] using inv_anti₀ zero_lt_one hR)
  simp only [hR',one_pow,one_mul,mul_one] at hK
  have hM : ‖M‖ ≤ max ‖staticPressureFeedbackMap‖ ‖staticScalarFeedbackMap‖ := by
    rcases hForm t with h|h|h
    · rw [h.2]; exact le_max_left _ _
    · rw [h.2]; exact le_max_right _ _
    · rw [h.2]; exact le_max_right _ _
  have hStatic : ‖M‖*(|a| * (2:ℝ)^((b+1)^2)) ≤ L := mul_le_mul hM
    (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    ((norm_nonneg staticPressureFeedbackMap).trans (le_max_left _ _))
  have hF₀ : 0 ≤ acousticFeedbackDerivativeFactor a P (b+2) := by unfold acousticFeedbackDerivativeFactor; positivity
  have hF : acousticFeedbackDerivativeFactor a P (b+2) ≤ 8*P^(4*(b+3))*e := calc
    _ ≤ (2:ℝ)^(b+2)*acousticFeedbackDerivativeFactor a P (b+2) :=
      le_mul_of_one_le_left hF₀ (one_le_pow₀ (by norm_num))
    _ ≤ 3*(1+|a|)*P^(4*(b+2+1))*Real.exp (11*((((b+2:ℕ):ℝ))+1)^3) :=
      acousticFeedbackDerivativeFactor_le hP (b+2)
    _ ≤ _ := by
      dsimp only [e]
      push_cast
      rw [show (b:ℝ)+2+1 = (b:ℝ)+3 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [ha] : 3*(1+|a|) ≤ 8) (by positivity))
        (Real.exp_nonneg _)
  have hDyn : C*(acousticFeedbackDerivativeFactor a P (b+2))*N ≤ P^d₀*(C*8*e) := calc
    _ ≤ C*(8*P^(4*(b+3))*e)*P^a₀ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hF hC.le) hLow hN.le (by positivity)
    _ = _ := by dsimp only [d₀]; rw [pow_add]; ring
  calc
    _ ≤ L+P^d₀*(C*8*e) := hK.trans (add_le_add hStatic hDyn)
    _ ≤ P^d₀*L+P^d₀*(C*8*e) :=
      add_le_add (le_mul_of_one_le_left (by dsimp only [L]; positivity) (one_le_pow₀ hP₁)) le_rfl
    _ = P^d₀*(L+C*8*e) := (mul_add _ _ _).symm
    _ ≤ P^d₀*P^k := mul_le_mul_of_nonneg_left (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)) (by positivity)
    _ = _ := (pow_add _ _ _).symm

end ChaplyginBlowup.Acoustic
