import ChaplyginBlowup.PiolaFiniteSourceFlowSobolevC1
import ChaplyginBlowup.PiolaFiniteJacobiSourceSobolev
import ChaplyginBlowup.JacobiEulerianKinematicsSobolev

/-! Construct the two right hand sides of the fixed projected
equation from the physical sources. The continuous Sobolev trace of
G₁ gives its time-L² representatives, and the high flow and matrix
norms multiply only fixed low source norms. Here d₀ is the manuscript's
f₁ and d₁ is f₀, so the right hand side is d₀ plus the backward time
integral of d₁. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 23000000 in
theorem exists_finite_piolaJacobiSources_Sobolev_twoOrders_of_physicalC1 (b a : ℕ) (hb : 4 ≤ b)
    (θ : ℕ → ℝ := fun j => ((j:ℝ)+1)^4) (hθ₀ : ∀ j, 0 ≤ θ j := by intro j; positivity)
    (hθ : ∀ j, b ≤ j → ((j:ℝ)+1)^3*max 1 (Real.log ((j:ℝ)+2)) ≤ θ j :=
      by intro j _; exact flowLogCubic_le_fourth j) :
    ∃ dFixed dHigh : ℕ, ∀ {T P : ℝ} (hT : 0 ≤ T), 2 ≤ P → ∀ {m : ℕ}, b ≤ m →
    ∀ (X : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space),
    let Y (z : SpaceTime) := X z.1 z.2
    (∀ z ∈ (slabInterior T : Set SpaceTime), DifferentiableAt ℝ Y z) → Measurable Y →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (X t : Space → Space)) →
    ∀ {d J K H₀ H₁ L H : ℝ}, 0 < d → 1 ≤ J → 1 ≤ K → 0 < H₀ → 0 < H₁ → 0 ≤ L → 0 ≤ H →
    J ≤ 6*K^6 → K ≤ P^a → Real.sqrt (d⁻¹) ≤ P^a → H₀ ≤ P^a →
    let Z (k : ℕ) := P^(k*(m+1))*Real.exp ((k:ℝ)*(θ m))
    H₁ ≤ Z a*H →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ (Piola.jacobian (X t : Space → Space) x).det) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ ((X t).symm : Space → Space) ∧
      ∀ x, 0 < (fderiv ℝ ((X t).symm : Space → Space) x).det) →
    let S : Set SpaceTime := slabInterior T
    let D (u : Space) (i : Fin 3) (k : List Space) :=
      orderedDerivative (k.map fun e => ((0,e) : SpaceTime))
        (fun z => (velocityJacobian Y z u i) • ContinuousLinearMap.id ℝ Space)
    (∀ u i k, ContDiffOn ℝ 1 (D u i k) S) →
    (∀ u i (k : List Space), k.length ≤ m-1 → ∃ c : ℝ≥0, ∀ z ∈ S, ‖D u i k z‖ ≤ c) →
    (∀ u i (k : List Space), k.length < m-1 → ∃ c : ℝ≥0, ∀ z ∈ S,
      ‖(fderiv ℝ (D u i k) z).comp (inr ℝ ℝ Space)‖ ≤ c) →
    let τ := timeMeasure T
    let Geom (n : ℕ) (M : ℝ) := ∀ᵐ t ∂τ, let W (x : Space) := X t x-x
      ContDiff ℝ ∞ (X t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (X t : Space → Space) x).det) ∧
      (volume : Measure Space).map (X t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (X t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (X t : Space → Space) x‖ ≤ L^j) ∧
      (∀ j ≤ n-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ n-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ M
    Geom b H₀ → Geom m H₁ →
    let C (z : SpaceTime) := (velocityJacobian Y z).adjoint
    let Aflow (z : SpaceTime) := (C z).comp (velocityJacobian v (flowLift Y z)).adjoint
    ∀ (A A' B B' : List Space → SpaceTime → Space →L[ℝ] Space)
      (hA : FinitePiolaSpatialCoefficients T m A)
      (hB : FinitePiolaSpatialCoefficients T m B)
      (hAb : ∀ l : List Space, l.length ≤ b → MemLp (A l) ∞ (labelSlabMeasure T))
      (hBb : ∀ l : List Space, l.length ≤ b → MemLp (B l) ∞ (labelSlabMeasure T)),
    EqOn (A []) C S → EqOn (B []) Aflow S →
    let M₀ := piolaSlabMultiplierTo b hAb
    let M₁ := piolaSlabMultiplierTo b hBb
    (∀ I : List (Fin 3), I.length ≤ b → ‖M₀ (I.map axis)‖ ≤ P^a ∧ ‖M₁ (I.map axis)‖ ≤ P^a) →
    ∀ {K₀ K₁ : ℝ}, 0 < K₀ → 0 ≤ K₁ → K₀ ≤ P^a → K₁ ≤ Z a*H →
    let Coefficients (F F' : List Space → SpaceTime → Space →L[ℝ] Space) (t : ℝ) :=
      let f (l : List Space) (x : Space) := spatialOperatorEntries (F' l (t,x))
      (∀ l ≠ [], ∀ x, F' l (t,x) = F l (t,x)) ∧
      (∀ l, ContDiff ℝ ∞ (f l)) ∧
      (∀ l u x, fderiv ℝ (f l) x u = f (u::l) x) ∧
      (∀ l : List Space, l.length ≤ m → MemLp (f l) 2 (volume : Measure Space)) ∧
      (∀ I : List (Fin 3), I.length ≤ b → lpNorm (f (I.map axis)) 2 volume ≤ K₀) ∧
      ∀ I : List (Fin 3), I.length ≤ m → lpNorm (f (I.map axis)) 2 volume ≤ K₁
    (∀ᵐ t ∂τ, Coefficients A A' t) → (∀ᵐ t ∂τ, Coefficients B B' t) →
    ∀ (G₀ G₁ : SpaceTime → Space) (U₀ : List Space → spaceFirstL2 T)
      (Q : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo m U₀ →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => Q l t)) →
    let e := slabSpatialSlices T
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (U₀ []) t x = G₀ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT (Q []) t x = G₁ (t,x)) →
    ∀ {F₀ F : ℝ}, 0 ≤ F₀ → 0 ≤ F →
    labelTimeSobolevNorm U₀ b+Real.sqrt T*‖spatialSobolevTraceSize Q b‖ ≤ P^a*F₀ →
    labelTimeSobolevNorm U₀ m+Real.sqrt T*‖spatialSobolevTraceSize Q m‖ ≤ Z a*(F+H*F₀) →
    ∃ d₀ d₁ : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m d₀ ∧ HasSpatialWeakDerivativesTo m d₁ ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (d₀ []) t x = C (t,x) (G₁ (flowLift Y (t,x)))) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (d₁ []) t x =
        C (t,x) ((velocityJacobian v (flowLift Y (t,x))).adjoint (G₁ (flowLift Y (t,x)))-G₀ (flowLift Y (t,x)))) ∧
      labelTimeSobolevNorm d₀ b+labelTimeSobolevNorm d₁ b ≤ P^dFixed*F₀ ∧
      labelTimeSobolevNorm d₀ m+labelTimeSobolevNorm d₁ m ≤ Z dHigh*(F+H*F₀) := by
  obtain ⟨e₀,e₁,hFlow⟩ := exists_finite_piolaSource_pullbackSobolev_of_C1 b a (by omega) θ hθ₀ hθ
  let c := a+e₀+e₁+1
  obtain ⟨kFixed,kHigh,hProduct⟩ := exists_finite_piolaJacobiSource_Sobolev_twoOrders_of_pullbacks b c hb θ hθ₀
  refine ⟨kFixed,kHigh,?_⟩
  intro T P hT hP m hbm X v Y hY hMeas hXs d J K H₀ H₁ L H hd hJ hK hH₀ hH₁ hL hH
    hJK hKP hD hH₀P Z hH₁P hDet hInv S D hWord hCap hSlope τ Geom hGeom₀ hGeom₁ C Aflow
    A A' B B' hA hB hAb hBb hA₀ hB₀ M₀ M₁ hSup K₀ K₁ hK₀ hK₁ hK₀P hK₁P
    Coefficients hEstA hEstB G₀ G₁ U₀ Q hU₀ hQ e hRep₀ hQRep F₀ F hF₀ hF hNormQ₀ hNormQ₁
  have hθm := hθ₀ m
  let U₁ (l : List Space) := e (traceToLp hT (Q l))
  have hU₁ : HasSpatialWeakDerivativesTo m U₁ :=
    hasSpatialWeakDerivativesTo_slabTrace hT m Q hQ
  have hRep₁ : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, e.symm (U₁ []) t x = G₁ (t,x) := by
    rw [show e.symm (U₁ []) = traceToLp hT (Q []) from e.symm_apply_apply _]
    filter_upwards [traceToLp_ae hT (Q []),hQRep] with t ht hG
    change traceToLp hT (Q []) t = traceExtension hT (Q []) t at ht
    rw [ht]
    exact hG
  have hNorm₀ : labelTimeSobolevNorm U₀ b+labelTimeSobolevNorm U₁ b ≤ P^a*F₀ :=
    (add_le_add (le_refl (labelTimeSobolevNorm U₀ b)) (labelTimeSobolevNorm_traceToLp_le hT Q b)).trans hNormQ₀
  have hNorm₁ : labelTimeSobolevNorm U₀ m+labelTimeSobolevNorm U₁ m ≤ Z a*(F+H*F₀) :=
    (add_le_add (le_refl (labelTimeSobolevNorm U₀ m)) (labelTimeSobolevNorm_traceToLp_le hT Q m)).trans hNormQ₁
  have hpull := hFlow hP hbm X hY hMeas hXs hd hJ hK hH₀ hH₁ hL hJK hKP hD hH₀P
    hH hH₁P hDet hInv hWord hCap hSlope hGeom₀ hGeom₁
  obtain ⟨V₀,hV₀,hV₀Rep,hV₀Low,hV₀High⟩ := hpull U₀ G₀ hU₀ hRep₀
  obtain ⟨V₁,hV₁,hV₁Rep,hV₁Low,hV₁High⟩ := hpull U₁ G₁ hU₁ hRep₁
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  have hZ (n : ℕ) : 0 ≤ Z n := by dsimp only [Z]; positivity
  have hAdd (i j : ℕ) : Z i*Z j = Z (i+j) := by
    dsimp only [Z]
    rw [Nat.add_mul,Nat.cast_add,add_mul,Real.exp_add,pow_add]
    ring
  have hZMono : Monotone Z := by
    intro i j hij
    dsimp only [Z]
    exact mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right (m+1) hij))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)))
      (Real.exp_pos _).le (by positivity)
  have ha : a ≤ c := by dsimp only [c]; omega
  have hPcap : P^a ≤ P^c := pow_le_pow_right₀ hP₁ ha
  have hZcap : Z a ≤ Z c := hZMono ha
  let R := F+H*F₀
  have hR : 0 ≤ R := add_nonneg hF (mul_nonneg hH hF₀)
  have hZ₁ : 2 ≤ Z 1 := calc
    _ ≤ P := hP
    _ ≤ P^(m+1) := by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ m+1 by omega)
    _ ≤ _ := by
      dsimp only [Z]
      simp only [one_mul,Nat.cast_one]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hPZ : P^a ≤ Z a := calc
    _ ≤ P^(a*(m+1)) := pow_le_pow_right₀ hP₁ (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ m+1 by omega))
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hLow : labelTimeSobolevNorm V₀ b+labelTimeSobolevNorm V₁ b ≤ P^c*F₀ := calc
    _ ≤ P^e₀*(labelTimeSobolevNorm U₀ b+labelTimeSobolevNorm U₁ b) :=
      (add_le_add hV₀Low hV₁Low).trans_eq (mul_add _ _ _).symm
    _ ≤ P^e₀*(P^a*F₀) := mul_le_mul_of_nonneg_left hNorm₀ (pow_nonneg hP₀ _)
    _ = P^(e₀+a)*F₀ := by rw [pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp only [c]; omega)) hF₀
  have hMixed : H*(labelTimeSobolevNorm U₀ b+labelTimeSobolevNorm U₁ b) ≤ Z a*R := calc
    _ ≤ H*(P^a*F₀) := mul_le_mul_of_nonneg_left hNorm₀ hH
    _ = P^a*(H*F₀) := by ring
    _ ≤ _ := mul_le_mul hPZ (le_add_of_nonneg_left hF) (mul_nonneg hH hF₀) (hZ a)
  have hHigh : labelTimeSobolevNorm V₀ m+labelTimeSobolevNorm V₁ m ≤ Z c*R := calc
    _ ≤ Z e₁*(labelTimeSobolevNorm U₀ m+labelTimeSobolevNorm U₁ m+
        H*(labelTimeSobolevNorm U₀ b+labelTimeSobolevNorm U₁ b)) :=
      (add_le_add hV₀High hV₁High).trans_eq (by ring)
    _ ≤ Z e₁*(Z a*R+Z a*R) :=
      mul_le_mul_of_nonneg_left (add_le_add hNorm₁ hMixed) (hZ e₁)
    _ = 2*(Z (e₁+a)*R) := by rw [← hAdd]; ring
    _ ≤ Z 1*(Z (e₁+a)*R) :=
      mul_le_mul_of_nonneg_right hZ₁ (mul_nonneg (hZ _) hR)
    _ = Z (1+(e₁+a))*R := by rw [← mul_assoc,hAdd]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hZMono (by dsimp only [c]; omega)) hR
  exact hProduct hP hbm Y v G₀ G₁ A A' B B' hA hB hAb hBb hA₀ hB₀
    (fun I hI => ⟨(hSup I hI).1.trans hPcap,(hSup I hI).2.trans hPcap⟩)
    hK₀ hK₁ hH (hK₀P.trans hPcap) (hK₁P.trans (mul_le_mul_of_nonneg_right hZcap hH))
    hEstA hEstB V₀ V₁ hV₀ hV₁ hV₀Rep hV₁Rep hF₀ hF hLow hHigh

end ChaplyginBlowup.Acoustic
