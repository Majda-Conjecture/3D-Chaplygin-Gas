import ChaplyginBlowup.SoundProfileCoefficients
import ChaplyginBlowup.SoundLongitudinalProfile

/-! The exact coefficients reduce to the manuscript's triangular
recursion once the phase is transported and the leading mode is transverse. -/

noncomputable section

open Finset ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private theorem profileTransportedFast {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {w : SpaceTime × ℝ} (hφ : DifferentiableAt ℝ φ w.1)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ w.1 = 0) (V : SoundProfile) :
    profileFastJet V w (fderiv ℝ φ w.1) (1,0)+
      soundSpaceOperator (Z w.1) (profileFastJet V w (fderiv ℝ φ w.1)) =
      (-(Z w.1).snd) • soundExchange (spatialGradient φ w.1) (profileAngleDerivative V w) := by
  simpa only [profileFastJet,profileAngleDerivative,Prod.mk.eta] using
    soundFastSymbol_of_material_phase hφ hPhase (Z w.1).snd (profileAngleDerivative V w)

private theorem profileFastProduct_eq_jet {φ : SpaceTime → ℝ} {w : SpaceTime × ℝ}
    (hφ : DifferentiableAt ℝ φ w.1) (U : SoundState) (V : SoundProfile) :
    soundSpaceOperator U (profileFastJet V w (fderiv ℝ φ w.1)) =
      profileFastProduct (spatialGradient φ w.1) U (profileAngleDerivative V w) :=
  soundSpaceOperator_phaseJet hφ U (profileAngleDerivative V w)

theorem soundProfileCoefficient_leading_zero {N : ℕ} (hN : 1 ≤ N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {w : SpaceTime × ℝ} (hφ : DifferentiableAt ℝ φ w.1)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ w.1 = 0)
    {a : Space} (hPerp : ⟪spatialGradient φ w.1,a⟫ = 0)
    {V : ℕ → SoundProfile} {d : ℝ}
    (hD : profileAngleDerivative (V 1) w = (d • a,0)) :
    soundProfileCoefficient N 0 Z φ V w = 0 := by
  rw [soundProfileCoefficient,profileResidualCoefficient_initial hN,profileTransportedFast hφ hPhase,
    hD,soundExchange,Prod.snd,Prod.fst,zero_smul,real_inner_smul_right,hPerp,mul_zero]
  exact smul_zero _

/-- The leading transverse profile contributes no fast quadratic term
at order one. The next acoustic primitive sees just its slow residual. -/
theorem soundProfileCoefficient_first_order {N : ℕ} (hN : 1 < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {w : SpaceTime × ℝ} (hφ : DifferentiableAt ℝ φ w.1)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ w.1 = 0)
    {a : Space} (hPerp : ⟪spatialGradient φ w.1,a⟫ = 0)
    {V : ℕ → SoundProfile} {f : ℝ} (hV : V 1 w = (f • a,0)) :
    soundProfileCoefficient N 1 Z φ V w =
      (-(Z w.1).snd) • soundExchange (spatialGradient φ w.1) (profileAngleDerivative (V 2) w) +
        profileLinearized Z (V 1) w := by
  have hSlow : profileLevelPairs 1 N 1 = ∅ := by
    ext ij
    simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc,notMem_empty,iff_false]
    omega
  have hFast : profileLevelPairs 1 N 2 = {(1,1)} := by
    ext ij
    obtain ⟨i,j⟩ := ij
    simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc,mem_singleton,Prod.mk.injEq,
      Prod.fst,Prod.snd]
    omega
  have hQ : profileFastProduct (spatialGradient φ w.1) (V 1 w) (profileAngleDerivative (V 1) w) = 0 := by
    simp only [hV,profileFastProduct,Prod.fst,Prod.snd,real_inner_smul_right,hPerp,mul_zero,
      zero_smul,sub_zero]
  simp only [soundProfileCoefficient,profileResidualCoefficient_intermediate (le_refl (1:ℕ)) hN,
    hSlow,hFast,sum_empty,sum_singleton,add_zero]
  rw [profileTransportedFast hφ hPhase,profileFastProduct_eq_jet hφ,hQ,add_zero,add_comm]

set_option maxHeartbeats 6500000 in
theorem soundProfileCoefficient_intermediate_triangular {N n : ℕ} (hn : 2 ≤ n) (hN : n < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {w : SpaceTime × ℝ} (hφ : DifferentiableAt ℝ φ w.1)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ w.1 = 0)
    {a : Space} (hPerp : ⟪spatialGradient φ w.1,a⟫ = 0)
    {V : ℕ → SoundProfile} {f d : ℝ}
    (hV : V 1 w = (f • a,0)) (hD : profileAngleDerivative (V 1) w = (d • a,0)) :
    let m := spatialGradient φ w.1
    let B : SoundState := (⟪m,(V n w).fst⟫ • (d • a),0)
    soundProfileCoefficient N n Z φ V w =
      (-(Z w.1).snd) • soundExchange m (profileAngleDerivative (V (n+1)) w) +
        (profileLinearized Z (V n) w + profileKnownForce n m V w + B) := by
  intro m B
  have hQ := profile_quadratic_order_eq hn hN.le m a hPerp V w hV hD
  simp only [soundProfileCoefficient,profileResidualCoefficient_intermediate (by omega : 1 ≤ n) hN]
  rw [profileTransportedFast hφ hPhase]
  simp_rw [profileFastProduct_eq_jet hφ]
  have h := congrArg (fun Q : SoundState =>
    (-(Z w.1).snd) • soundExchange m (profileAngleDerivative (V (n+1)) w) +
      profileLinearized Z (V n) w + Q) hQ
  dsimp only [B]
  convert h using 1 <;> abel

/-- When the mean and transverse equations leave a longitudinal force,
the acoustic primitive cancels the whole coefficient. -/
theorem soundProfileCoefficient_intermediate_zero_of_exchange {N n : ℕ} (hn : 2 ≤ n) (hN : n < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {w : SpaceTime × ℝ} (hφ : DifferentiableAt ℝ φ w.1)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ w.1 = 0)
    (hc : (Z w.1).snd ≠ 0) (hm : spatialGradient φ w.1 ≠ 0)
    {a : Space} (hPerp : ⟪spatialGradient φ w.1,a⟫ = 0)
    {V : ℕ → SoundProfile} {f d : ℝ}
    (hV : V 1 w = (f • a,0)) (hD : profileAngleDerivative (V 1) w = (d • a,0)) :
    let m := spatialGradient φ w.1
    let F : SoundState := profileLinearized Z (V n) w + profileKnownForce n m V w +
      (⟪m,(V n w).fst⟫ • (d • a),0)
    (∃ b : ℝ, F.fst = b • m) →
    soundExchange m (profileAngleDerivative (V (n+1)) w) =
      soundExchange m (-phaseAcousticInverse (Z w.1).snd m F) →
    soundProfileCoefficient N n Z φ V w = 0 := by
  intro m F hLong hNext
  rw [soundProfileCoefficient_intermediate_triangular hn hN hφ hPhase hPerp hV hD]
  change (-(Z w.1).snd) • soundExchange m (profileAngleDerivative (V (n+1)) w)+F = 0
  have hSymbol : (-(Z w.1).snd) • soundExchange m (phaseAcousticInverse (Z w.1).snd m F) = F := by
    rw [soundFast_acousticInverse hc hm]
    obtain ⟨b,hb⟩ := hLong
    apply Prod.ext
    · change (⟪m,F.fst⟫/‖m‖^2) • m = F.fst
      rw [hb,real_inner_smul_right,real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hm))]
    · rfl
  have hNeg (U : SoundState) : soundExchange m (-U) = -soundExchange m U := by
    apply Prod.ext <;> simp [soundExchange,neg_smul,inner_neg_right]
  rw [hNext,hNeg,smul_neg,hSymbol,neg_add_cancel]

theorem soundProfileCoefficient_intermediate_zero {N n : ℕ} (hn : 2 ≤ n) (hN : n < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {w : SpaceTime × ℝ} (hφ : DifferentiableAt ℝ φ w.1)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ w.1 = 0)
    (hc : (Z w.1).snd ≠ 0) (hm : spatialGradient φ w.1 ≠ 0)
    {a : Space} (hPerp : ⟪spatialGradient φ w.1,a⟫ = 0)
    {V : ℕ → SoundProfile} {f d : ℝ}
    (hV : V 1 w = (f • a,0)) (hD : profileAngleDerivative (V 1) w = (d • a,0)) :
    let m := spatialGradient φ w.1
    let F : SoundState := profileLinearized Z (V n) w + profileKnownForce n m V w +
      (⟪m,(V n w).fst⟫ • (d • a),0)
    (∃ b : ℝ, F.fst = b • m) →
    profileAngleDerivative (V (n+1)) w = -phaseAcousticInverse (Z w.1).snd m F →
    soundProfileCoefficient N n Z φ V w = 0 := by
  intro m F hLong hNext
  exact soundProfileCoefficient_intermediate_zero_of_exchange hn hN hφ hPhase hc hm hPerp hV hD hLong
    (congrArg (soundExchange m) hNext)

set_option maxHeartbeats 6800000 in
/-- At any intermediate level the actual normalized acoustic primitive
cancels the longitudinal remainder. The following mean and transverse
profiles may still be chosen in the kernel of the same fast symbol. -/
theorem soundProfileCoefficient_intermediate_zero_of_acousticPrimitive
    {N n : ℕ} (hn : 2 ≤ n) (hN : n < N) {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {x : SpaceTime} {θ period : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ x = 0)
    (hc : (Z x).snd ≠ 0) (hm : spatialGradient φ x ≠ 0)
    {a : Space} (ha : ⟪spatialGradient φ x,a⟫ = 0)
    {V : ℕ → SoundProfile} {f d : ℝ}
    (hV : V 1 (x,θ) = (f • a,0))
    (hD : profileAngleDerivative (V 1) (x,θ) = (d • a,0))
    (hNextDiff : DifferentiableAt ℝ (V (n+1)) (x,θ)) :
    let m := spatialGradient φ x
    let F (s : ℝ) := profileLinearized Z (V n) (x,s) + profileKnownForce n m V (x,s) +
      profileFastProduct m (V n (x,s)) (profileAngleDerivative (V 1) (x,s))
    Continuous F →
    (∀ s, ∃ r : ℝ, (F s).fst = r • m) → ∀ K : ℝ → SoundState,
    (∀ s, soundExchange m (K s) = 0) →
    (∀ s, V (n+1) (x,s) = K s + longitudinalProfile period (Z x).snd m F s) →
    soundProfileCoefficient N n Z φ V (x,θ) = 0 := by
  intro m F hF hLong K hK hNext
  let W : SoundProfile := V (n+1)
  have hθ : HasDerivAt (fun s => W (x,s)) (profileAngleDerivative W (x,θ)) θ := by
    have h := (hNextDiff.hasFDerivAt.comp θ (hasFDerivAt_prodMk_right x θ)).hasDerivAt
    exact h
  have hAng : soundExchange m (profileAngleDerivative W (x,θ)) =
      soundExchange m (-phaseAcousticInverse (Z x).snd m (F θ)) :=
    soundExchange_angleDerivative_of_longitudinalProfile (P := period) (c := (Z x).snd)
      (m := m) (F := F) (K := K) (V := fun s => W (x,s)) hF hθ hK hNext
  have hTerm : profileFastProduct m (V n (x,θ)) (profileAngleDerivative (V 1) (x,θ)) =
      (⟪m,(V n (x,θ)).fst⟫ • (d • a),0) := by
    rw [hD]
    exact (soundFast_triangular m a ha (V n (x,θ)) 0 d).2
  have hForce : F θ = profileLinearized Z (V n) (x,θ) + profileKnownForce n m V (x,θ) +
      (⟪m,(V n (x,θ)).fst⟫ • (d • a),0) := by
    dsimp only [F]
    rw [hTerm]
  exact soundProfileCoefficient_intermediate_zero_of_exchange
    (N := N) (n := n) (Z := Z) (φ := φ) (w := (x,θ)) (V := V)
    hn hN hφ hPhase hc hm ha hV hD
    (hForce ▸ hLong θ) (hForce ▸ hAng)

end ChaplyginBlowup.Acoustic
