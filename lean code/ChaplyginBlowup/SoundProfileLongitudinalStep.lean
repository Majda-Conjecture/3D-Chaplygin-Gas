import ChaplyginBlowup.SoundProfileTriangular
import ChaplyginBlowup.LocalSoundLongitudinal

/-! Append the actual next longitudinal wave. All previous residual
coefficients keep their exact value when this level is inserted. -/

noncomputable section

open Set Finset
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 5100000 in
theorem soundProfileCoefficient_congr_prefix {N k : ℕ} {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {V W : ℕ → SoundProfile} (h : ∀ j ≤ k+1, V j = W j) :
    soundProfileCoefficient N k Z φ V = soundProfileCoefficient N k Z φ W := by
  funext w
  let A (U : ℕ → SoundProfile) (j : ℕ) : SoundState :=
    let Y := profileFastJet (U j) w (fderiv ℝ φ w.1)
    Y (1,0)+soundSpaceOperator (Z w.1) Y
  let L (U : ℕ → SoundProfile) (ij : ℕ × ℕ) :=
    soundSpaceOperator (U ij.1 w) (profileSlowJet (U ij.2) w)
  let H (U : ℕ → SoundProfile) (ij : ℕ × ℕ) :=
    soundSpaceOperator (U ij.1 w) (profileFastJet (U ij.2) w (fderiv ℝ φ w.1))
  have h₁ :
      (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), profileLinearized Z (V j) w) =
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), profileLinearized Z (W j) w := by
    apply sum_congr rfl
    intro j hj
    rw [h j (by have := (mem_filter.mp hj).2; omega)]
  have h₂ : (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j-1 = k), A V j) =
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j-1 = k), A W j := by
    apply sum_congr rfl
    intro j hj
    have hJ : j-1 = k := (mem_filter.mp hj).2
    dsimp only [A]
    rw [h j (by omega)]
  have hPair {m : ℕ} {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs 1 N m) :
      ij.1 ≤ m ∧ ij.2 ≤ m := by
    have hj : ij.1+ij.2 = m := (mem_filter.mp hi).2
    omega
  have h₃ : (∑ ij ∈ profileLevelPairs 1 N k, L V ij) =
      ∑ ij ∈ profileLevelPairs 1 N k, L W ij := by
    apply sum_congr rfl
    intro ij hij
    obtain ⟨hi,hj⟩ := hPair hij
    dsimp only [L]
    rw [h _ (by omega : ij.1 ≤ k+1),h _ (by omega : ij.2 ≤ k+1)]
  have h₄ : (∑ ij ∈ profileLevelPairs 1 N (k+1), H V ij) =
      ∑ ij ∈ profileLevelPairs 1 N (k+1), H W ij := by
    apply sum_congr rfl
    intro ij hij
    obtain ⟨hi,hj⟩ := hPair hij
    dsimp only [H]
    rw [h _ hi,h _ hj]
  change (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), profileLinearized Z (V j) w)+
    (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j-1 = k), A V j)+
    (∑ ij ∈ profileLevelPairs 1 N k, L V ij)+(∑ ij ∈ profileLevelPairs 1 N (k+1), H V ij) =
    (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), profileLinearized Z (W j) w)+
    (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j-1 = k), A W j)+
    (∑ ij ∈ profileLevelPairs 1 N k, L W ij)+(∑ ij ∈ profileLevelPairs 1 N (k+1), H W ij)
  rw [h₁,h₂,h₃,h₄]

set_option maxHeartbeats 6500000 in
theorem exists_first_longitudinal_profile {O : Set SpaceTime} (hO : IsOpen O)
    {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 1 < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    {a : SpaceTime → Space} {f d : SpaceTime × ℝ → ℝ}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O) :
    let Ω := O ×ˢ (univ : Set ℝ)
    let m := spatialGradient φ
    let c (z : SpaceTime) := (Z z).snd
    let F := profileLinearized Z (V 1)
    (∀ z ∈ O, materialDerivative (fun x => (Z x).fst) φ z = 0 ∧
      c z ≠ 0 ∧ m z ≠ 0 ∧ ⟪m z,a z⟫ = 0) →
    (∀ w ∈ Ω, V 1 w = (f w • a w.1,0) ∧ profileAngleDerivative (V 1) w = (d w • a w.1,0)) →
    ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) P ∧ averageOf P (fun θ => F (z,θ)) = 0) →
    (∀ w ∈ Ω, ∃ b : ℝ, (F w).fst = b • m w.1) →
    ∃ W : SoundProfile, ContDiffOn ℝ ∞ W Ω ∧
      W = (fun w => -phaseAcousticInverse (c w.1) (m w.1)
        (normalizedPrimitive P (fun θ => F (w.1,θ)) w.2)) ∧
      (∀ z ∈ O, Function.Periodic (fun θ => W (z,θ)) P ∧ averageOf P (fun θ => W (z,θ)) = 0) ∧
      (∀ z ∈ O, (∀ θ, F (z,θ) = F (z,0)) → ∀ θ, W (z,θ) = 0) ∧
      let V' := Function.update V 2 W
      EqOn (soundProfileCoefficient N 0 Z φ V') 0 Ω ∧
        EqOn (soundProfileCoefficient N 1 Z φ V') 0 Ω := by
  intro Ω m c F hGeo hV hF hPeriod hLong
  obtain ⟨W,hW,hFormula,hWPeriod,hWzero⟩ := exists_longitudinalProfile_on_open hP hO hZ.snd
    (spatialGradient_contDiffOn hO hφ) (fun z hz => (hGeo z hz).2.1) (fun z hz => (hGeo z hz).2.2.1)
    hF (fun z hz => (hPeriod z hz).1) (fun z hz => (hPeriod z hz).2)
  let V' := Function.update V 2 W
  have hOld : V' 1 = V 1 := Function.update_of_ne (by decide : (1:ℕ) ≠ 2) W V
  have hNew : V' 2 = W := Function.update_self _ _ _
  refine ⟨W,hW,hFormula,fun z hz => ⟨(hWPeriod z hz).1,(hWPeriod z hz).2.1⟩,hWzero,?_,?_⟩
  · intro w hw
    have hφ' := (hφ.contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    exact soundProfileCoefficient_leading_zero hN.le hφ' (hGeo w.1 hw.1).1 (hGeo w.1 hw.1).2.2.2
      (V := V') (by rw [hOld]; exact (hV w hw).2)
  · intro w hw
    obtain ⟨hAdv,hc₀,hm₀,ha₀⟩ := hGeo w.1 hw.1
    have hφ' := (hφ.contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    rw [soundProfileCoefficient_first_order hN hφ' hAdv ha₀ (V := V')
      (by rw [hOld]; exact (hV w hw).1),hOld,hNew]
    have hAng := ((hWPeriod w.1 hw.1).2.2 w.2).2
    have hInv : (-c w.1) • soundExchange (m w.1) (phaseAcousticInverse (c w.1) (m w.1) (F w)) = F w := by
      rw [soundFast_acousticInverse hc₀ hm₀]
      obtain ⟨b,hb⟩ := hLong w hw
      apply Prod.ext
      · change (⟪m w.1,(F w).fst⟫/‖m w.1‖^2) • m w.1 = (F w).fst
        rw [hb,real_inner_smul_right,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _
          (pow_ne_zero _ (norm_ne_zero_iff.mpr hm₀))]
      · rfl
    have hNeg (Y : SoundState) : soundExchange (m w.1) (-Y) = -soundExchange (m w.1) Y := by
      apply Prod.ext <;> simp [soundExchange,neg_smul,inner_neg_right]
    change (-c w.1) • soundExchange (m w.1) (profileAngleDerivative W w)+F w = 0
    rw [hAng,hNeg,smul_neg,hInv,neg_add_cancel]

set_option maxHeartbeats 6500000 in
theorem exists_fill_longitudinal_profile {O : Set SpaceTime} (hO : IsOpen O)
    {P : ℝ} (hP : 0 < P) {N n : ℕ} (hn : 2 ≤ n) (hN : n < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    {a : SpaceTime → Space} {f d : SpaceTime × ℝ → ℝ}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O) :
    let Ω := O ×ˢ (univ : Set ℝ)
    let m := spatialGradient φ
    let c (z : SpaceTime) := (Z z).snd
    let F (w : SpaceTime × ℝ) :=
      profileLinearized Z (V n) w+profileKnownForce n (m w.1) V w+
        (⟪m w.1,(V n w).fst⟫ • (d w • a w.1),0)
    (∀ z ∈ O, materialDerivative (fun x => (Z x).fst) φ z = 0 ∧
      c z ≠ 0 ∧ m z ≠ 0 ∧ ⟪m z,a z⟫ = 0) →
    (∀ w ∈ Ω, V 1 w = (f w • a w.1,0) ∧ profileAngleDerivative (V 1) w = (d w • a w.1,0)) →
    ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) P ∧ averageOf P (fun θ => F (z,θ)) = 0) →
    (∀ w ∈ Ω, ∃ b : ℝ, (F w).fst = b • m w.1) →
    ∃ W : SoundProfile, ContDiffOn ℝ ∞ W Ω ∧
      W = (fun w => -phaseAcousticInverse (c w.1) (m w.1)
        (normalizedPrimitive P (fun θ => F (w.1,θ)) w.2)) ∧
      (∀ z ∈ O, Function.Periodic (fun θ => W (z,θ)) P ∧ averageOf P (fun θ => W (z,θ)) = 0) ∧
      (∀ z ∈ O, (∀ θ, F (z,θ) = F (z,0)) → ∀ θ, W (z,θ) = 0) ∧
      let V' := Function.update V (n+1) W
      (∀ k < n, soundProfileCoefficient N k Z φ V' = soundProfileCoefficient N k Z φ V) ∧
        EqOn (soundProfileCoefficient N n Z φ V') 0 Ω := by
  intro Ω m c F hGeo hV hF hPeriod hLong
  obtain ⟨W,hW,hFormula,hWPeriod,hWzero⟩ := exists_longitudinalProfile_on_open hP hO hZ.snd
    (spatialGradient_contDiffOn hO hφ) (fun z hz => (hGeo z hz).2.1) (fun z hz => (hGeo z hz).2.2.1)
    hF (fun z hz => (hPeriod z hz).1) (fun z hz => (hPeriod z hz).2)
  let V' := Function.update V (n+1) W
  have hOld (j : ℕ) (hj : j ≤ n) : V' j = V j :=
    Function.update_of_ne (show j ≠ n+1 by omega) W V
  have hNew : V' (n+1) = W := Function.update_self _ _ _
  refine ⟨W,hW,hFormula,fun z hz => ⟨(hWPeriod z hz).1,(hWPeriod z hz).2.1⟩,hWzero,?_,?_⟩
  · intro k hk
    exact soundProfileCoefficient_congr_prefix (fun j hj => hOld j (by omega))
  · intro w hw
    obtain ⟨hAdv,hc₀,hm₀,ha₀⟩ := hGeo w.1 hw.1
    have hφ' := (hφ.contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    have hKnown := profileKnownForce_congr (V := V') (W := V)
      (fun j hj => hOld j hj.le) (m w.1) w
    apply soundProfileCoefficient_intermediate_zero hn hN hφ' hAdv hc₀ hm₀ ha₀
      (V := V') (by rw [hOld 1 (by omega)]; exact (hV w hw).1)
      (by rw [hOld 1 (by omega)]; exact (hV w hw).2)
    · rw [hOld n le_rfl,hKnown]
      exact hLong w hw
    · rw [hNew,hOld n le_rfl,hKnown]
      exact ((hWPeriod w.1 hw.1).2.2 w.2).2

end ChaplyginBlowup.Acoustic
