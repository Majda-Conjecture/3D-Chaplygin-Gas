import ChaplyginBlowup.ManuscriptOffShellBackgroundTraces
import ChaplyginBlowup.SoundOffShellResidualTrace
import ChaplyginBlowup.ManuscriptInverseNorm

/-! The high background coefficient in the same right inverse depends
on the actual sound state through total order (n+2). -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 48000000 in
theorem exists_manuscriptOffShellBackground_from_physicalTraces :
    ∃ Cr Cγ Ce : ℝ, 0 < Cr ∧ 0 < Cγ ∧ 0 < Ce ∧
      ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P →
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space)
        (U V : List Space → Trace T EnergySpace),
      let z (t : Icc (0:ℝ) T) (x : Space) := soundPerturbation v c (t,x)
      (∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x) ∧ DifferentiableAt ℝ v (t,x)) →
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
      (∀ t, ContDiff ℝ ∞ (z t)) →
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => (soundResidual v c (t,x)).1)) →
      (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] z t) →
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0)) →
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w)) (V w t) (Icc 0 T) t) →
      let A (m : ℕ) := Cr*(2:ℝ)^(7*m)*(2:ℝ)^(4*(m+1)^3)*(2:ℝ)^(4*(m+1)^2)
      let B (m : ℕ) := Cγ*(2:ℝ)^(3*m)*((2:ℝ)^m*(P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3))*(3:ℝ)^m)
      ∃ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Γ w t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => E w t)) ∧
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume]
          fun x => relativeMassResidual (fun z => (c z)⁻¹) v (t,x)) ∧
        (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
          fun x => spatialOperatorEntries (velocityJacobian (momentumResidual (fun z => (c z)⁻¹) v) (t,x))) ∧
        ∀ {b n : ℕ}, 3 ≤ b → b ≤ n → ∀ {L : ℝ}, 0 ≤ L →
          ‖spatialSobolevTraceSize U (b+1)‖ ≤ L → ‖spatialSobolevTraceSize V b‖ ≤ L →
          let k := (2:ℝ)^(n+1)
          let M := 1+B (n+1)*A (n+1)*((1+k*L)*k*(1+L)+k*k*((2+L)*L))+
            Ce*k*k*A (n+1)*(1+L)
          weightedInverseBackgroundSobolevNorm n U Γ E ≤ M*
            (1+‖spatialSobolevTraceSize U (n+2)‖+‖spatialSobolevTraceSize V (n+1)‖) := by
  obtain ⟨Cr,hCr,hRes⟩ := exists_soundResidualTrace_of_physicalBackground
  obtain ⟨Cγ,Ce,hCγ,hCe,hBg⟩ := exists_manuscriptOffShellBackgroundTraces_from_soundResidual
  refine ⟨Cr,Cγ,Ce,hCr,hCγ,hCe,?_⟩
  intro T P hT hP c v U V z hd hc hz he hRange hU hV hU₀ hV₀ hUt A B
  obtain ⟨F,hF,hF₀,hFN⟩ := hRes hT c v U V hd hz hU hV hU₀ hV₀ hUt
  obtain ⟨Γ,E,hΓ,hE,hΓ₀,hE₀,hEN,hΓN⟩ :=
    hBg hT.le hP c v U F (fun t x => (hd t x).1) hc he hRange hU hF hU₀ hF₀
  refine ⟨Γ,E,hΓ,hE,hΓ₀,hE₀,?_⟩
  intro b n hb hbn L hL hUl hVl k M
  let Uh := ‖spatialSobolevTraceSize U (n+2)‖
  let Vh := ‖spatialSobolevTraceSize V (n+1)‖
  let Z := Uh+Vh
  let K := A (n+1)
  have hP₀ : 0 ≤ P := by linarith only [hP]
  have hB : 0 ≤ B (n+1) := by positivity
  have hA (m : ℕ) : 0 ≤ A m := by positivity
  have hZ : 0 ≤ Z := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hK : 0 ≤ K := hA _
  have hk : 0 ≤ k := by positivity
  have hAl : A b ≤ K := by
    have hbn' : b ≤ n+1 := by omega
    apply mul_le_mul
    · apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hbn')) hCr.le
      · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hbn') 3))
      · positivity
      · positivity
    · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hbn') 2))
    · positivity
    · positivity
  have hFh : ‖spatialSobolevTraceSize F (n+1)‖ ≤ K*((1+L)*Z) := by
    refine (hFN hb (show b ≤ n+1 by omega)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    change Vh+(1+‖spatialSobolevTraceSize U (b+1)‖)*Uh ≤ _
    have h₁ : (1+‖spatialSobolevTraceSize U (b+1)‖)*Uh ≤ (1+L)*Uh :=
      mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hUl) (show 0 ≤ Uh from norm_nonneg _)
    have h₂ := mul_nonneg hL (show 0 ≤ Vh from norm_nonneg _)
    dsimp only [Z]
    nlinarith only [h₁,h₂]
  have hFl : ‖spatialSobolevTraceSize F b‖ ≤ K*((2+L)*L) := by
    refine (hFN hb le_rfl).trans (mul_le_mul hAl ?_ (by positivity) hK)
    have h₁ : (1+‖spatialSobolevTraceSize U (b+1)‖)*‖spatialSobolevTraceSize U (b+1)‖ ≤ (1+L)*L :=
      mul_le_mul (add_le_add (le_refl (1:ℝ)) hUl) hUl (norm_nonneg _) (by positivity)
    nlinarith only [hVl,h₁]
  have hkl : (2:ℝ)^b ≤ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hkn : (2:ℝ)^n ≤ k := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hZlo : (2:ℝ)^b*‖spatialSobolevTraceSize U b‖ ≤ k*L := by
    exact mul_le_mul hkl ((norm_spatialSobolevTraceSize_monotone U (Nat.le_succ b)).trans hUl) (norm_nonneg _) hk
  have hZhi : ‖spatialSobolevTraceSize U (n+1)‖ ≤ Z :=
    (norm_spatialSobolevTraceSize_monotone U (Nat.le_succ (n+1))).trans (le_add_of_nonneg_right (norm_nonneg _))
  let g := B (n+1)*K*((1+k*L)*k*(1+L)+k*k*((2+L)*L))
  let e := Ce*k*k*K*(1+L)
  have hg : 0 ≤ g := by positivity
  have he' : 0 ≤ e := by positivity
  have hγ : ‖spatialSobolevTraceSize Γ (n+1)‖ ≤ g*Z := by
    refine (hΓN hb (show b ≤ n+1 by omega)).trans ?_
    change B (n+1)*((1+(2:ℝ)^b*‖spatialSobolevTraceSize U b‖)*
      (k*‖spatialSobolevTraceSize F (n+1)‖)+(k*‖spatialSobolevTraceSize U (n+1)‖)*
        ((2:ℝ)^b*‖spatialSobolevTraceSize F b‖)) ≤ _
    calc
      _ ≤ B (n+1)*((1+k*L)*(k*(K*((1+L)*Z)))+(k*Z)*(k*(K*((2+L)*L)))) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply add_le_add
        · exact mul_le_mul (add_le_add le_rfl hZlo) (mul_le_mul_of_nonneg_left hFh hk)
            (by positivity) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hZhi hk) (mul_le_mul hkl hFl (norm_nonneg _) hk)
            (by positivity) (by positivity)
      _ = _ := by dsimp only [g]; ring
  have hE' : ‖spatialSobolevTraceSize E n‖ ≤ e*Z := by
    refine (hEN n).trans ((mul_le_mul (mul_le_mul_of_nonneg_right hkn hCe.le)
      (mul_le_mul_of_nonneg_left hFh hk) (by positivity) (by positivity)).trans_eq ?_)
    dsimp only [e]
    ring
  have hUhi : Uh ≤ Z := le_add_of_nonneg_right (norm_nonneg _)
  unfold weightedInverseBackgroundSobolevNorm
  calc
    _ ≤ 1+Z+g*Z+e*Z := add_le_add (add_le_add (add_le_add le_rfl hUhi) hγ) hE'
    _ ≤ (1+g+e)*(1+Z) := by nlinarith only [hg,he']
    _ = _ := by dsimp only [g,e,M,K,Z,Uh,Vh]; ring

end ChaplyginBlowup.Acoustic
