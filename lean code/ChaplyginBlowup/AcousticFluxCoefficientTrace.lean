import ChaplyginBlowup.AcousticPhysicalCoefficientNorms
import ChaplyginBlowup.SmoothBackgroundSobolevTrace

/-! The coefficients of the physical fluxes are the actual sound speed
powers and the actual velocity components on the closed slab. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10000000 in
/-- Read the three shifted flux coefficients from the same physical
background trace. Any retained order is estimated using only that order
of the background trace. -/
theorem acousticFluxCoefficient_words_of_finite_background {T P : ℝ} (hP : 2 ≤ P)
    {n : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (B : List Space → Trace T EnergySpace)
    (hB : ∀ t, HasSpatialWeakDerivativesTo n (fun l => B l t))
    (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hRange : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) :
    ∀ k, 0 < k → k ≤ n →
    let A := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*((3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖))
    0 < A ∧ ∀ (t : Icc (0:ℝ) T) (w : List (Fin 3)), w.length ≤ k →
      let H (f : Space → ℝ) :=
        MemLp (orderedDerivative (w.map axis) f) 2 (volume : Measure Space) ∧
          lpNorm (orderedDerivative (w.map axis) f) 2 volume ≤ A
      H (fun x => c (t,x)^3-1) ∧ H (fun x => (c (t,x))⁻¹-1) ∧ ∀ i : Fin 3, H (fun x => v (t,x) i) := by
  intro k hk hkn A
  let I := Icc (0:ℝ) T
  let F (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let N := (3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hF (t : I) : ContDiff ℝ ∞ (F t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  refine ⟨by dsimp only [A]; positivity,?_⟩
  intro t w hw H
  have hBound {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
      (L : AcousticFibre →L[ℝ] K) (hL : ‖L‖ ≤ 1) (j : ℕ) (hj : j ≤ k) :
      MemLp (iteratedFDeriv ℝ j (L ∘ F t)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (L ∘ F t)) 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace hj L B F hF
      (fun s l d hl => hB s l d (lt_of_lt_of_le hl hkn)) hB₀ t
    refine ⟨h.1,h.2.trans ?_⟩
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) _ (by positivity) (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hL (norm_nonneg (spatialSobolevTraceSize B k))
    rw [one_mul] at h₁
    exact h₁.trans (le_add_of_nonneg_left zero_le_one)
  let L₀ := WithLp.fstL 2 ℝ ℝ Space
  let L₁ := WithLp.sndL 2 ℝ ℝ Space
  have hL₀ : ‖L₀‖ ≤ 1 := L₀.opNorm_le_bound zero_le_one fun z => by
    change ‖z.fst‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) z
  have hL₁ : ‖L₁‖ ≤ 1 := L₁.opNorm_le_bound zero_le_one fun z => by
    change ‖z.snd‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) z
  exact lpNorm_acousticFluxCoefficient_words hP hN _ _ (hc t) (hv t) (hRange t) hk
    (hBound L₀ hL₀) (hBound L₁ hL₁) w hw

end ChaplyginBlowup.Acoustic
