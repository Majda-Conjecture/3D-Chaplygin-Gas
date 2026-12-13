import ChaplyginBlowup.OuterReferencePeak
import ChaplyginBlowup.OuterDerivativeSchedule

/-! The manuscript amplitudes have logarithms squaring at successive layers.
At fixed Mach number the preceding peak and the bounded tail are absorbed
by the new peak. Layer zero of the flow is the seed; index zero of the
amplitude sequence is the first oscillatory update. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def outerPeakAmplitude (z : ℝ) (n : ℕ) : ℝ := Real.exp (outerFastScale z n)

theorem eventually_outerPeakAmplitude_absorbs_previous {z μ : ℝ} (hz : 2 ≤ z)
    (hμ : 0 < μ) (C L : ℝ) :
    (∀ᶠ n in atTop, μ*outerPeakAmplitude z (n+1)/4 ≤
      μ*(outerPeakAmplitude z (n+1)-4*(C*outerPeakAmplitude z n)-4)-L) ∧
    Tendsto (fun n => μ*outerPeakAmplitude z (n+1)/4) atTop atTop := by
  let A := outerPeakAmplitude z
  have hA : Tendsto A atTop atTop := Real.tendsto_exp_atTop.comp (outerFastScale_tendsto hz)
  have hNext : Tendsto (fun n => A (n+1)) atTop atTop := (tendsto_add_atTop_iff_nat 1).2 hA
  have hGrow : Tendsto (fun n => μ*A (n+1)/4) atTop atTop :=
    (hNext.const_mul_atTop hμ).atTop_div_const (by norm_num)
  refine ⟨?_,hGrow⟩
  filter_upwards [(outerFastScale_tendsto hz).eventually (eventually_ge_atTop 2),
    hA.eventually (eventually_ge_atTop (8*C)),hGrow.eventually (eventually_ge_atTop (4*μ+L))]
    with n hScale hPrev hRest
  have hSq : A n*A n ≤ A (n+1) := by
    change Real.exp (outerFastScale z n)*Real.exp (outerFastScale z n) ≤ Real.exp ((outerFastScale z n)^2)
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [sq_nonneg (outerFastScale z n-2),hScale]
  have hHalf : 8*C*A n ≤ A (n+1) :=
    (mul_le_mul_of_nonneg_right hPrev (Real.exp_pos _).le).trans hSq
  change μ*A (n+1)/4 ≤ μ*(A (n+1)-4*(C*A n)-4)-L
  linarith only [mul_le_mul_of_nonneg_left hHalf hμ.le,hRest]

/-- The actual stage gradient and the reference velocity are compared at the
same time. At all sufficiently late peaks the lower bound is `μ A_j / 4`.
The proof discards only the finite prefix containing the seed and first layer. -/
theorem outerReferenceFlow_originBlowup_of_layers {z T μ M C : ℝ} (hz : 2 ≤ z)
    (hμ : 0 < μ) (hM : 0 ≤ M) (u : ℕ → Flow) (τ : ℕ → ℝ)
    (hτ : ∀ n, τ n ∈ Ico 0 T) (hTime : Tendsto τ atTop (𝓝 T))
    (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hD : ∀ p ∈ Ico 0 T ×ˢ (univ : Set Space), HasFDerivWithinAt (Z [])
      (soundJetDifferential [] (fun w => Z w p)) (Ico 0 T ×ˢ univ) p)
    (hTail : ∀ n (i : Fin 3), ‖(Z [i] (τ n,0)).snd-fderiv ℝ ((u n).v (τ n)) 0 (axis i)‖ ≤
      M*(2*(outerLayerFrequency z n)⁻¹))
    (p q : ℕ → Space) (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hpq : ∀ n, ⟪p n,q n⟫ = 0) (B E : ℕ → Space →L[ℝ] Space)
    (hB : ∀ n, ‖B n‖ ≤ C*outerPeakAmplitude z n)
    (hE : ∀ n, ‖E n‖ ≤ (outerLayerFrequency z (n+1))^(-(1/4):ℝ))
    (hShear : ∀ n, fderiv ℝ ((u (n+2)).v (τ (n+2))) 0 =
      μ • (B n+outerPeakAmplitude z (n+1) • (innerSL ℝ (p n)).smulRight (q n)+E n)) :
    (∀ᶠ n in atTop, μ*outerPeakAmplitude z (n+1)/4 ≤
      ‖curl ((outerReferenceFlow (Z [])).v (τ (n+2))) 0‖) ∧ OriginBlowup (outerReferenceFlow (Z [])) T := by
  have hFreq (n : ℕ) : 1 ≤ outerLayerFrequency z n := by
    apply Real.one_le_exp_iff.mpr
    have hs : 0 ≤ outerFastScale z n := by cases n with
      | zero => exact zero_le_two.trans hz
      | succ n => exact sq_nonneg _
    exact Real.rpow_nonneg hs _
  obtain ⟨hAbs,hA⟩ := eventually_outerPeakAmplitude_absorbs_previous hz hμ C (24*M)
  have hPeak : ∀ᶠ n in atTop, μ*outerPeakAmplitude z (n+1)/4 ≤
      ‖curl ((outerReferenceFlow (Z [])).v (τ (n+2))) 0‖ := by
    filter_upwards [hAbs] with n hn
    have hInv : (outerLayerFrequency z (n+2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hFreq _)
    have hErr := (hE n).trans (Real.rpow_le_one_of_one_le_of_nonpos (hFreq _) (by norm_num))
    have hCol (i : Fin 3) : ‖(Z [i] (τ (n+2),0)).snd-fderiv ℝ ((u (n+2)).v (τ (n+2))) 0 (axis i)‖ ≤ M*2 :=
      (hTail (n+2) i).trans (mul_le_mul_of_nonneg_left (by linarith only [hInv]) hM)
    have hActual := outerReferenceFlow_retains_central_shear (hτ (n+2)) hμ.le (show 0 ≤ outerPeakAmplitude z (n+1) from (Real.exp_pos _).le) Z
      ((u (n+2)).v (τ (n+2))) (p n) (q n) (hp n) (hq n) (hpq n) (B n) (E n) (hShear n)
      (hD _ ⟨hτ (n+2),mem_univ _⟩) hCol
    have hOld : outerPeakAmplitude z (n+1)-4*(C*outerPeakAmplitude z n)-4 ≤
        outerPeakAmplitude z (n+1)-4*‖B n‖-4*‖E n‖ := by linarith only [hErr,hB n]
    linarith only [hn,mul_le_mul_of_nonneg_left hOld hμ.le,hActual]
  refine ⟨hPeak,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hPeak
  apply originBlowup_of_left_peak_sequence (fun k => τ ((k+N)+2))
    (fun k => (hτ _).2) (((tendsto_add_atTop_iff_nat 2).2 hTime).comp (tendsto_add_atTop_nat N))
    (fun k => μ*outerPeakAmplitude z ((k+N)+1)/4) ((tendsto_add_atTop_iff_nat N).2 hA) (B := 0)
  exact fun k => by simpa only [sub_zero] using hN (k+N) (Nat.le_add_left N k)

end ChaplyginBlowup.Acoustic
