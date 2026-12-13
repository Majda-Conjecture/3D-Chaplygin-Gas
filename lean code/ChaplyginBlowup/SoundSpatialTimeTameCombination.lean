import ChaplyginBlowup.SoundTimeRateQuantitativeCombination

/-! Combine the same-solution spatial estimate with the strong time-rate
bound. A zero low source is included without adding an inhomogeneous term. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Acoustic

theorem soundWeightedTimeRates_le_of_spatialBounds
    {U Ulo V W F Ft Flo Bg Bt H K Klo : ℝ}
    (hF : 0 ≤ F) (hFt : 0 ≤ Ft) (hFlo : 0 ≤ Flo)
    (hBg : 0 ≤ Bg) (hBt : 0 ≤ Bt) (hH : 1 ≤ H) (hK : 0 ≤ K) (hKlo : 0 ≤ Klo)
    (hSpatial : U ≤ K*(F+Bg*Flo))
    (hLow : Ulo ≤ Klo*Flo)
    (hRates : ∀ L > 0, Ulo ≤ L → max V W ≤ H*(F+Ft+U+Bt*(Flo+L))) :
    max U (max V W) ≤ H*(2+K+Klo)*(F+Ft+(Bg+Bt)*Flo) := by
  let S := F+Ft+(Bg+Bt)*Flo
  have hS : 0 ≤ S := add_nonneg (add_nonneg hF hFt) (mul_nonneg (add_nonneg hBg hBt) hFlo)
  have hForce : F+Ft ≤ S := le_add_of_nonneg_right (mul_nonneg (add_nonneg hBg hBt) hFlo)
  have hSpatialS : F+Bg*Flo ≤ S := by
    dsimp only [S]
    rw [add_mul]
    linarith only [hFt,mul_nonneg hBt hFlo]
  have hUS : U ≤ K*S := hSpatial.trans (mul_le_mul_of_nonneg_left hSpatialS hK)
  have hBtS : Bt*Flo ≤ S := by
    dsimp only [S]
    rw [add_mul]
    linarith only [hF,hFt,mul_nonneg hBg hFlo]
  have hRate₀ : max V W ≤ H*(F+Ft+U+Bt*(Flo+Klo*Flo)) := by
    let f (ε : ℝ) := H*(F+Ft+U+Bt*(Flo+(Klo*Flo+ε)))
    have hf : Continuous f := by dsimp only [f]; fun_prop
    have hlim : Tendsto f (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f 0)) :=
      hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hEventually : ∀ᶠ ε : ℝ in 𝓝[Ioi (0:ℝ)] 0, max V W ≤ f ε := by
      filter_upwards [self_mem_nhdsWithin] with ε he
      have hp : 0 < ε := he
      exact hRates (Klo*Flo+ε) (add_pos_of_nonneg_of_pos (mul_nonneg hKlo hFlo) hp)
        (hLow.trans (le_add_of_nonneg_right hp.le))
    simpa only [f,add_zero] using
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim hEventually
  have hLowS : Bt*(Flo+Klo*Flo) ≤ (1+Klo)*S := by
    rw [show Bt*(Flo+Klo*Flo) = (1+Klo)*(Bt*Flo) by ring]
    exact mul_le_mul_of_nonneg_left hBtS (by positivity)
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  refine max_le ?_ ?_
  · calc
      U ≤ K*S := hUS
      _ ≤ (2+K+Klo)*S := mul_le_mul_of_nonneg_right (by linarith only [hKlo]) hS
      _ ≤ H*(2+K+Klo)*S := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (by positivity : 0 ≤ 2+K+Klo) hS) hH
  · calc
      max V W ≤ H*(F+Ft+U+Bt*(Flo+Klo*Flo)) := hRate₀
      _ ≤ H*(S+K*S+(1+Klo)*S) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hForce hUS) hLowS) hH₀
      _ = H*(2+K+Klo)*S := by ring

end ChaplyginBlowup.Acoustic
