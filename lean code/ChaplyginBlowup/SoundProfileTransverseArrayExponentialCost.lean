import ChaplyginBlowup.SoundProfileTransverseGeometryExponentialCost
import ChaplyginBlowup.SoundProfileTransverseArrayBudget
import ChaplyginBlowup.SoundProfileTransverseHistoryCost
import ChaplyginBlowup.SoundProfileTransverseForcingEnvelope
import ChaplyginBlowup.SoundProfileTransverseLabelBudget
import ChaplyginBlowup.SoundProfilePullbackExponentialCost
import ChaplyginBlowup.LeadingProfileFrameExponentialCost
import ChaplyginBlowup.LeadingProfileFrameGeometryCost

/-! One comparison for the exact transverse recurrence, with the finer
bound on its derivative exponent kept separately. -/

noncomputable section

open Finset
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 1600000 in
theorem closedTransverseProfileArrayBudget_le_exp
    {Cg Cm Cs Cv Cforce T s w R Δ Jdet d a r H L ρpos Dpos Δinv Jinv
      Peak Kh Lv Jprop frameNorm U UA : ℝ} (N p n : ℕ) (hp : p ≤ N) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hU : 1 ≤ U) (ha : 0 ≤ a) (haU : 1+a ≤ UA) (hAU : UA ≤ U)
    (hCg : 0 ≤ Cg) (hCm : 0 ≤ Cm) (hCs : 0 ≤ Cs) (hCv : 0 ≤ Cv) (hCf : 0 ≤ Cforce)
    (hs : 0 ≤ s) (hsT : s ≤ T) (hTU : T ≤ Real.exp U) (hw : 0 ≤ w) (hw' : w ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hΔ : 0 ≤ Δ) (hΔU : Δ ≤ Real.exp U) (hJ : 0 ≤ Jdet) (hJU : Jdet ≤ Real.exp U)
    (hΔi : 0 ≤ Δinv) (hΔiU : Δinv ≤ Real.exp U) (hJi : 0 ≤ Jinv) (hJiU : Jinv ≤ Real.exp U)
    (hd : 0 ≤ d) (hdU : d ≤ Real.exp U) (hr : 1 ≤ r) (hrU : r ≤ Real.exp U)
    (hH : 0 ≤ H) (hHU : H ≤ Real.exp U) (hL : 0 ≤ L) (hLU : L ≤ Real.exp U)
    (hρ : 0 ≤ ρpos) (hρU : ρpos ≤ Real.exp U) (hD : 0 ≤ Dpos) (hDU : Dpos ≤ Real.exp U)
    (hP : 0 ≤ Peak) (hPU : Peak ≤ Real.exp U) (hLv : 0 ≤ Lv) (hLvU : Lv ≤ Real.exp U)
    (hJP : 0 ≤ Jprop) (hJPU : Jprop ≤ Real.exp U) (hF : 0 ≤ frameNorm) (hFU : frameNorm ≤ Real.exp U)
    (hGap : 0 < 1-Kh*(s/Real.pi)^2) (hGapU : (1-Kh*(s/Real.pi)^2)⁻¹ ≤ Real.exp U)
    (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
    (hCo₀ : ∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j)
    (hCo : ∀ j ≤ p-1, Hv j ≤ Real.exp U ∧ Hb j ≤ Real.exp U ∧ Hc j ≤ Real.exp U ∧ Hi j ≤ Real.exp U)
    (hSlot₀ : ∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j)
    (hSlot : ∀ i ∈ Icc 1 n, ∀ j ≤ p-1, Hm i j ≤ Real.exp U ∧ Hu i j ≤ Real.exp U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let U₀ := 4*U
    let Uforce := (320+Cs*(2:ℝ)^32+Cv*(2:ℝ)^32)*Q^32*U₀
    let U₁ := (60+Cforce*(2:ℝ)^31)*Q^16*Uforce
    let Uframe := (180+15*Cg*(2:ℝ)^32)*Q^31*U
    let Ulabel := U₁+Uframe+40*U
    let V := 40*Q*Ulabel
    let C := closedTransverseProfileArrayBudget Cg Cm Cs Cv Cforce T s w R Δ Jdet d a r H L θ ρpos Dpos Δinv Jinv
      Peak Kh Lv Jprop frameNorm p n Hv Hb Hc Hi Hm Hu
    C.1 ≤ Real.exp ((272+10*Cm*(2:ℝ)^31)*Q^33*V) ∧
      1+C.2.1 ≤ ((p:ℝ)+1)*(UA*Real.exp 1) ∧ C.2.2 ≤ Real.exp (24*Q*V) := by
  intro Q θ U₀ Uforce U₁ Uframe Ulabel V C
  obtain ⟨hUk,hH₂z,hH₂',hH₀z,hH₀',hrfz,hrf'⟩ := closedTransverseForcingArrayBudget_le_exp
    (Cs := Cs) (Cv := Cv) (Cforce := Cforce) (a := a) N p n hp hn hnN hU ha haU hAU hCs hCv hCf hw hw' hR
    hΔi hΔiU hJi hJiU hr hrU hρ hρU hD hDU hP hPU Hv Hb Hc Hi Hm Hu hCo₀ hCo hSlot₀ hSlot
  exact closedTransverseGeometryArrayBudget_le_exp (U₁ := U₁) (a := a) (Cg := Cg) (Cm := Cm)
    N p hp hU ha haU hAU hCg hCm hs hsT hTU hw hw' hR hΔ hΔU hJ hJU hd hdU hr hrU hH hHU hL hLU
    hLv hLvU hJP hJPU hF hFU hGap hGapU hUk hH₂z hH₂' hH₀z hH₀' hrfz hrf'

end ChaplyginBlowup.Acoustic
