import ChaplyginBlowup.NewtonCarlemanReadoutNormalization
import ChaplyginBlowup.NewtonRadiusSchedule

/-! Each Newton trial has finite Carleman norm. Its normalized correction
bound yields the unit ball required by the first radius estimate. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, NormedSpace ℝ (H m)]

theorem carlemanOrderNorm_trial_of_scheduled_ball {freq G B Γ : ℝ}
    (hf : 0 < freq) (hG : 1 ≤ G) (hΓ : 0 ≤ Γ)
    (P : ∀ m, H m →L[ℝ] E) (hP : ∀ m, Function.Injective (P m))
    (n : ℕ) (base z : E)
    (hBase : carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (B*G))) :
    let radius := iterationRadius 1 n*G
    carlemanOrderNorm radius freq P z ≤ ENNReal.ofReal (Real.exp (-Γ*G)) →
    carlemanOrderNorm radius freq P z ≤ 1 ∧
      carlemanOrderNorm radius freq P (base+z) ≤ ENNReal.ofReal (Real.exp (B*G))+1 ∧
      carlemanOrderNorm radius freq P (base+z) ≠ ⊤ := by
  intro radius hz
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hr : G ≤ radius := le_mul_of_one_le_left hG₀ (iterationRadius_bounds 1 n).1
  have hBase' : carlemanOrderNorm radius freq P base ≤ ENNReal.ofReal (Real.exp (B*G)) :=
    (carlemanOrderNorm_antitone_radius hf.le hr P base).trans hBase
  have hz' : carlemanOrderNorm radius freq P z ≤ 1 := hz.trans (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΓ) hG₀)))
  have hTrial := (carlemanOrderNorm_add_le hf P hP base z).trans (add_le_add hBase' hz')
  exact ⟨hz',hTrial,ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩) hTrial⟩

end ChaplyginBlowup.Newton
