import ChaplyginBlowup.CompactExteriorSoundData
import ChaplyginBlowup.SoundCauchyCompactFlow
import ChaplyginBlowup.CompactFlowSupport

/-! The actual compact exterior Cauchy solution and the compact
transfer on the same radius as the initial-data norm estimate. -/

noncomputable section

open Filter Set MeasureTheory Finset
open scoped ContDiff Topology ENNReal

namespace ChaplyginBlowup.Gluing

open Acoustic Sobolev

/-- One actual exterior solution on the doubled interval, with the freely prescribed physical smallness. -/
theorem eventually_exists_actual_exteriorFlow {T ζ : ℝ} (hT : 0 < T) (hζ : 0 < ζ) (d : Data)
    (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    {ρMin : ℝ} (hMin : 0 < ρMin) (hLow : ∀ x, ρMin ≤ d.ρ x)
    (hv₂ : ∀ m, MeasureTheory.MemLp (iteratedFDeriv ℝ m d.v) 2 MeasureTheory.volume)
    (hρ₂ : ∀ m, MeasureTheory.MemLp (iteratedFDeriv ℝ m (fun x => d.ρ x-1)) 2 MeasureTheory.volume) :
    let R (k : ℕ) := 8*((k:ℝ)+1)
    ∀ᶠ k in atTop, ∃ w : Flow, SolvesOn w (2*T) ∧ w.trace = compactExteriorData (R k) d ∧
      (∀ t ∈ Icc 0 (2*T), ∀ x, ‖w.v t x‖+‖(w.ρ t x)⁻¹-1‖ ≤ ζ ∧ 1/2 ≤ w.ρ t x ∧ w.ρ t x ≤ 3/2) ∧
      (∀ t ∈ Ico 0 (2*T), ∀ x, 2*R k+t < ‖x‖ → w.v t x = 0 ∧ w.ρ t x = 1) ∧
      ∀ s : ℝ, w.SobolevRegularity s (2*T) := by
  intro R
  obtain ⟨τ₀,B,hτ,hB,hSolve⟩ := exists_soundCauchyCompactFlow
  obtain ⟨hSupport,hDecay⟩ := compactExteriorData_soundEnergy_tendsto_zero d hv hρ hMin hLow hv₂ hρ₂
  have hTime : 0 < 2*T := mul_pos zero_lt_two hT
  let e := min (min (τ₀/(2*T)) ((3*B)⁻¹)) (ζ/(2*B))
  have hTwo : 0 < 2*B := by positivity
  have he : 0 < e := lt_min (lt_min (div_pos hτ hTime) (inv_pos.mpr (by positivity))) (div_pos hζ hTwo)
  have hLife : e*(2*T) ≤ τ₀ := (le_div_iff₀ hTime).1 ((min_le_left _ _).trans (min_le_left _ _))
  have hSmall : B*e ≤ 1/3 := calc
    _ ≤ B*((3*B)⁻¹) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hB.le
    _ = _ := by field_simp
  have hState : 2*B*e ≤ ζ := by
    rw [mul_comm (2*B) e]
    exact (le_div_iff₀ hTwo).mp (min_le_right _ _)
  filter_upwards [hDecay.eventually_le_const (sq_pos_of_pos he)] with k hEnergy
  let q := compactExteriorData (R k) d
  obtain ⟨w,hw,hv₀,hρ₀,hCap,hOutside,hRegular⟩ :=
    hSolve hTime he hLife hSmall q.v (fun x => (q.ρ x)⁻¹) (2*R k)
      (hSupport k).1 (hSupport k).2 hEnergy
  have hDensity : w.ρ 0 = q.ρ := by
    funext x
    exact (congrFun hρ₀ x).trans (inv_inv (q.ρ x))
  have hTrace : w.trace = q := congrArg₂ Data.mk hv₀ hDensity
  refine ⟨w,hw,hTrace,?_,hOutside,hRegular⟩
  intro t ht x
  obtain ⟨hV,hRho⟩ := hCap t ht x
  exact ⟨hV.trans hState,hRho⟩

end ChaplyginBlowup.Gluing
