import ChaplyginBlowup.PreparedPacketRadialCoefficientCover

/-! The parent's half budget leaves an eighth for the leading packet
and a further eighth for the two inverse-frequency errors. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

/-- Keep the packet and tail factors at the actual radius used by the
coefficient cover. The two smaller errors share one eighth of the budget. -/
theorem preparedPacket_radialCoefficientCover_with_margin {T a R r A E M ε : ℝ}
    (ha : 1 < a) (hR : 0 < R) (hr : 0 < r) (hA : 0 ≤ A) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (c₀ c : SpaceTime → ℝ) (v₀ v : SpaceTime → Space)
    (B : ℝ → ℝ) (hB : Measurable B) (hBM : AntitoneOn B (Ioi 0)) (hB₀ : ∀ y, 0 ≤ B y)
    (hParent : ∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c₀ v₀ (t,x) i ≤ B ‖x‖) :
    let δ (z : SpaceTime) := newtonFirstOrderCoefficients c v z-newtonFirstOrderCoefficients c₀ v₀ z
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let W := (ENNReal.ofReal T)^(3/4:ℝ)
    let budget (F : ℝ → ℝ) := eLpNorm F 1 μ+W*eLpNorm F 4 μ
    let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
    let Btail := ENNReal.ofReal (R*(1+(a-1)⁻¹))+
      W*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
    let χ := (Iio (2*r)).indicator (fun _ : ℝ => (1:ℝ))
    let D := B+((A+E) • χ+M • radialPowerEnvelope a R)
    budget B ≤ ENNReal.ofReal (ε/2) →
    ENNReal.ofReal A*Bpkt ≤ ENNReal.ofReal (ε/8) →
    ENNReal.ofReal E*Bpkt+ENNReal.ofReal M*Btail ≤ ENNReal.ofReal (ε/8) →
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, ‖x‖ ≤ r → ‖δ (t,x)‖ ≤ A+E) →
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, r < ‖x‖ → ‖δ (t,x)‖ ≤ M*radialPowerEnvelope a R ‖x‖) →
    Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ y, 0 ≤ D y) ∧
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ D ‖x‖) ∧
      budget D ≤ ENNReal.ofReal (3*ε/4) := by
  intro δ μ W budget Bpkt Btail χ D hBase hLead hSmall hIn hOut
  obtain ⟨hMeas,hMono,hNonneg,hCover,hBudget⟩ := preparedPacket_radialCoefficientCover
    ha hR hr (add_nonneg hA hE) hM c₀ c v₀ v B hB hBM hB₀ hParent hIn hOut
  refine ⟨hMeas,hMono,hNonneg,hCover,?_⟩
  have h : budget D ≤ budget B+ENNReal.ofReal (A+E)*Bpkt+ENNReal.ofReal M*Btail := hBudget
  rw [ENNReal.ofReal_add hA hE,add_mul,← add_assoc,add_assoc (budget B+_)] at h
  refine h.trans ((add_le_add (add_le_add hBase hLead) hSmall).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end ChaplyginBlowup.Acoustic
