import ChaplyginBlowup.AcousticFiniteProjectedSource
import ChaplyginBlowup.AcousticMassProjectionSubinterval
import ChaplyginBlowup.TimeTraceOnSubinterval

/-! Restrict the original scalar source and projected pressure source
together to the same time subinterval. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 3000000 in
theorem acousticProjectedSource_ae {T : ℝ}
    (Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2) (F : TimeL2 T EnergySpace) :
    ∀ᵐ t ∂timeMeasure T, acousticProjectedSource Q F t =
      acousticScalarInsert (acousticScalarL2 (F t)) +
      acousticVectorInsert (Q (acousticVectorL2.compLpL 2 (timeMeasure T) F) t) := by
  let τ := timeMeasure T
  let F₀ := acousticScalarL2.compLpL 2 τ F
  let F₁ := Q (acousticVectorL2.compLpL 2 τ F)
  let A := acousticScalarInsert.compLpL 2 τ F₀
  let B := acousticVectorInsert.compLpL 2 τ F₁
  filter_upwards [Lp.coeFn_add A B,acousticScalarL2.coeFn_compLpL (μ := τ) F,
    acousticScalarInsert.coeFn_compLpL (μ := τ) F₀,acousticVectorInsert.coeFn_compLpL (μ := τ) F₁]
    with t hSum h₀ hA hB
  change (A+B) t = A t+B t at hSum
  change (A+B) t = _
  change F₀ t = acousticScalarL2 (F t) at h₀
  change A t = acousticScalarInsert (F₀ t) at hA
  change B t = acousticVectorInsert (F₁ t) at hB
  rw [hSum,hA,hB,h₀]

set_option maxHeartbeats 3900000 in
theorem IsTimeMassGradientProjection.acousticProjectedSource_ae_onSubinterval
    {T b d κ : ℝ} (hb : 0 ≤ b) (hbd : b+d ≤ T) (hκ : 0 < κ)
    {ρ ρₛ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {hρₛ : ∀ s, MemLp (ρₛ s) ∞ (volume : Measure Space)}
    {Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2}
    {Qₛ : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2}
    (hQ : IsTimeMassGradientProjection ρ hρ Q)
    (hQₛ : IsTimeMassGradientProjection ρₛ hρₛ Qₛ)
    (hPositive : ∀ᵐ s ∂timeMeasure d, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρₛ s x)
    (hWeight : ∀ᵐ s ∂timeMeasure d, ρₛ s = ρ (b+s))
    (F : TimeL2 T EnergySpace) (Fₛ : TimeL2 d EnergySpace)
    (hF : (Fₛ : ℝ → EnergySpace) =ᵐ[timeMeasure d] fun s => F (b+s)) :
    (acousticProjectedSource Qₛ Fₛ : ℝ → EnergySpace) =ᵐ[timeMeasure d]
      fun s => acousticProjectedSource Q F (b+s) := by
  let B := acousticVectorL2
  let f := B.compLpL 2 (timeMeasure T) F
  let fₛ := B.compLpL 2 (timeMeasure d) Fₛ
  have hVec : (fₛ : ℝ → SpatialL2) =ᵐ[timeMeasure d] fun s => f (b+s) := by
    filter_upwards [B.coeFn_compLpL (μ := timeMeasure d) Fₛ,
      ae_timeMeasure_add_of_ae (d := d) hb hbd (B.coeFn_compLpL (μ := timeMeasure T) F),hF]
      with s h₁ h₂ hs
    change fₛ s = B (Fₛ s) at h₁
    change f (b+s) = B (F (b+s)) at h₂
    exact h₁.trans ((congrArg B hs).trans h₂.symm)
  have hP := hQ.ae_onSubinterval hb hbd hκ hQₛ hPositive hWeight f fₛ hVec
  filter_upwards [acousticProjectedSource_ae Qₛ Fₛ,
    ae_timeMeasure_add_of_ae (d := d) hb hbd (acousticProjectedSource_ae Q F),hF,hP]
    with s h₁ h₂ hs hp
  change Qₛ fₛ s = Q f (b+s) at hp
  exact h₁.trans ((congrArg₂ (· + ·)
    (congrArg (acousticScalarInsert ∘ acousticScalarL2) hs) (congrArg acousticVectorInsert hp)).trans h₂.symm)

end ChaplyginBlowup.Acoustic
