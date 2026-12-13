import ChaplyginBlowup.AcousticFiniteSlabSolution
import ChaplyginBlowup.SymmetricSlabTraceTimeGraph

/-! Read the actual pressure gradient and time equation of the same finite acoustic solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 1100000 in
theorem acousticVectorL2_timeLp_acousticProjectedSource {d : ℝ}
    (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2) (G : TimeL2 d EnergySpace) :
    acousticVectorL2.compLpL 2 (timeMeasure d) (acousticProjectedSource Q G) =
      Q (acousticVectorL2.compLpL 2 (timeMeasure d) G) := by
  apply Lp.ext
  filter_upwards [acousticProjectedSource_ae Q G,
    acousticVectorL2.coeFn_compLpL (acousticProjectedSource Q G)] with t ht hv
  change (acousticVectorL2.compLpL 2 (timeMeasure d) (acousticProjectedSource Q G)) t =
    acousticVectorL2 (acousticProjectedSource Q G t) at hv
  exact hv.trans ((congrArg acousticVectorL2 ht).trans (acousticVectorL2_insert _ _))

set_option maxHeartbeats 1100000 in
theorem IsFiniteSymmetricAcousticFeedback.exists_projectedPressure_source
    {d a R b : ℝ} {hd : 0 < d} {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {Y : List Space → Trace d EnergySpace} {F₀ F₁ : List Space → TimeL2 d EnergySpace}
    {Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2}
    (hFeedback : IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F₁)
    (G : TimeL2 d EnergySpace) (hExternal : F₀ [] = acousticProjectedSource Q G) :
    ∃ J : List Space → TimeL2 d EnergySpace,
      (∀ᵐ t ∂timeMeasure d, ∀ᵐ y ∂(volume : Measure Space),
        J [] t y = rawSymmetricAcousticFeedback a R c v (b+t,y) (traceToLp hd.le (Y []) t y)) ∧
      acousticVectorL2.compLpL 2 (timeMeasure d) ((F₀+F₁) []) =
        Q (acousticVectorL2.compLpL 2 (timeMeasure d) (G+J [])) := by
  refine hFeedback.2.imp fun J hJ => ⟨hJ.1,?_⟩
  let M := acousticVectorL2.compLpL 2 (timeMeasure d)
  let B := acousticProjectedSource Q
  have hSum : F₀ []+F₁ [] = B (G+J []) :=
    (congrArg₂ (· + ·) hExternal hJ.2).trans (B.map_add G (J [])).symm
  change M (F₀ []+F₁ []) = Q (M (G+J []))
  exact (congrArg M hSum).trans (acousticVectorL2_timeLp_acousticProjectedSource Q (G+J []))

set_option maxHeartbeats 1200000 in
theorem FiniteAcousticSlabSolution.exists_projectedPressure
    {T a R b d : ℝ} {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace} {x : EnergySpace}
    {hb : 0 ≤ b} {hd : 0 < d} {hbd : b+d ≤ T} (X : FiniteAcousticSlabSolution S m a R c v E x hb hd hbd) :
    ∃ J : List Space → TimeL2 d EnergySpace,
      (∀ᵐ t ∂timeMeasure d, ∀ᵐ y ∂(volume : Measure Space),
        J [] t y = rawSymmetricAcousticFeedback a R c v (b+t,y)
          (traceToLp hd.le (X.spatialTrace []) t y)) ∧
      let P (l : List Space) := acousticVectorL2.compLpL 2 (timeMeasure d) ((X.external+X.feedback) l)
      HasTimeL2SpatialWeakDerivativesTo m P ∧
      P [] = X.projection (acousticVectorL2.compLpL 2 (timeMeasure d) (X.rawExternal []+J [])) ∧
      (∀ᵐ t ∂timeMeasure d, P [] t ∈ gradientSpace (volume : Measure Space)) := by
  have hFeedback : IsFiniteSymmetricAcousticFeedback hd m a R b c v X.projection
      X.spatialTrace X.feedback := X.feedback_actual
  obtain ⟨J,hJ,hEq⟩ := hFeedback.exists_projectedPressure_source (X.rawExternal []) X.external_projected
  refine ⟨J,hJ,?_,hEq,?_⟩
  · exact (X.external_derivatives.add hFeedback.1).map acousticVectorL2
      (fun _ _ _ h => IsSpatialWeakDerivative.compLpL h (WithLp.sndL 2 ℝ ℝ Space))
  · change ∀ᵐ t ∂timeMeasure d, (acousticVectorL2.compLpL 2 (timeMeasure d)
      ((X.external+X.feedback) [])) t ∈ gradientSpace (volume : Measure Space)
    rw [hEq]
    exact (X.massEquation (acousticVectorL2.compLpL 2 (timeMeasure d) (X.rawExternal []+J []))).mono
      (fun _ h => h.1)

theorem FiniteAcousticSlabSolution.projectedPressure_derivatives
    {T a R b d : ℝ} {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace} {x : EnergySpace}
    {hb : 0 ≤ b} {hd : 0 < d} {hbd : b+d ≤ T} (X : FiniteAcousticSlabSolution S m a R c v E x hb hd hbd) :
    HasTimeL2SpatialWeakDerivativesTo m (fun l =>
      acousticVectorL2.compLpL 2 (timeMeasure d) ((X.external+X.feedback) l)) :=
  (X.external_derivatives.add X.feedback_actual.1).map acousticVectorL2
    (fun _ _ _ h => IsSpatialWeakDerivative.compLpL h (WithLp.sndL 2 ℝ ℝ Space))

theorem FiniteAcousticSlabSolution.projectedPressure_mem_gradientSpace
    {T a R b d : ℝ} {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace} {x : EnergySpace}
    {hb : 0 ≤ b} {hd : 0 < d} {hbd : b+d ≤ T} (X : FiniteAcousticSlabSolution S m a R c v E x hb hd hbd) :
    ∀ᵐ t ∂timeMeasure d, (acousticVectorL2.compLpL 2 (timeMeasure d) ((X.external+X.feedback) [])) t ∈
      gradientSpace (volume : Measure Space) :=
  (FiniteAcousticSlabSolution.exists_projectedPressure X).elim (fun _ h => h.2.2.2)

theorem FiniteAcousticSlabSolution.exists_timeGraph
    {T a R b d : ℝ} {m : ℕ} (hm : 0 < m) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace} {x : EnergySpace}
    {hb : 0 ≤ b} {hd : 0 < d} {hbd : b+d ≤ T} (X : FiniteAcousticSlabSolution S m a R c v E x hb hd hbd) :
    ∃ w : H1 (E := EnergySpace) d, trace hd w = X.spatialTrace [] ∧
      (∀ᵐ t ∂timeMeasure d, (w : Graph d EnergySpace).snd t =
        (∑ i, S.principalOperator (b+t) i (traceToLp hd.le (X.spatialTrace [axis i]) t)) +
        S.lower (b+t) (traceToLp hd.le (X.spatialTrace []) t)+(X.external+X.feedback) [] t) :=
  SymmetricSlabCoefficients.exists_H1_of_weakEvolution_traceDerivatives hd (S.onTimeSubinterval hb hbd)
    (X.spatialTrace []) (fun i => X.spatialTrace [axis i])
    (fun t i => X.spatialDerivatives t [] (axis i) hm) ((X.external+X.feedback) []) X.evolution

end ChaplyginBlowup.Acoustic
