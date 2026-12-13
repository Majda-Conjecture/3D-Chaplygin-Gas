import ChaplyginBlowup.AcousticFiniteSlabSolution
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.SymmetricSlabWeakEvolutionAppend
import ChaplyginBlowup.TimeFiniteSpatialTraceAppend
import ChaplyginBlowup.TimeL2SpatialJetsAppend

/-! Concatenate actual finite acoustic solutions with the same original
source and the mass projection of the concatenated trajectory. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14500000 in
/-- Join two already constructed acoustic responses, preserving their
fields and identifying each projected source by the actual mass equation. -/
theorem FiniteAcousticSlabSolution.exists_append
    {T a R p b d cMin cMax : ℝ} {m : ℕ} (hm : 0 < m)
    {S : SymmetricSlabCoefficients T AcousticFibre} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {E : List Space → TimeL2 T EnergySpace} {x : EnergySpace}
    (hp : 0 ≤ p) (hb : 0 < b) (hd : 0 < d) (hpb : p+b ≤ T) (hpbd : (p+b)+d ≤ T)
    (hMin : 0 < cMin) (hMax : 0 < cMax)
    (hLower : ∀ (t : Icc (0:ℝ) T) y, cMin ≤ c (t,y))
    (hUpper : ∀ (t : Icc (0:ℝ) T) y, c (t,y) ≤ cMax)
    (X : FiniteAcousticSlabSolution S m a R c v E x hp hb hpb)
    (Y : FiniteAcousticSlabSolution S m a R c v E (X.spatialTrace [] (rightEndpoint hb.le))
      (add_nonneg hp hb.le) hd hpbd)
    (hρ : ∀ s, MemLp (acousticSlabDensity c p (b+d) (add_nonneg hb.le hd.le) s)
      ∞ (volume : Measure Space))
    (Q : TimeL2 (b+d) SpatialL2 →L[ℝ] TimeL2 (b+d) SpatialL2)
    (hQ : IsTimeMassGradientProjection (acousticSlabDensity c p (b+d) (add_nonneg hb.le hd.le)) hρ Q) :
    Nonempty (FiniteAcousticSlabSolution S m a R c v E x hp (add_pos hb hd)
      (add_assoc p b d ▸ hpbd)) := by
  let hD := (add_pos hb hd).le
  have hEndL : 0+b ≤ b+d := by rw [zero_add]; exact le_add_of_nonneg_right hd.le
  let jL := slabTimeEmbedding (a := 0) le_rfl hEndL
  let jR := slabTimeEmbedding hb.le (show b+d ≤ b+d from le_rfl)
  have hNL : ([] : List Space).length ≤ m := Nat.zero_le m
  have hMeet (l : List Space) (hl : l.length ≤ m) :
      X.spatialTrace l (rightEndpoint hb.le) = Y.spatialTrace l (leftEndpoint hd.le) :=
    (X.spatialDerivatives (rightEndpoint hb.le)).eq_of_base
      (Y.spatialDerivatives (leftEndpoint hd.le)) Y.initial.symm l hl hl
  obtain ⟨Z,hZ,hZL,hZR⟩ := exists_spatialWeakTraceJets_append_of_order hb.le hd.le
    X.spatialTrace Y.spatialTrace X.spatialDerivatives Y.spatialDerivatives hMeet
  have hZinit : Z [] (leftEndpoint hD) = x := by
    have hj : jL (leftEndpoint hb.le) = leftEndpoint hD := Subtype.ext (zero_add 0)
    have h := hZL [] hNL (leftEndpoint hb.le)
    change Z [] (jL (leftEndpoint hb.le)) = _ at h
    exact (hj ▸ h).trans X.initial
  obtain ⟨G,hG,hGL,hGR⟩ := exists_timeL2_spatialJets_append hb.le hd.le X.rawExternal Y.rawExternal
    X.rawExternal_derivatives Y.rawExternal_derivatives
  have hGRep (l : List Space) : (G l : ℝ → EnergySpace) =ᵐ[timeMeasure (b+d)] fun s => E l (p+s) := by
    apply (ae_timeMeasure_append_iff hb.le hd.le).mpr
    exact ⟨(hGL l).trans (X.rawExternal_restriction l),
      (hGR l).trans (by simpa only [add_assoc] using Y.rawExternal_restriction l)⟩
  obtain ⟨A,hA,hAL,hAR⟩ := exists_timeL2_spatialJets_append hb.le hd.le X.external Y.external
    X.external_derivatives Y.external_derivatives
  obtain ⟨hBX,JX,hJX,hFX⟩ := X.feedback_actual
  obtain ⟨hBY,JY,hJY,hFY⟩ := Y.feedback_actual
  obtain ⟨B,hB,hBL,hBR⟩ := exists_timeL2_spatialJets_append hb.le hd.le X.feedback Y.feedback hBX hBY
  choose J hJL hJR using fun l => exists_timeL2_append hb.le hd.le (JX l) (JY l)
  have hPosL := acousticSlabDensity_inv_upper_le hp hb.le hpb hMin c hLower hUpper
  have hPosR := acousticSlabDensity_inv_upper_le (add_nonneg hp hb.le) hd.le hpbd hMin c hLower hUpper
  have hA₀ : A [] = acousticProjectedSource Q (G []) := acousticProjectedSource_eq_of_append hb.le hd.le
    (inv_pos.mpr hMax) c X.massEquation Y.massEquation hQ hPosL hPosR
    (X.rawExternal []) (Y.rawExternal []) (G []) (A []) (hGL []) (hGR [])
    (by rw [← X.external_projected]; exact hAL []) (by rw [← Y.external_projected]; exact hAR [])
  have hB₀ : B [] = acousticProjectedSource Q (J []) := acousticProjectedSource_eq_of_append hb.le hd.le
    (inv_pos.mpr hMax) c X.massEquation Y.massEquation hQ hPosL hPosR
    (JX []) (JY []) (J []) (B []) (hJL []) (hJR [])
    (by rw [← hFX]; exact hBL []) (by rw [← hFY]; exact hBR [])
  let z := traceToLp hD (Z [])
  let zL := traceToLp hb.le (X.spatialTrace [])
  let zR := traceToLp hd.le (Y.spatialTrace [])
  have hzL : (z : ℝ → EnergySpace) =ᵐ[timeMeasure b] (zL : ℝ → EnergySpace) := by
    have hEq : (Z []).comp jL = X.spatialTrace [] := ContinuousMap.ext (hZL [] hNL)
    have he := traceToLp_comp_slabTimeEmbedding_ae hD (b := 0) le_rfl hb.le hEndL (Z [])
    change (traceToLp hb.le ((Z []).comp jL) : ℝ → EnergySpace) =ᵐ[timeMeasure b] fun s => z (0+s) at he
    rw [hEq] at he
    simpa only [zero_add] using he.symm
  have hzR : (fun s : ℝ => z (b+s)) =ᵐ[timeMeasure d] (zR : ℝ → EnergySpace) := by
    have hEq : (Z []).comp jR = Y.spatialTrace [] := ContinuousMap.ext (hZR [] hNL)
    have he := traceToLp_comp_slabTimeEmbedding_ae hD hb.le hd.le le_rfl (Z [])
    change (traceToLp hd.le ((Z []).comp jR) : ℝ → EnergySpace) =ᵐ[timeMeasure d] fun s => z (b+s) at he
    rw [hEq] at he
    exact he.symm
  have hJActual : ∀ᵐ s ∂timeMeasure (b+d), ∀ᵐ y ∂(volume : Measure Space),
      J [] s y = rawSymmetricAcousticFeedback a R c v (p+s,y) (z s y) := by
    apply (ae_timeMeasure_append_iff hb.le hd.le).mpr
    constructor
    · filter_upwards [hJL [],hJX,hzL] with s hJ hx hz
      change J [] s = JX [] s at hJ
      change z s = zL s at hz
      rw [hJ,hz]
      exact hx
    · filter_upwards [hJR [],hJY,hzR] with s hJ hy hz
      change J [] (b+s) = JY [] s at hJ
      change z (b+s) = zR s at hz
      rw [hJ,hz,← add_assoc]
      exact hy
  let F := A []+B []
  let FL := (X.external+X.feedback) []
  let FR := (Y.external+Y.feedback) []
  have hFₗ : (F : ℝ → EnergySpace) =ᵐ[timeMeasure b] (FL : ℝ → EnergySpace) := by
    have hLe : timeMeasure b ≤ timeMeasure (b+d) := by
      rw [timeMeasure_append hb.le hd.le]
      exact Measure.le_add_right le_rfl
    filter_upwards [ae_mono hLe (Lp.coeFn_add (A []) (B [])),
      Lp.coeFn_add (X.external []) (X.feedback []),hAL [],hBL []] with t hF hX ha hb'
    change F t = A [] t+B [] t at hF
    change FL t = X.external [] t+X.feedback [] t at hX
    rw [hF,hX,ha,hb']
  have hFᵣ : (fun s : ℝ => F (b+s)) =ᵐ[timeMeasure d] (FR : ℝ → EnergySpace) := by
    have hFA := ae_timeMeasure_add_of_ae hb.le (show b+d ≤ b+d from le_rfl) (Lp.coeFn_add (A []) (B []))
    filter_upwards [hFA,Lp.coeFn_add (Y.external []) (Y.feedback []),hAR [],hBR []] with s hF hY ha hb'
    change F (b+s) = A [] (b+s)+B [] (b+s) at hF
    change FR s = Y.external [] s+Y.feedback [] s at hY
    rw [hF,hY,ha,hb']
  let WL (y : EnergySpace) := (S.onTimeSubinterval hp hpb).IsWeakEvolution ⊤ y FL zL
  let WR (y : EnergySpace) := (S.onTimeSubinterval (add_nonneg hp hb.le) hpbd).IsWeakEvolution ⊤ y FR zR
  have hXL : WL (X.spatialTrace [] (leftEndpoint hb.le)) := (congrArg WL X.initial.symm).mp X.evolution
  have hYR : WR (Y.spatialTrace [] (leftEndpoint hd.le)) := (congrArg WR Y.initial.symm).mp Y.evolution
  have hWeak := SymmetricSlabCoefficients.IsWeakEvolution.append S hp hb hd hpb hpbd hm
    X.spatialTrace Y.spatialTrace X.spatialDerivatives Y.spatialDerivatives FL FR F
    hFₗ hFᵣ hXL hYR Z hZ hZL hZR
  let W (y : EnergySpace) := (S.onTimeSubinterval hp (add_assoc p b d ▸ hpbd)).IsWeakEvolution ⊤ y F z
  have hWeak' : W x := (congrArg W X.initial).mp hWeak
  exact ⟨⟨hρ,Q,hQ,G,hG,hGRep,Z,hZ,hZinit,A,hA,hA₀,B,⟨hB,J,hJActual,hB₀⟩,hWeak'⟩⟩

end ChaplyginBlowup.Acoustic
