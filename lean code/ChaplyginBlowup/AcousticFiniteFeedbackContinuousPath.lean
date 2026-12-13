import ChaplyginBlowup.AcousticFiniteProjectedFeedbackIdentity

/-! The actual order-zero feedback is a continuous bounded operator
path, using only finitely many spatial derivatives of the background. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10000000 in
theorem weightedSymmetricAcousticFeedback_continuousOn_of_finiteTrace
    {T a R : ℝ} (hR : 0 < R) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hC : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo 3 (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (c (t,x)-1,v (t,x)))
    (hK : ∀ t, MemLp (fun x => weightedSymmetricAcousticFeedback a R c v (t,x)) ∞ (volume : Measure Space)) :
    ContinuousOn (fun t => spatialCoefficientL2 (hK t)) (Icc 0 T) := by
  let I := Icc (0:ℝ) T
  let W (t : I) (x : Space) := acousticWeightFeedback a R c v (t,x)
  obtain ⟨hW,hWords⟩ := acousticWeightFeedback_continuousBoundedSpatialDerivatives
    (a := a) hR 1 hc hv G hG hG₀
  obtain ⟨V,hRepV,_⟩ := exists_finite_spatialMultiplierTrace W hW hWords
  let g (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hg (t : I) : ContDiff ℝ ∞ (g t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hgJ : HasContinuousBoundedSpatialDerivativesTo 1 g :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G g hg hG hG₀
  have hvJ : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => v (t,x)) :=
    hgJ.map (WithLp.sndL 2 ℝ ℝ Space) hg
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  let A := pressureSkewMap.comp (ContinuousLinearMap.id ℝ _-adj.toContinuousLinearEquiv.toContinuousLinearMap)
  let J (t : I) (x : Space) := A (fderiv ℝ (fun y => v (t,y)) x)
  have hDiff (t : I) : ContDiff ℝ ∞ (fderiv ℝ (fun x => v (t,x))) := (hv t).fderiv_right (by simp)
  have hJ : HasContinuousBoundedSpatialDerivativesTo 0 J := (hvJ.fderiv hv).map A hDiff
  obtain ⟨M,hRepM,_⟩ := exists_finite_spatialMultiplierTrace J
    (fun t => A.contDiff.comp (hDiff t)) hJ
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply ((V []).continuous.add (M []).continuous).congr
  intro t
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [spatialCoefficientL2_ae (hK t) u,Lp.coeFn_add (V [] t u) (M [] t u),
    hRepV [] (by simp) t u,hRepM [] le_rfl t u] with x h₁ h₂ h₃ h₄
  symm
  change spatialCoefficientL2 (hK t) u x = (V [] t u+M [] t u) x
  rw [h₁,h₂,Pi.add_apply,h₃,h₄]
  exact congrArg (fun K : AcousticFibre →L[ℝ] AcousticFibre => K (u x))
    (rawSymmetricAcousticFeedback_eq_weighted a R c v (t,x) (hC t x)).symm

end ChaplyginBlowup.Acoustic
