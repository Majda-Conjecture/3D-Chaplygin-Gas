import ChaplyginBlowup.AcousticFiniteProjectedFeedback
import ChaplyginBlowup.AcousticSymmetricForceIdentification

/-! Compare the two realizations of the same mass projection, and read the
finite feedback as a time-dependent bounded operator at energy order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational

/-- The finite raw source agrees with the physical weighted symmetric
feedback used at energy order. -/
theorem rawSymmetricAcousticFeedback_eq_weighted (a R : ℝ)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) (hc : c z ≠ 0) :
    rawSymmetricAcousticFeedback a R c v z = weightedSymmetricAcousticFeedback a R c v z := by
  ext w
  let p := (c z)⁻¹^2*w.fst
  have hp : c z^2*p = w.fst := by
    dsimp only [p]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]
  have hw : energyPairMap (c z^2*p,w.snd) = w := by
    rw [hp]
    exact WithLp.toLp_ofLp 2 w
  have hWeighted := weightedSymmetricAcousticFeedback_apply a R c v z p w.snd
  rw [hw] at hWeighted
  rw [rawSymmetricAcousticFeedback_apply a R c v z hc, hWeighted]
  apply congrArg energyPairMap
  apply Prod.ext
  · simp only [conjugatingScalarSource, p]
    field_simp [hc]
  · rfl

set_option maxHeartbeats 7200000 in
/-- The time (L^2) projection and the continuous slice projection solve
the same weighted variational equation for every source. -/
theorem IsTimeMassGradientProjection.acousticProjectedSource_eq_multiplier
    {T κ : ℝ} (hκ : 0 < κ) {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2}
    (hQ : IsTimeMassGradientProjection ρ hρ Q)
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
    (hρ₀ : ∀ t, 0 < ρ t 0)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ 1/2)
    (hPath : ContinuousOn (fun t => densityCoefficient (ρ t) (hρ t).1.aemeasurable (hSmall t))
      (Icc 0 T)) (F : TimeL2 T EnergySpace) :
    let _L := fun t => massProjectedAcousticForce (densityCoefficient (ρ t) (hρ t).1.aemeasurable (hSmall t))
    let hL := massProjectedAcousticForce_continuous.comp_continuousOn hPath
    acousticProjectedSource Q F = boundedL2Multiplier (memLp_top_of_timeContinuousOn hL) F := by
  intro L hL
  let A (t : ℝ) := densityCoefficient (ρ t) (hρ t).1.aemeasurable (hSmall t)
  let τ := timeMeasure T
  let p := acousticScalarL2.compLpL 2 τ F
  let q := acousticVectorL2.compLpL 2 τ F
  let s := acousticScalarInsert.compLpL 2 τ p
  let r := acousticVectorInsert.compLpL 2 τ (Q q)
  have hP : ∀ᵐ t ∂τ, Q q t = normalizedProjection (A t) (q t) := by
    filter_upwards [hQ q,hPos] with t ht hPos'
    let g : gradientSpace (volume : Measure Space) :=
      ⟨normalizedProjection (A t) (q t),normalized_mem (A t) (q t)⟩
    have hNorm := (solves_iff_physical (hρ₀ t) (hρ t).1.aemeasurable (hSmall t)
      (q t) (potentialOf g,g.val)).1 (normalized_solves (potentialOf_mem g))
    obtain ⟨_,_,_,_,_,hUnique⟩ := exists_unweightedMassGradientEquation (hρ t) hκ hPos' (q t)
    exact (hUnique _ ht.1 ht.2).trans (hUnique _ g.property (hNorm.densityProjectedEquation (hρ t))).symm
  change s+r = _
  apply Lp.ext
  filter_upwards [Lp.coeFn_add s r,acousticScalarInsert.coeFn_compLpL p,
    acousticVectorInsert.coeFn_compLpL (Q q),acousticScalarL2.coeFn_compLpL F,
    acousticVectorL2.coeFn_compLpL F,hP,
    boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hL) F]
      with t h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change (s+r) t = s t+r t at h₁
  change s t = acousticScalarInsert (p t) at h₂
  change r t = acousticVectorInsert (Q q t) at h₃
  change p t = acousticScalarL2 (F t) at h₄
  change q t = acousticVectorL2 (F t) at h₅
  rw [h₁,h₂,h₃,h₆,h₄,h₅,h₇]
  rfl

set_option maxHeartbeats 8500000 in
/-- At energy order the actual finite feedback is the same projected
bounded multiplication used in the original weak equation. -/
theorem IsFiniteSymmetricAcousticFeedback.eq_multiplier_on_fullSlab
    {T a R : ℝ} {hT : 0 < T} {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2}
    {Y : List Space → Trace T EnergySpace} {F : List Space → TimeL2 T EnergySpace}
    (hF : IsFiniteSymmetricAcousticFeedback hT m a R 0 c v Q Y F)
    (hc : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (hK : ∀ t, MemLp (fun x => weightedSymmetricAcousticFeedback a R c v (t,x)) ∞ (volume : Measure Space))
    (hKc : ContinuousOn (fun t => spatialCoefficientL2 (hK t)) (Icc 0 T))
    (L : ℝ → EnergySpace →L[ℝ] EnergySpace) (hL : ContinuousOn L (Icc 0 T))
    (hProjection : ∀ f, acousticProjectedSource Q f =
      boundedL2Multiplier (memLp_top_of_timeContinuousOn hL) f) :
    let _H := fun t => (L t).comp (spatialCoefficientL2 (hK t))
    let hH := hL.clm_comp hKc
    F [] = boundedL2Multiplier (memLp_top_of_timeContinuousOn hH) (traceToLp hT.le (Y [])) := by
  intro H hH
  let τ := timeMeasure T
  let u := traceToLp hT.le (Y [])
  let K (t : ℝ) := spatialCoefficientL2 (hK t)
  obtain ⟨raw,hRaw,hF₀⟩ := hF.2
  have hKRaw : ∀ᵐ t ∂τ, raw [] t = K t (u t) := by
    filter_upwards [hRaw,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t ht htI
    apply Lp.ext
    filter_upwards [ht,spatialCoefficientL2_ae (hK t) (u t)] with x hx hMult
    rw [show (K t (u t)) x = _ from hMult]
    simpa only [zero_add,rawSymmetricAcousticFeedback_eq_weighted a R c v (t,x)
      (hc t (Ioc_subset_Icc_self htI) x)] using hx
  rw [hF₀,hProjection]
  apply Lp.ext
  filter_upwards [hKRaw,boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hL) (raw []),
    boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hH) u] with t ht h₁ h₂
  change boundedL2Multiplier (memLp_top_of_timeContinuousOn hL) (raw []) t = L t (raw [] t) at h₁
  change boundedL2Multiplier (memLp_top_of_timeContinuousOn hH) u t = H t (u t) at h₂
  rw [h₁,h₂,ht]
  rfl

end ChaplyginBlowup.Acoustic
