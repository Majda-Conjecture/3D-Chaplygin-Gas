import ChaplyginBlowup.AcousticMollifiedStateReadout
import ChaplyginBlowup.AcousticSpatialEnergyCoercivity
import ChaplyginBlowup.AcousticWeakMixedEnergyBudget
import ChaplyginBlowup.AcousticWeakMixedRadialBudget
import ChaplyginBlowup.AcousticMixedBudgetAbsorption
import ChaplyginBlowup.AcousticMomentumEstimate
import ChaplyginBlowup.AcousticClosedSlabFluxCoefficient
import ChaplyginBlowup.AcousticSourceContinuity

/-! The finite-time spatial approximation can use the original closed
energy identity and radial inequality in the manuscript absorption. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 5000000 in
/-- The original coupled energy and radial estimates close on a compact
spatially smooth trace once its actual integrated laws are supplied.
Only the original subsonic and radial envelope constants enter. -/
theorem finite_compact_mixed_estimate_from_balances {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {T : ℝ}, 0 < T →
    ∀ {c p ψ : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ},
      Measurable c → ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, v (t,-x) = -v (t,x)) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      ∀ F W : Variables ℝ,
      let τ := timeMeasure T
      let U := Variables.ofFields p ψ
      U.Sobolev τ → F.Sobolev τ → W.Sobolev τ →
      ordinaryNorm τ F.kinetic ≠ ⊤ → sourceNorm τ W.kinetic ≠ ⊤ →
      Continuous U.p → Continuous U.q → Continuous U.potential →
      (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (fun x => ψ (t,x))) →
      (∃ S : Set Space, IsCompact S ∧ ∀ t x, x ∉ S → U.p (t,x) = 0 ∧ U.q (t,x) = 0 ∧ U.potential (t,x) = 0) →
      let E (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) (U.q (t,x)) (U.p (t,x))
      let rate (t : ℝ) := ∫ x,
        coefficientRate (c (t,x)) (deriv (fun s => c (s,x)) t) (deriv (fun s => v (s,x)) t) (U.q (t,x)) (U.p (t,x)) +
          energyWork c v U (F+W) (t,x)
      (∀ t ∈ Icc 0 T, (∫ r in 0..t, rate r) = E t-E 0) →
      (∀ R : ℝ, 0 < R →
        let M (t : ℝ) := ∫ x, radialWeight R x*(p (t,x)*dilation (fun y => ψ (t,y)) x)
        let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p (z.1,x))
          (fun x => ψ (z.1,x)) (fun x => v (z.1,x)) z.2
        bulkMass τ R c U+surfaceMass τ R c U ≤ ‖M 0‖ₑ+‖M T‖ₑ+
          ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R U (F+W) (t,x)‖ₑ) ∂volume ∂τ) →
      (⨆ t : Icc 0 T, kineticL2 p ψ t)+localEnergy τ U.size ≤ ENNReal.ofReal C*
        (kineticL2 p ψ 0+(ordinaryNorm τ F.kinetic+sourceNorm τ W.kinetic)) := by
  have hMax := h₀.trans_le h₁
  obtain ⟨k,K,hk,hK,hCo⟩ := integrated_energy_constants_of_spatial h₀ h₁ hν hsub
  let e := (cMin^2)⁻¹+3*cMax^2+1
  let a := 3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1
  let m := 4/min (cMin^3) cMax⁻¹
  let w := workConstant cMin cMax
  obtain ⟨δ,C,hδ,hC,hCombine⟩ := combine_mixed_budget_ennreal hk hK.le
    (E := e) (A := a) (W := w) (M := m) (cMax := cMax) (by dsimp [e]; positivity) (by dsimp [a]; positivity)
    (by dsimp [w,workConstant]; positivity) (by dsimp [m]; positivity) hMax.le
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T hT c p ψ v B mc hc hv hb hOdd hDt hDx hm hn hsmall F W τ U hU hF hW hFfin hWfin hp hq hψ
    hSmooth hSupp E rate hEnergy hRad
  obtain ⟨S,hS,hSupp⟩ := hSupp
  have hFin := continuous_compact_acoustic_norms_finite (T := T) (p := p) (ψ := ψ) hS hp hq hψ hSupp
  let N := ⨆ t : Icc 0 T, kineticL2 p ψ t
  let L := localEnergy τ U.size
  let I := kineticL2 p ψ 0
  let η := eLpNorm B 1 (volume.restrict (Ioi 0))
  have hTime : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hCb (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x) := by
    obtain ⟨hL,hU',hv'⟩ := hb t ht x
    exact ⟨hL,hU',hv'.trans (by simpa using mul_le_mul_of_nonneg_right hsub.le (h₀.trans_le hL).le)⟩
  have hCbτ : ∀ᵐ t ∂τ, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x) :=
    hTime.mono hCb
  have hCbμ : ∀ᵐ z ∂τ.prod volume, cMin ≤ c z ∧ c z ≤ cMax ∧ ‖v z‖ ≤ c z :=
    (Measure.quasiMeasurePreserving_fst.ae hCbτ).mono fun z hz => hz z.2
  have hDtime := (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hDt
  have hS' : ∀ t ∈ Icc 0 T,
      Continuous (fun x => p (t,x)) ∧ HasCompactSupport (fun x => p (t,x)) ∧
        ContDiff ℝ ∞ (fun x => ψ (t,x)) ∧ HasCompactSupport (fun x => ψ (t,x)) := by
    intro t ht
    have hP' : tsupport (fun x => p (t,x)) ⊆ S :=
      closure_minimal (fun x hx => by_contra fun hx' => hx (hSupp t x hx').1) hS.isClosed
    have hΨ' : tsupport (fun x => ψ (t,x)) ⊆ S :=
      closure_minimal (fun x hx => by_contra fun hx' => hx (hSupp t x hx').2.2) hS.isClosed
    exact ⟨hp.comp (continuous_const.prodMk continuous_id),
      hS.of_isClosed_subset (isClosed_tsupport _) hP',hSmooth t ht,
      hS.of_isClosed_subset (isClosed_tsupport _) hΨ'⟩
  let density (z : SpaceTime) := energy (c z) (v z) (U.q z) (U.p z)
  have hC₀ (z : SpaceTime) (hz : z ∈ Icc 0 T ×ˢ (univ : Set Space)) : c z ≠ 0 :=
    (h₀.trans_le (hCb z.1 hz.1 z.2).1).ne'
  have hDensity : ContinuousOn density (Icc 0 T ×ˢ (univ : Set Space)) := by
    unfold density energy
    exact continuousOn_const.mul
      ((((hc.continuousOn.inv₀ hC₀).mul (hq.continuousOn.norm.pow 2)).add
        ((hc.continuousOn.pow 3).mul (hp.continuousOn.pow 2))).sub
        ((continuousOn_const.mul hp.continuousOn).mul (hv.continuousOn.inner hq.continuousOn)))
  have hI (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fun x => density (t,x)) volume :=
    integrable_restrict_time_of_continuousOn_common_support hS hDensity
      (fun t _ x hx => by
        obtain ⟨hp₀,hq₀,_⟩ := hSupp t x hx
        simp [density,energy,hp₀,hq₀]) ht
  have hCo' (t : ℝ) (ht : t ∈ Icc 0 T) :=
    hCo (c := c) (v := v) (p := p) (ψ := ψ) t (hb t ht) (hI t ht)
  have hN : ENNReal.ofReal k*N^2 ≤ ⨆ t : Icc 0 T, ENNReal.ofReal (E t) := by
    dsimp only [N]
    rw [supremum_square,ENNReal.mul_iSup]
    exact iSup_mono (fun t => (hCo' t t.property).1)
  have hEnergy' (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ r in 0..t, ∫ x, coefficientRate (c (r,x)) (timePartial c (r,x))
        (fderiv ℝ v (r,x) (1,0)) (U.q (r,x)) (U.p (r,x)) + energyWork c v U (F+W) (r,x)) = E t-E 0 := by
    rw [← hEnergy t ht,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    have hRestrict : (volume : Measure ℝ).restrict (Ioc 0 t) ≤ τ :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
    filter_upwards [(closedSlab_timeSlice_deriv_ae_eq_fderiv hc).filter_mono (ae_mono hRestrict),
      (closedSlab_timeSlice_deriv_ae_eq_fderiv hv).filter_mono (ae_mono hRestrict)] with r hcr hvr
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change _ = coefficientRate (c (r,x)) (deriv (fun s => c (s,x)) r) (deriv (fun s => v (s,x)) r) _ _ + _
      rw [hcr x,hvr x]
      rfl
  have hInc := acoustic_energy_increment_of_mixed_sources h₀ U F W hU hF hW hCbμ
    (hDtime.mono fun z h => h z.2) hm hn (coefficientRate_aestronglyMeasurable_closedSlab hT hc hv hU)
    (energyWork_aestronglyMeasurable_closedSlab hc.continuousOn hv.continuousOn hU (hF.add hW)) hEnergy'
  have hPk : peakNorm τ U.kinetic ≤ N := by
    refine essSup_le_of_ae_le _ ?_
    exact hTime.mono fun t ht => le_iSup (fun r : Icc 0 T => kineticL2 p ψ r) ⟨t,ht⟩
  have hInitial := (hCo' 0 ⟨le_rfl,hT.le⟩).2
  have hN' : ENNReal.ofReal k*N^2 ≤ ENNReal.ofReal K*I^2+
      (ENNReal.ofReal e*(2*η*L^2)+9*ENNReal.ofReal w*(N*ordinaryNorm τ F.kinetic+L*sourceNorm τ W.kinetic)) := by
    have hWork : 9*ENNReal.ofReal w*(peakNorm τ U.kinetic*ordinaryNorm τ F.kinetic+
          L*sourceNorm τ W.kinetic) ≤
        9*ENNReal.ofReal w*(N*ordinaryNorm τ F.kinetic+L*sourceNorm τ W.kinetic) :=
      mul_le_mul_right (add_le_add_left (mul_le_mul_left hPk _) _) _
    exact hN.trans (hInc.trans (add_le_add hInitial (add_le_add_right hWork _)))
  have hSpace : ∀ᵐ t ∂τ,
      Differentiable ℝ (fun x => c (t,x)) ∧ Differentiable ℝ (fun x => v (t,x)) ∧
      (∀ x, v (t,-x) = -v (t,x)) ∧ ∀ x : Space,
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖ := by
    filter_upwards [hTime,hOdd,hDx] with t ht ho hd
    exact ⟨((closedSlab_spatialDerivative_continuousOn hT hc).1 t ht).differentiable (by simp),
      ((closedSlab_spatialDerivative_continuousOn hT hv).1 t ht).differentiable (by simp),ho,hd⟩
  have hRad' : positiveMass τ c U ≤ 6*N^2+
      (ENNReal.ofReal a*(2*η*L^2)+9*ENNReal.ofReal w*(N*ordinaryNorm τ F.kinetic+L*sourceNorm τ W.kinetic)) := by
    apply iSup_le
    intro R
    exact acoustic_positive_costs_of_mixed_sources hT.le R.property h₀ F W hU hF hW hS' hCbτ hSpace hm hn
      (hRad R R.property)
  have hGeom := localEnergy_sq_le_window 0 T h₀ h₁ c U
    (fun t ht x => ⟨(hb t ht x).1,(hb t ht x).2.1⟩) mc hp.measurable hq.measurable hψ.measurable
  have hτ : τ = (volume : Measure ℝ).restrict (Icc 0 T) := restrict_Ioc_eq_restrict_Icc
  rw [← hτ] at hGeom
  have hL' := hGeom.trans (mul_le_mul_right hRad' _)
  have hIfin : I ≠ ⊤ := ne_top_of_le_ne_top hFin.1
    (le_iSup (fun r : Icc 0 T => kineticL2 p ψ r) ⟨0,le_rfl,hT.le⟩)
  exact hCombine hFin.1 hFin.2 hIfin hFfin hWfin hsmall hN' hL'

end ChaplyginBlowup.Acoustic
