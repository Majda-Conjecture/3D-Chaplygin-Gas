import ChaplyginBlowup.MassProjectionSoundSlab
import ChaplyginBlowup.JacobiCorrectedMaterialEquation

/-! Recovery of the original Eulerian velocity from the trace along the
flow and the mass-solenoidal part of the same continuous source. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev

set_option maxHeartbeats 3300000 in
theorem exists_velocityTrace_of_original_corrected_field (b a₀ : ℕ) (hb : 2 ≤ b) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ m : ℕ, b ≤ m →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let ρ (y : SpaceTime) := (c y)⁻¹
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
      (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ),
    (∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x)) →
    ∀ (u g₁ : MassSlabL2 T ρ), IsPhysicalSlabProjection ρ false (N g₁) (N (Q g₁)) →
    ∀ (Z S : List Space → Trace T SpatialL2),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => S l t)) →
    traceToLp hT.le (Z []) = N (u-Q g₁) → traceToLp hT.le (S []) = N g₁ →
    ∃ (W V : List Space → Trace T SpatialL2),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
      (∀ l, W l = Z l+V l) ∧ traceToLp hT.le (V []) = N (Q g₁) ∧
      traceToLp hT.le (W []) = N u ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (W []) t x = u (t,x)) ∧
      (S [] (leftEndpoint hT.le) = 0 → W [] (leftEndpoint hT.le) = Z [] (leftEndpoint hT.le)) ∧
      ‖spatialSobolevTraceSize W b‖ ≤ (2:ℝ)^b*(‖spatialSobolevTraceSize Z b‖+P^d*‖spatialSobolevTraceSize S b‖) ∧
      ‖spatialSobolevTraceSize W m‖ ≤ (2:ℝ)^m*(‖spatialSobolevTraceSize Z m‖+
        P^(d*(m+1))*Real.exp (11*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))*
          (‖spatialSobolevTraceSize S m‖+B m*‖spatialSobolevTraceSize S b‖)) := by
  obtain ⟨d,hd⟩ := exists_massSolenoidal_trace_of_sound_background b a₀ hb
  refine ⟨d,?_⟩
  intro T P hT hP m hbm c γ v I ρ hR U G E hU hG hU₀ hG₀ hv hc hγ B hB N Q hN u g₁ hproj Z S hZ hS hZ₀ hS₀
  obtain ⟨V,hV,hMass,hZero,hb',hm'⟩ := hd hT hP m hbm c γ v hR U G E hU hG hU₀ hG₀ hv hc hγ hB S hS
  have hP₀ := zero_lt_two.trans_le hP
  have hV₀ : traceToLp hT.le (V []) = N (Q g₁) := by
    apply Lp.ext
    have hSrc := traceToLp_ae hT.le (S [])
    rw [hS₀] at hSrc
    filter_upwards [hSrc,traceToLp_ae hT.le (V []),hproj,ae_timeInterior T] with t hSrep hVrep hPr ht
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    let μ := massMeasure (fun x : Space => ρ (t,x))
    obtain ⟨J,hJ,hEq⟩ := hMass s
    obtain ⟨J',hJ',hEq'⟩ := hPr
    have he : J' = J := by
      ext1 f
      exact Lp.ext ((hJ' f).trans (hJ f).symm)
    rw [he] at hEq'
    have hRaw : N g₁ t = S [] s := by
      simpa only [s,traceExtension,projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)] using hSrep
    have hSame : J (V [] s) = J (N (Q g₁) t) := by
      change J (N (Q g₁) t) = J (N g₁ t)-projection μ (J (N g₁ t)) at hEq'
      rw [hRaw] at hEq'
      exact hEq.trans hEq'.symm
    have hLow (x : Space) : P⁻¹ ≤ ρ (t,x) :=
      (inv_le_inv₀ hP₀ ((inv_pos.mpr hP₀).trans_le (hR s x).1)).mpr (hR s x).2
    obtain ⟨_,hCompare⟩ := volume_le_massMeasure (inv_pos.mpr hP₀) hLow
    have hac : (volume : Measure Space) ≪ μ := Measure.absolutelyContinuous_of_le_smul hCompare
    have hr := hJ (V [] s)
    rw [hSame] at hr
    have hId := Lp.ext (hac.ae_le (hr.symm.trans (hJ (N (Q g₁) t))))
    exact hVrep.trans (by simpa only [traceExtension,projIcc_of_mem hT.le (Ioo_subset_Icc_self ht),s] using hId)
  let W (l : List Space) := Z l+V l
  have hW₀ : traceToLp hT.le (W []) = N u := by
    rw [show W [] = Z []+V [] from rfl,map_add,hZ₀,hV₀,map_sub,sub_add_cancel]
  have hBound (j : ℕ) (K : ℝ) (hK : ‖spatialSobolevTraceSize V j‖ ≤ K) :
      ‖spatialSobolevTraceSize W j‖ ≤ (2:ℝ)^j*(‖spatialSobolevTraceSize Z j‖+K) := by
    apply spatialSobolevTraceSize_le_of_wordBounds _ _ (add_nonneg (norm_nonneg _) ((norm_nonneg _).trans hK))
    intro k hk i
    exact (norm_add_le _ _).trans ((add_le_add (norm_coordinate_traceWord_le_sobolevTraceSize Z hk i)
      ((norm_coordinate_traceWord_le_sobolevTraceSize V hk i).trans hK)))
  refine ⟨W,V,fun t l e hl => (hZ t l e hl).add (hV t l e hl),hV,fun _ => rfl,hV₀,hW₀,?_,?_,
    hBound b _ ((le_max_left ..).trans hb'),hBound m _ ((le_max_left ..).trans hm')⟩
  · have h := traceToLp_ae hT.le (W [])
    rw [hW₀] at h
    filter_upwards [h,hN u] with t ht hrepr
    rw [← ht]
    exact hrepr
  · intro hSrc
    change Z [] (leftEndpoint hT.le)+V [] (leftEndpoint hT.le) = _
    rw [hZero _ rfl hSrc,add_zero]

end ChaplyginBlowup.Acoustic
