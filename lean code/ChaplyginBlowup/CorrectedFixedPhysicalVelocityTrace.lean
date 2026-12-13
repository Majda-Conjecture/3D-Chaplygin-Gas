import ChaplyginBlowup.MassProjectionFixedTrace
import ChaplyginBlowup.MassProjectionSoundSlab
import ChaplyginBlowup.JacobiCorrectedMaterialEquation

/-! Undo the correction with the projection of the same G₁ at the fixed
orders. The two continuous traces then give the original velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 9500000 in
theorem exists_velocityTrace_of_fixed_corrected_field {T κ d B : ℝ} {m : ℕ}
    (hT : 0 < T) (hκ : 0 < κ) (hd : 0 ≤ d) (hB : 0 ≤ B) (ρ : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let A (t : I) := fun l : List Space => orderedDerivative l (densityOperator (fun x => ρ (t,x)))
    (∀ t : I, ContDiff ℝ ∞ (fun x => ρ (t,x))) →
    (∀ (t : I) x, κ ≤ ρ (t,x) ∧ ρ (t,x) ≤ d) →
    (∀ (t : I) (l : List Space), l.length ≤ m → MemLp (A t l) ∞ (volume : Measure Space)) →
    (∀ (t : I) (l : List Space), l.length < m →
      ContDiff ℝ 1 (A t l) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (A t l) x‖ ≤ D) →
    (∀ l : List Space, l.length ≤ m → ∀ (s : I) (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝 s, ∀ x, ‖A t l x-A s l x‖ ≤ ε) →
    (∀ (t : I) (l : List (Fin 3)), l ≠ [] → l.length ≤ m →
      ∀ᵐ x ∂volume, ‖A t (l.map axis) x‖ ≤ B) →
    ∀ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
      (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ),
    (∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x)) →
    ∀ (u g₁ : MassSlabL2 T ρ), IsPhysicalSlabProjection ρ false (N g₁) (N (Q g₁)) →
    ∀ (Z S : List Space → Trace T SpatialL2),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => S l t)) →
    traceToLp hT.le (Z []) = N (u-Q g₁) → traceToLp hT.le (S []) = N g₁ →
    let C := (1+(2:ℝ)^m*B/κ)^m*((κ+d)/κ)
    ∃ U V : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
      (∀ l, U l = Z l+V l) ∧ traceToLp hT.le (V []) = N (Q g₁) ∧
      traceToLp hT.le (U []) = N u ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) ∧
      (S [] (leftEndpoint hT.le) = 0 → U [] (leftEndpoint hT.le) = Z [] (leftEndpoint hT.le)) ∧
      ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*(‖spatialSobolevTraceSize Z m‖+
        (2:ℝ)^m*C*‖spatialSobolevTraceSize S m‖) := by
  intro I A hρ hRange hA hDer hCont hCap N Q hN u g₁ hPr Z S hZ hS hZ₀ hS₀ C
  obtain ⟨V,hV,hZero,hP,hVnorm⟩ := exists_massSolenoidal_fixedTrace hT hκ hd hB ρ hρ hRange hA hDer hCont hCap S hS
  have hV₀ : traceToLp hT.le (V []) = N (Q g₁) := by
    apply Lp.ext
    have hSrc := traceToLp_ae hT.le (S [])
    rw [hS₀] at hSrc
    filter_upwards [hSrc,traceToLp_ae hT.le (V []),hPr,ae_timeInterior T] with t hSrep hVrep hPr ht
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    let μ := massMeasure (fun x : Space => ρ (t,x))
    obtain ⟨J,hJ,hEq⟩ := hP s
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
    obtain ⟨_,hCompare⟩ := volume_le_massMeasure hκ (fun x => (hRange s x).1)
    have hac : (volume : Measure Space) ≪ μ := Measure.absolutelyContinuous_of_le_smul hCompare
    have hr := hJ (V [] s)
    rw [hSame] at hr
    have hId := Lp.ext (hac.ae_le (hr.symm.trans (hJ (N (Q g₁) t))))
    exact hVrep.trans (by simpa only [traceExtension,projIcc_of_mem hT.le (Ioo_subset_Icc_self ht),s] using hId)
  let U (l : List Space) := Z l+V l
  have hU₀ : traceToLp hT.le (U []) = N u := by
    rw [show U [] = Z []+V [] from rfl,map_add,hZ₀,hV₀,map_sub,sub_add_cancel]
  refine ⟨U,V,fun t l e hl => (hZ t l e hl).add (hV t l e hl),hV,fun _ => rfl,hV₀,hU₀,?_,?_,?_⟩
  · rw [hU₀]
    exact hN u
  · intro h
    change Z [] (leftEndpoint hT.le)+V [] (leftEndpoint hT.le) = _
    rw [hZero h,add_zero]
  · have hPos : 0 ≤ (2:ℝ)^m*C*‖spatialSobolevTraceSize S m‖ := (norm_nonneg _).trans hVnorm
    apply spatialSobolevTraceSize_le_of_wordBounds _ _ (add_nonneg (norm_nonneg _) hPos)
    intro j hj i
    exact (norm_add_le _ _).trans (add_le_add (norm_coordinate_traceWord_le_sobolevTraceSize Z hj i)
      ((norm_coordinate_traceWord_le_sobolevTraceSize V hj i).trans hVnorm))

end ChaplyginBlowup.Acoustic
