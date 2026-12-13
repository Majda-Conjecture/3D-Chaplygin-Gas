import ChaplyginBlowup.CountedEndpointInterpolation
import ChaplyginBlowup.PiolaFixedSobolevBudget
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.SpatialPullbackL2

/-! The zeroth and highest spatial derivative bounds control the
    inhomogeneous norm. This avoids applying the flow composition
    estimate separately to every intermediate derivative. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem spatialWordMaximum_le_of_endpoints {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} {D : ℝ} (hD : 0 ≤ D) (U : List Space → HilbertSpatialL2 E)
    (hU : HasSpatialWeakDerivativesTo m U)
    (h₀ : ‖U []‖ ≤ D) (hTop : spatialWordMaximum U m ≤ D) :
    ∀ j ≤ m, spatialWordMaximum U j ≤ D := by
  intro j hj
  by_cases hm : 0 < m
  · have hStart : spatialWordMaximum U 0 ≤ D := by
      apply Finset.sup'_le
      intro I _
      have hn : (List.ofFn I).map axis = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_map,List.length_ofFn])
      simpa only [hn] using h₀
    apply le_of_forall_pos_le_add
    intro ε hε
    let A := spatialWordMaximum U
    let R := D+ε
    have hR : 0 < R := add_pos_of_nonneg_of_pos hD hε
    have h := counted_interpolation_from_adjacent hm A (spatialWordMaximum_nonneg U) zero_lt_one hR hR
      (hStart.trans (le_add_of_nonneg_right hε.le)) (hTop.trans (le_add_of_nonneg_right hε.le))
      (fun k hk => by
        rw [one_mul]
        exact spatialWordMaximum_logConvex U k (fun l hl e => hU l e (by omega))) hj
    rw [Real.one_rpow,one_mul,← Real.rpow_add hR,sub_add_cancel,Real.rpow_one] at h
    exact h
  · have hjm : j = m := by omega
    simpa only [hjm] using hTop

theorem labelTimeSobolevNorm_le_of_endpoints {T D : ℝ} (hD : 0 ≤ D) (m : ℕ)
    (U : List Space → spaceFirstL2 T) (hU : HasSpatialWeakDerivativesTo m U)
    (h₀ : ‖U []‖ ≤ D) (hTop : ∀ I : Fin m → Fin 3, ‖U ((List.ofFn I).map axis)‖ ≤ D) :
    labelTimeSobolevNorm U m ≤ (2:ℝ)^m*D := by
  apply labelTimeSobolevNorm_le_of_wordMaximum U m hD
  apply spatialWordMaximum_le_of_endpoints hD U hU h₀
  apply Finset.sup'_le
  exact fun I _ => hTop I

theorem spatialSobolevTraceSize_le_of_endpoints {T D : ℝ} (hD : 0 ≤ D) {m : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (h₀ : ‖U []‖ ≤ D) (hTop : ∀ I : Fin m → Fin 3, ‖U ((List.ofFn I).map axis)‖ ≤ D) :
    ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*D := by
  apply spatialSobolevTraceSize_le_of_wordBounds m U hD
  intro k hk I
  apply (ContinuousMap.norm_le _ hD).mpr
  intro t
  have hTop' : spatialWordMaximum (fun l => U l t) m ≤ D := by
    apply Finset.sup'_le
    intro J _
    exact ((U ((List.ofFn J).map axis)).norm_coe_le_norm t).trans (hTop J)
  exact (norm_weakWord_le_maximum (fun l => U l t) I).trans
    (spatialWordMaximum_le_of_endpoints hD (fun l => U l t) (hU t)
      (((U []).norm_coe_le_norm t).trans h₀) hTop' k hk)

private theorem norm_flowComposition_spatialL2_le {d : ℝ} (hd : 0 < d)
    (Y : Space ≃ₜ Space) (hY : ContDiff ℝ ∞ (Y : Space → Space))
    (hDet : ∀ x, d ≤ (fderiv ℝ (Y : Space → Space) x).det)
    (u v : SpatialL2) (hRep : (v : Space → Space) =ᵐ[volume] (u : Space → Space) ∘ Y) :
    ‖v‖ ≤ Real.sqrt (d⁻¹)*‖u‖ := by
  obtain ⟨P,hP,hPRep⟩ := exists_spatialPullbackL2 (K := Space) Y hY hd hDet
  rw [show v = P u from Lp.ext (hRep.trans (hPRep u).symm)]
  exact P.le_of_opNorm_le hP u

theorem labelTimeSobolevNorm_le_of_flowComposition_bounds {T d D : ℝ}
    (hd : 0 < d) (hD : 0 ≤ D) (m : ℕ) (Y : ℝ → Space ≃ₜ Space)
    (hY : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (Y t : Space → Space) ∧
      ∀ x, d ≤ (fderiv ℝ (Y t : Space → Space) x).det)
    (U V : List Space → TimeL2 T SpatialL2)
    (hV : HasTimeL2SpatialWeakDerivativesTo m V)
    (hRep : ∀ᵐ t ∂timeMeasure T, (V [] t : Space → Space) =ᵐ[volume]
      (U [] t : Space → Space) ∘ (Y t))
    (hTop : ∀ I : Fin m → Fin 3, ‖V ((List.ofFn I).map axis)‖ ≤ D) :
    labelTimeSobolevNorm (fun l => slabSpatialSlices T (V l)) m ≤
      (2:ℝ)^m*(Real.sqrt (d⁻¹)*‖U []‖+D) := by
  have hZero : ‖V []‖ ≤ Real.sqrt (d⁻¹)*‖U []‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hY,hRep] with t ht h
    exact norm_flowComposition_spatialL2_le hd (Y t) ht.1 ht.2 (U [] t) (V [] t) h
  have hBase : 0 ≤ Real.sqrt (d⁻¹)*‖U []‖ := by positivity
  apply labelTimeSobolevNorm_le_of_endpoints (add_nonneg hBase hD) m
  · exact fun l e hl => isSpatialWeakDerivative_slabSpatialSlices (hV l e hl)
  · simpa only [LinearIsometryEquiv.norm_map] using hZero.trans (le_add_of_nonneg_right hD)
  · intro I
    simpa only [LinearIsometryEquiv.norm_map] using
      (hTop I).trans (le_add_of_nonneg_left hBase)

theorem spatialSobolevTraceSize_le_of_flowComposition_bounds {T d D : ℝ}
    (hd : 0 < d) (hD : 0 ≤ D) (m : ℕ) (Y : Icc (0:ℝ) T → Space ≃ₜ Space)
    (hY : ∀ t, ContDiff ℝ ∞ (Y t : Space → Space) ∧
      ∀ x, d ≤ (fderiv ℝ (Y t : Space → Space) x).det)
    (U V : List Space → Trace T SpatialL2)
    (hV : ∀ t, HasSpatialWeakDerivativesTo m (fun l => V l t))
    (hRep : ∀ t, (V [] t : Space → Space) =ᵐ[volume] (U [] t : Space → Space) ∘ (Y t))
    (hTop : ∀ I : Fin m → Fin 3, ‖V ((List.ofFn I).map axis)‖ ≤ D) :
    ‖spatialSobolevTraceSize V m‖ ≤ (2:ℝ)^m*(Real.sqrt (d⁻¹)*‖U []‖+D) := by
  have hZero : ‖V []‖ ≤ Real.sqrt (d⁻¹)*‖U []‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact (norm_flowComposition_spatialL2_le hd (Y t) (hY t).1 (hY t).2
      (U [] t) (V [] t) (hRep t)).trans
      (mul_le_mul_of_nonneg_left ((U []).norm_coe_le_norm t) (Real.sqrt_nonneg _))
  have hNonneg : 0 ≤ Real.sqrt (d⁻¹)*‖U []‖ := by positivity
  exact spatialSobolevTraceSize_le_of_endpoints (add_nonneg hNonneg hD) V hV
    (hZero.trans (le_add_of_nonneg_right hD))
    (fun I => (hTop I).trans (le_add_of_nonneg_left hNonneg))

end ChaplyginBlowup.Acoustic
