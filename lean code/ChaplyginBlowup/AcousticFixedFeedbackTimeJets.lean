import ChaplyginBlowup.AcousticFiniteFeedbackProductReadout
import ChaplyginBlowup.WeakMultiplierTameNorm

/-! Products with a fixed order of bounded spatial coefficient words.
The actual feedback commutator uses only the previous field order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 17000000 in
theorem exists_fixedFeedback_timeJets_and_commutator {T D : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D)
    {m : ℕ} (Q : Icc (0:ℝ) T → Space → AcousticFibre →L[ℝ] AcousticFibre)
    (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (hQJ : HasContinuousBoundedSpatialDerivativesTo m Q)
    (hCap : ∀ t (w : List (Fin 3)), w ≠ [] → w.length ≤ m → ∀ x,
      ‖orderedDerivative (w.map axis) (Q t) x‖ ≤ D)
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    let τ := timeMeasure T
    let p := projIcc 0 T hT
    let U₁ (l : List Space) := traceToLp hT (U l)
    ∃ V : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), V [] t x = Q (p t) x (U₁ [] t x)) ∧
      ∀ w : List (Fin 3), w.length ≤ m →
      let l := w.map axis
      ∃ C : TimeL2 T EnergySpace,
        (∀ᵐ t ∂τ, (C t : Space → AcousticFibre) =ᵐ[volume]
          acousticFeedbackCommutatorWord (Q (p t)) (fun j => U j (p t)) w) ∧
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), V l t x = Q (p t) x (U l (p t) x)+C t x) ∧
        ‖C‖ ≤ (2:ℝ)^w.length*D*‖timeSpatialWordControl U₁ (w.length-1)‖ := by
  intro τ p U₁
  obtain ⟨A,hA,hRule⟩ := exists_finite_spatialMultiplierTrace Q hQ hQJ
  obtain ⟨Z,hZ,hZ₀,hZRep⟩ := exists_trace_spatialJets_of_multiplierTrace Q A hA hRule U hU
  let V (l : List Space) := traceToLp hT (Z l)
  have hVD : HasTimeL2SpatialWeakDerivativesTo m V := by
    intro l e hl
    filter_upwards [traceToLp_ae hT (Z l),traceToLp_ae hT (Z (e::l))] with t hl' he
    change V l t = Z l (p t) at hl'
    change V (e::l) t = Z (e::l) (p t) at he
    rw [hl',he]
    exact hZ (p t) l e hl
  have hV₀ : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), V [] t x = Q (p t) x (U₁ [] t x) := by
    filter_upwards [traceToLp_ae hT (Z []),traceToLp_ae hT (U [])] with t h h'
    change V [] t = Z [] (p t) at h
    change U₁ [] t = U [] (p t) at h'
    rw [h,h']
    exact hZ₀ (p t)
  refine ⟨V,hVD,hV₀,?_⟩
  intro w hw l
  let B : Trace T EnergySpace := ⟨fun s => A [] s (U l s),
    (A []).continuous.clm_apply (U l).continuous⟩
  let C := V l-traceToLp hT B
  have hCalc : ∀ᵐ t ∂τ, C t =
      spatialWeakCommutator (fun j => A j (p t)) (fun j => U j (p t)) l := by
    filter_upwards [Lp.coeFn_sub (V l) (traceToLp hT B),traceToLp_ae hT (Z l),traceToLp_ae hT B] with t hC hV hB
    change C t = V l t-traceToLp hT B t at hC
    change V l t = Z l (p t) at hV
    change traceToLp hT B t = A [] (p t) (U l (p t)) at hB
    rw [hC,hV,hB,hZRep (p t) l]
    let M (j : List Space) : EnergySpace →L[ℝ] EnergySpace := A j (p t)
    let W (j : List Space) : EnergySpace := U j (p t)
    change spatialWeakOrderedProduct M W l - M [] (W l) = spatialWeakCommutator M W l
    rw [spatialWeakOrderedProduct_eq,add_sub_cancel_left]
  refine ⟨C,?_,?_,?_⟩
  · filter_upwards [hCalc] with t hCt
    rw [hCt]
    exact acousticFeedbackCommutatorWord_ae_of_multiplier (Q (p t))
      (fun j => A j (p t)) (fun j => U j (p t)) w (fun j hj u => hA j (hj.trans hw) (p t) u)
  · filter_upwards [Lp.coeFn_sub (V l) (traceToLp hT B),traceToLp_ae hT B] with t hC hB
    change C t = V l t-traceToLp hT B t at hC
    change traceToLp hT B t = A [] (p t) (U l (p t)) at hB
    rw [hB] at hC
    filter_upwards [Lp.coeFn_sub (V l t) (A [] (p t) (U l (p t))),
      hA [] (Nat.zero_le m) (p t) (U l (p t))] with x hSub hAx
    change (V l t - A [] (p t) (U l (p t))) x =
      V l t x - A [] (p t) (U l (p t)) x at hSub
    change A [] (p t) (U l (p t)) x = Q (p t) x (U l (p t) x) at hAx
    rw [hC,hSub,hAx]
    abel
  have hNorm (t : Icc (0:ℝ) T) (j : List (Fin 3)) (hNe : j ≠ []) (hj : j.length ≤ w.length) :
      ‖A (j.map axis) t‖ ≤ D := by
    have hJ : (j.map axis).length ≤ m := by simpa only [List.length_map] using hj.trans hw
    apply ContinuousLinearMap.opNorm_le_bound _ hD
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hA (j.map axis) hJ t u] with x hx
    rw [hx]
    exact ((orderedDerivative (j.map axis) (Q t) x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (hCap t j hNe (hj.trans hw) x) (norm_nonneg _))
  let g := timeSpatialWordControl U₁ (w.length-1)
  let k := (2:ℝ)^w.length*D
  have hk : 0 ≤ k := mul_nonneg (by positivity) hD
  have hAll : ∀ᵐ t ∂τ, ∀ j : List (Fin 3), U₁ (j.map axis) t = U (j.map axis) (p t) :=
    (ae_all_iff.mpr fun j => traceToLp_ae hT (U (j.map axis)))
  have hBound : ‖C‖ ≤ ‖k • g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hCalc,hAll,timeSpatialWordControl_dominates U₁ (w.length-1),Lp.coeFn_smul k g]
      with t hCt ht hgt hg
    let M (j : List Space) : EnergySpace →L[ℝ] EnergySpace := A j (p t)
    let W (j : List Space) : EnergySpace := U j (p t)
    have hPos : 0 ≤ g t := hgt.1
    have hCtl (j : ℕ) (hj : j < w.length) : spatialWordMaximum W j ≤ g t := by
      have hEq : spatialWordMaximum (fun l => U₁ l t) j = spatialWordMaximum W j := by
        simp only [spatialWordMaximum,W,ht]
      rw [← hEq]
      exact hgt.2 j (by omega)
    have hNumeric : ‖spatialWeakCommutator M W (w.map axis)‖ ≤ (2:ℝ)^w.length*D*g t :=
      norm_spatialWeakCommutator_le_of_operatorBound (L := AcousticFibre) M W w hD hPos
        (hNorm (p t)) hCtl
    change (k • g) t = k*g t at hg
    rw [hCt,hg,Real.norm_of_nonneg (mul_nonneg hk hPos)]
    exact hNumeric
  rw [norm_smul,Real.norm_of_nonneg hk] at hBound
  exact hBound

end ChaplyginBlowup.Acoustic
