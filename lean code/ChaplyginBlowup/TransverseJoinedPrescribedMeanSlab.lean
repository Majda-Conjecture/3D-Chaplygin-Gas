import ChaplyginBlowup.TransverseNormalizedForwardSlices
import ChaplyginBlowup.TransverseNormalizedForceRestrictions
import ChaplyginBlowup.TransverseHistoryPrescribedMeanSlices
import ChaplyginBlowup.TransverseJoinedWeightedSlab

/-! Combine the prescribed historical mean with the relative forward
estimate on the same full solution and the same normalized force. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev EulerLinearDuhamel

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace V] {ν : Measure V}

set_option maxHeartbeats 4700000 in
private theorem joinedPrescribedMean_of_historyForce
    {T C K J M : ℝ} (s : Icc (0:ℝ) T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (W f : V → Trace T E) (a : V → E) (q : Trace T ℝ)
    (hq : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1)
    (hLocal : ∀ x, ‖restrictTrace s.property.2 (W x)‖ ≤ C*‖a x‖+
      K*‖traceToLp s.property.1 (restrictTrace s.property.2 (f x))‖)
    (ha : MemLp a p ν) (hW : ∀ t : Icc (0:ℝ) T, AEStronglyMeasurable (fun x => W x t) ν)
    (hForce : MemLp (fun x => ‖traceToLp s.property.1 (restrictTrace s.property.2 (f x))‖) p ν)
    (hForceBound : lpNorm (fun x => ‖traceToLp s.property.1 (restrictTrace s.property.2 (f x))‖) p ν ≤ Real.sqrt s*M)
    (hForward : ∀ t : Icc (0:ℝ) T, s ≤ t → MemLp (fun x => (q s)⁻¹ • W x s) p ν →
      AEStronglyMeasurable (fun x => (q t)⁻¹ • W x t) ν →
      MemLp (fun x => (q t)⁻¹ • W x t) p ν ∧ lpNorm (fun x => (q t)⁻¹ • W x t) p ν ≤
        J*(lpNorm (fun x => (q s)⁻¹ • W x s) p ν+((t:ℝ)-(s:ℝ))*M)) :
    ∀ t : Icc (0:ℝ) T, MemLp (fun x => (q t)⁻¹ • W x t) p ν ∧
      lpNorm (fun x => (q t)⁻¹ • W x t) p ν ≤
        (1+J)*(C*lpNorm a p ν+K*(Real.sqrt s*M)+(T-(s:ℝ))*M) := by
  let W₀ (x : V) := restrictTrace s.property.2 (W x)
  let f₀ (x : V) := restrictTrace s.property.2 (f x)
  let H := C*lpNorm a p ν+K*(Real.sqrt s*M)
  have hH : 0 ≤ H := by
    dsimp only [H]
    exact add_nonneg (mul_nonneg hC lpNorm_nonneg) (mul_nonneg hK (mul_nonneg (Real.sqrt_nonneg _) hM))
  have hHistory (r : Icc (0:ℝ) (s:ℝ)) : MemLp (fun x => W₀ x r) p ν ∧ lpNorm (fun x => W₀ x r) p ν ≤ H := by
    apply historicalSlice_lpNorm_le_of_prescribedMean_and_force s.property.1 hp hC hK a f₀ W₀
      hLocal ha hForce hForceBound r
    simpa only [W₀, restrictTrace_apply] using hW ⟨r,r.property.1,r.property.2.trans s.property.2⟩
  have hInit : MemLp (fun x => (q s)⁻¹ • W x s) p ν := by
    have h := (hHistory ⟨s,s.property.1,le_rfl⟩).1
    simpa only [W₀, restrictTrace_apply, Subtype.eta, hq s le_rfl, inv_one, one_smul] using h
  exact joinedHistoryForward_lpNorm_le s ν p W W₀ q hH hJ hM hq (fun _ _ _ => rfl) hHistory
    (fun t ht => hForward t ht hInit ((hW t).const_smul _))

variable [CompleteSpace E] [SFinite ν]

set_option maxHeartbeats 6300000 in
theorem joinedPrescribedMean_l2_of_normalizedTrace [TopologicalSpace.SeparableSpace E] [IsSeparable ν]
    {T C K J M : ℝ} (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (B : V → Trace T (E →L[ℝ] E)) (U : ∀ x, Evolution T (s.property.1.trans s.property.2) (B x))
    (W f : V → Trace T E) (a : V → E) (q : Trace T ℝ)
    (hq : ∀ t, 0 < q t) (hqHistory : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1)
    (hLocal : ∀ x, ‖restrictTrace s.property.2 (W x)‖ ≤ C*‖a x‖+
      K*‖traceToLp s.property.1 (restrictTrace s.property.2 (f x))‖)
    (hRate : ∀ (x : V) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W x))
      (B x t (W x t)+f x t) (Icc 0 T) (t:ℝ))
    (hProp : ∀ x (r t : Icc (0:ℝ) T), s ≤ r → r ≤ t → ‖(U x).propagator t r‖ ≤ J*q t/q r)
    (ha : MemLp a 2 ν) (hW : ∀ t : Icc (0:ℝ) T, AEStronglyMeasurable (fun x => W x t) ν) :
    let hT := s.property.1.trans s.property.2
    let G (z : ℝ × V) := (traceExtension hT q z.1)⁻¹ • traceExtension hT (f z.2) z.1
    MemLp G 2 ((volume.restrict (Icc (0:ℝ) T)).prod ν) →
    (∀ r : ℝ, lpNorm (fun x => G (r,x)) 2 ν ≤ M) →
    ∀ t : Icc (0:ℝ) T, MemLp (fun x => (q t)⁻¹ • W x t) 2 ν ∧
      lpNorm (fun x => (q t)⁻¹ • W x t) 2 ν ≤
        (1+J)*(C*lpNorm a 2 ν+K*(Real.sqrt s*M)+(T-(s:ℝ))*M) := by
  intro hT G hG hBound
  obtain ⟨hm,hb⟩ := memLp_restricted_timeForceNorm_l2 s hM q hqHistory f hG hBound
  apply joinedPrescribedMean_of_historyForce s (by norm_num : (1:ℝ≥0∞) ≤ 2) hC hK hJ hM
    W f a q hqHistory hLocal ha hW hm hb
  intro t hst hInit hFinal
  exact normalizedTrace_forward_l2 B U W f q hq hRate s t hst hJ (fun x r => hProp x r t)
    hInit hFinal hG hBound

set_option maxHeartbeats 6000000 in
theorem joinedPrescribedMean_essSup_of_normalizedTrace
    {T C K J M : ℝ} (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (B : V → Trace T (E →L[ℝ] E)) (U : ∀ x, Evolution T (s.property.1.trans s.property.2) (B x))
    (W f : V → Trace T E) (a : V → E) (q : Trace T ℝ)
    (hq : ∀ t, 0 < q t) (hqHistory : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1)
    (hLocal : ∀ x, ‖restrictTrace s.property.2 (W x)‖ ≤ C*‖a x‖+
      K*‖traceToLp s.property.1 (restrictTrace s.property.2 (f x))‖)
    (hRate : ∀ (x : V) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W x))
      (B x t (W x t)+f x t) (Icc 0 T) (t:ℝ))
    (hProp : ∀ x (r t : Icc (0:ℝ) T), s ≤ r → r ≤ t → ‖(U x).propagator t r‖ ≤ J*q t/q r)
    (ha : MemLp a ∞ ν) (hW : ∀ t : Icc (0:ℝ) T, AEStronglyMeasurable (fun x => W x t) ν)
    (hF : AEStronglyMeasurable (fun x => ‖traceToLp s.property.1 (restrictTrace s.property.2 (f x))‖) ν) :
    let hT := s.property.1.trans s.property.2
    let G (z : ℝ × V) := (traceExtension hT q z.1)⁻¹ • traceExtension hT (f z.2) z.1
    (∀ᵐ z ∂((volume.restrict (Icc (0:ℝ) T)).prod ν), ‖G z‖ ≤ M) →
    ∀ t : Icc (0:ℝ) T, MemLp (fun x => (q t)⁻¹ • W x t) ∞ ν ∧
      lpNorm (fun x => (q t)⁻¹ • W x t) ∞ ν ≤
        (1+J)*(C*lpNorm a ∞ ν+K*(Real.sqrt s*M)+(T-(s:ℝ))*M) := by
  intro hT G hG
  obtain ⟨hm,hb⟩ := memLp_restricted_timeForceNorm_essSup s hM q hqHistory f hF hG
  apply joinedPrescribedMean_of_historyForce s (le_top : (1:ℝ≥0∞) ≤ ∞) hC hK hJ hM
    W f a q hqHistory hLocal ha hW hm hb
  intro t hst hInit hFinal
  exact normalizedTrace_forward_essSup B U W f q hq hRate s t hst hJ hM (fun x r => hProp x r t)
    hInit hFinal hG

end ChaplyginBlowup.Ray
