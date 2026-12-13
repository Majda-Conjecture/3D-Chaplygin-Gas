import ChaplyginBlowup.AcousticFiniteProjectedFeedback
import ChaplyginBlowup.AcousticFiniteResponseStability

/-! Short-time contraction of two responses to the actual projected
feedback and a common exogenous source and initial value. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12000000 in
/-- The words of the actual projected feedback difference are controlled
by the words of the difference of the input fields. -/
theorem finiteSymmetricAcousticFeedback_difference_word_le {d : ℝ} {hd : 0 < d}
    {m : ℕ} {a R b C : ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2}
    (hProduce : ∀ (Y : List Space → Trace d EnergySpace),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ m → ‖Y (w.map axis)‖ ≤ M) →
      ∃ F : List Space → TimeL2 d EnergySpace,
        IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F ∧
        ∀ w : List (Fin 3), w.length ≤ m → ‖F (w.map axis)‖ ≤ Real.sqrt d*C*M)
    {Y Z : List Space → Trace d EnergySpace}
    (hY : ∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t))
    (hZ : ∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t))
    {F H : List Space → TimeL2 d EnergySpace}
    (hF : IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F)
    (hH : IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Z H)
    {M : ℝ} (hM : 0 ≤ M) (hCap : ∀ w : List (Fin 3), w.length ≤ m → ‖(Y-Z) (w.map axis)‖ ≤ M) :
    ∀ w : List (Fin 3), w.length ≤ m → ‖(F-H) (w.map axis)‖ ≤ Real.sqrt d*C*M := by
  have hDiff (t : Icc (0:ℝ) d) : HasSpatialWeakDerivativesTo m (fun l => (Y-Z) l t) :=
    fun l e hl => (hY t l e hl).sub (hZ t l e hl)
  obtain ⟨W,hW,hBound⟩ := hProduce (Y-Z) hDiff hM hCap
  intro w hw
  have hl : (w.map axis).length ≤ m := by simpa only [List.length_map] using hw
  rw [(hF.sub hH).eq_at_word hW _ hl]
  exact hBound w hw

set_option maxHeartbeats 13500000 in
/-- Take two actual responses on the same translated slab. A common
source and common initial value cancel exactly; the feedback cost is
linear in the slab length as required for the short-time iteration. -/
theorem finiteAcoustic_feedback_response_difference {d : ℝ} (hd : 0 < d)
    {m : ℕ} {a R b C K : ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients d AcousticFibre}
    {Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2}
    (hResponse : AcousticFiniteLocalStrongResponse hd S
      (fun z => c (b+z.1,z.2)) (fun z => v (b+z.1,z.2)) m K)
    (hProduce : ∀ (Y : List Space → Trace d EnergySpace),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ m → ‖Y (w.map axis)‖ ≤ M) →
      ∃ F : List Space → TimeL2 d EnergySpace,
        IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F ∧
        ∀ w : List (Fin 3), w.length ≤ m → ‖F (w.map axis)‖ ≤ Real.sqrt d*C*M)
    {Y Z : List Space → Trace d EnergySpace}
    (hY : ∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t))
    (hZ : ∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t))
    {F H F₀ : List Space → TimeL2 d EnergySpace}
    (hF : IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Y F)
    (hH : IsFiniteSymmetricAcousticFeedback hd m a R b c v Q Z H)
    (hF₀ : HasTimeL2SpatialWeakDerivativesTo m F₀)
    {U V : AcousticCoordinateWord m → Trace d EnergySpace}
    (hU : AcousticCoordinateWord.HasTraceDerivatives U)
    (hV : AcousticCoordinateWord.HasTraceDerivatives V)
    {x : EnergySpace}
    (hUF : S.IsWeakEvolution ⊤ x ((F₀+F) []) (traceToLp hd.le (U (AcousticCoordinateWord.ofList [] (Nat.zero_le m)))))
    (hVH : S.IsWeakEvolution ⊤ x ((F₀+H) []) (traceToLp hd.le (V (AcousticCoordinateWord.ofList [] (Nat.zero_le m)))))
    {M : ℝ} (hM : 0 ≤ M) (hCap : ∀ w : List (Fin 3), w.length ≤ m → ‖(Y-Z) (w.map axis)‖ ≤ M)
    (α : AcousticCoordinateWord m) (t : Icc (0:ℝ) d) :
    ‖U α t-V α t‖ ≤ (d*((Fintype.card (AcousticCoordinateWord m) : ℝ)*C)*Real.exp (K*d))*M := by
  let W := AcousticCoordinateWord m
  have hDiff := finiteSymmetricAcousticFeedback_difference_word_le hProduce hY hZ hF hH hM hCap
  have hSource (α : W) : ‖(F₀+F) α.directions-(F₀+H) α.directions‖ ≤ Real.sqrt d*C*M := by
    change ‖F₀ α.directions+F α.directions-(F₀ α.directions+H α.directions)‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    exact hDiff (List.ofFn α.2)
      (by simpa only [List.length_ofFn] using Nat.lt_succ_iff.mp α.1.isLt)
  have hEnergy := hResponse.trace_sub_norm_le (hF₀.add hF.1) (hF₀.add hH.1) hU hV hUF hVH α t
  calc
    _ ≤ _ := hEnergy
    _ ≤ Real.sqrt d*((Fintype.card W : ℝ)*(Real.sqrt d*C*M))*Real.exp (K*d) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun β _ => hSource β))
    _ = (Real.sqrt d*Real.sqrt d)*((Fintype.card W : ℝ)*C)*Real.exp (K*d)*M := by ring
    _ = _ := by rw [Real.mul_self_sqrt hd.le]

theorem exists_acousticFinite_contraction_step (C K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d < δ → d*C*Real.exp (K*d) < 1/2 := by
  have h : Continuous (fun t : ℝ => t*C*Real.exp (K*t)) :=
    (continuous_id.mul continuous_const).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hAt : ContinuousAt (fun t : ℝ => t*C*Real.exp (K*t)) 0 := h.continuousAt
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hAt (1/2 : ℝ) (by norm_num)
  refine ⟨δ,hδ,fun d hd hlt => ?_⟩
  have hdist : dist d 0 < δ := by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hd.le] using hlt
  have hk := hNear hdist
  simp only [zero_mul,mul_zero,Real.dist_eq,sub_zero] at hk
  exact (le_abs_self _).trans_lt hk

end ChaplyginBlowup.Acoustic
