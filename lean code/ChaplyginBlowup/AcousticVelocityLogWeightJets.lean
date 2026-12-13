import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.AcousticFixedFeedback
import ChaplyginBlowup.AcousticPredecessorPressureSource
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The scalar term from the fixed logarithmic weight uses the recovered
velocity on the same slab and retains the inverse radius factor. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14000000 in
/-- Differentiate the actual negative scalar weight term up to a finite
order, with the same velocity in each word and an explicit radius factor. -/
theorem exists_original_logWeightVelocity_scalarJets
    {T a R : ℝ} (hT : 0 ≤ T) (hR : 0 < R) {m : ℕ} {u : SpaceTime → Space}
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ s, HasSpatialWeakDerivativesTo m (fun l => U l s))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT (U []) t x = u (t,x)) :
    let K (k : ℕ) := ‖acousticScalarL2‖*((2:ℝ)^k*(3:ℝ)^(k+1))*
      (‖staticScalarFeedbackMap‖*(|a| * R⁻¹*(max 1 (R⁻¹))^k*(2:ℝ)^((k+1)^2)))*
      ‖acousticVectorInsert‖
    ∃ L : List Space → TimeL2 T (HilbertSpatialL2 ℝ),
      HasTimeL2SpatialWeakDerivativesTo m L ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        L [] t x = -⟪conjugatingLogGradient a R x,u (t,x)⟫) ∧
      ∀ k ≤ m, ∀ w : List (Fin 3), w.length ≤ k →
        ‖L (w.map axis)‖ ≤ K k*(Real.sqrt T*‖spatialSobolevTraceSize U k‖) := by
  intro K
  let τ := timeMeasure T
  let I := Icc (0:ℝ) T
  let e := acousticVectorInsert.compLpL 2 τ
  let s := acousticScalarL2.compLpL 2 τ
  let Z (l : List Space) := traceToLp hT (U l)
  let V (l : List Space) := e (Z l)
  let g := conjugatingLogGradient a R
  let Q (_ : I) (x : Space) := staticScalarFeedbackMap (g x)
  have hg := conjugatingLogGradient_contDiff a hR
  have hQ (r : I) : ContDiff ℝ ∞ (Q r) := staticScalarFeedbackMap.contDiff.comp hg
  obtain ⟨D,hD,hUnit⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hG : HasContinuousBoundedSpatialDerivativesTo (T := T) m (fun _ => g) :=
    HasContinuousBoundedSpatialDerivativesTo.of_timeIndependent g hg (fun l _ => ⟨D l,hD l⟩)
  obtain ⟨hZ,hZBound⟩ := predecessor_traceToLp_spatialWord_bound hT U hU
  have hV : HasTimeL2SpatialWeakDerivativesTo m V := hZ.map acousticVectorInsert
    (fun _ _ _ h => h.compLpL (energyPairMap.comp (inr ℝ ℝ Space)))
  obtain ⟨M,W,hM,hW,hW₀,hWS⟩ := exists_timeL2_spatialJets_of_finiteMultiplier_with_slices
    hT m Q hQ (hG.map staticScalarFeedbackMap (fun _ => hg)) V hV
  let L (l : List Space) := s (W l)
  have hL : HasTimeL2SpatialWeakDerivativesTo m L :=
    hW.map acousticScalarL2 (fun _ _ _ h => h.compLpL (WithLp.fstL 2 ℝ ℝ Space))
  refine ⟨L,hL,?_,?_⟩
  · filter_upwards [hW₀,acousticVectorInsert.coeFn_compLpL (Z []),
      acousticScalarL2.coeFn_compLpL (W []),hU₀] with t ht hv hlt hu
    change V [] t = acousticVectorInsert (Z [] t) at hv
    change L [] t = acousticScalarL2 (W [] t) at hlt
    rw [hv] at ht
    rw [hlt]
    filter_upwards [ht,hu,acousticVectorInsert_ae (Z [] t),acousticScalarL2_ae (W [] t)]
      with x h₁ h₂ h₃ h₄
    change acousticScalarL2 (W [] t) x = (W [] t x).fst at h₄
    change acousticVectorInsert (Z [] t) x = energyPairMap (0,Z [] t x) at h₃
    rw [h₄,h₁,h₃,show Z [] t x = u (t,x) from h₂]
    rfl
  · intro k hk w hw
    let L₀ := |a| * R⁻¹*(max 1 (R⁻¹))^k*(2:ℝ)^((k+1)^2)
    let C := ‖staticScalarFeedbackMap‖*L₀
    let B := ‖acousticVectorInsert‖*(Real.sqrt T*‖spatialSobolevTraceSize U k‖)
    have hR₀ : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
    have hCoord (j : List (Fin 3)) (hj : j.length ≤ k) (r : I) (x : Space) :
        ‖orderedDerivative (j.map axis) (Q r) x‖ ≤ C := by
      have hDir : ∀ d ∈ j.map axis, ‖d‖ ≤ 1 := by
        intro d hd
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
        simp [axis,PiLp.norm_single]
      have hX := hD (j.map axis) x
      rw [hUnit _ hDir,List.length_map] at hX
      have hPow : (R⁻¹)^j.length ≤ (max 1 (R⁻¹))^k :=
        (pow_le_pow_left₀ hR₀ (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) hj)
      have hTwo := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.pow_le_pow_left (Nat.succ_le_succ hj) 2)
      have hF : ‖orderedDerivative (j.map axis) g x‖ ≤ L₀ := calc
        _ ≤ |a| * (R⁻¹)^(j.length+1)*(2:ℝ)^((j.length+1)^2) := hX
        _ = (|a| * R⁻¹)*(R⁻¹)^j.length*(2:ℝ)^((j.length+1)^2) := by rw [pow_succ]; ring
        _ ≤ L₀ := mul_le_mul (mul_le_mul_of_nonneg_left hPow (by positivity)) hTwo (by positivity) (by positivity)
      rw [show orderedDerivative (j.map axis) (Q r) x =
        staticScalarFeedbackMap (orderedDerivative (j.map axis) g x) from
        orderedDerivative_map isOpen_univ _ staticScalarFeedbackMap hg.contDiffOn (mem_univ x)]
      exact (staticScalarFeedbackMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
    have hOp (r : I) (j : List (Fin 3)) (hj : j.length ≤ k) : ‖M (j.map axis) r‖ ≤ C := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro f
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hM (j.map axis) (by simpa only [List.length_map] using hj.trans hk) r f] with x hx
      rw [hx]
      exact (orderedDerivative (j.map axis) (Q r) x).le_of_opNorm_le (hCoord j hj r x) _
    have hVB (j : List (Fin 3)) (hj : j.length ≤ k) : ‖V (j.map axis)‖ ≤ B :=
      (e.le_of_opNorm_le acousticVectorInsert.norm_compLpL_le _).trans
        (mul_le_mul_of_nonneg_left ((hZBound k hk).2 j hj) (norm_nonneg acousticVectorInsert))
    have hl : (w.map axis).length ≤ m := by simpa only [List.length_map] using hw.trans hk
    have hBound := norm_timeL2_orderedJetProduct_le_of_operatorBound
      (fun t l => M l (projIcc 0 T hT t)) V (W (w.map axis)) w
      (show 0 ≤ C by dsimp only [C,L₀]; positivity) (show 0 ≤ B by dsimp only [B]; positivity)
      (Eventually.of_forall fun t j hj => hOp _ j (hj.trans hw)) (fun j hj => hVB j (hj.trans hw))
      (hWS _ hl)
    have hCount : (2:ℝ)^w.length*(3:ℝ)^(w.length+1) ≤ (2:ℝ)^k*(3:ℝ)^(k+1) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hw)
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hw)) (by positivity) (by positivity)
    calc
      ‖L (w.map axis)‖ ≤ ‖acousticScalarL2‖*‖W (w.map axis)‖ :=
        s.le_of_opNorm_le acousticScalarL2.norm_compLpL_le _
      _ ≤ ‖acousticScalarL2‖*(((2:ℝ)^k*(3:ℝ)^(k+1))*(C*B)) :=
        mul_le_mul_of_nonneg_left (hBound.trans (mul_le_mul_of_nonneg_right hCount
          (by dsimp only [C,B,L₀]; positivity))) (norm_nonneg _)
      _ = _ := by dsimp only [K,C,B,L₀]; ring

end ChaplyginBlowup.Acoustic
