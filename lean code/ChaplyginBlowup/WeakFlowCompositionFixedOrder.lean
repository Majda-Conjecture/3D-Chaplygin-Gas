import ChaplyginBlowup.WeightedFlowMeasure
import ChaplyginBlowup.CoordinateJetNorm
import ChaplyginBlowup.SpatialPullbackL2
import ChaplyginBlowup.SpatialWeakOrderLimit
import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.PiolaFixedSobolevBudget
import ChaplyginBlowup.SpatialWordTimeControl

/-! At the fixed orders in the supplement, bound the spatial derivatives
of a weak Sobolev pullback using the bounded derivatives of the actual
flow. The change of variables and the chain rule also cover order one. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Sobolev (norm_coordinateJet_le_iteratedFDeriv)
open TimeSobolev

set_option maxHeartbeats 14000000 in
theorem fixedFlowComposition_slice_wordBound {m : ℕ} (Y : Space ≃ₜ Space)
    (hY : ContDiff ℝ ∞ (Y : Space → Space)) {d J M : ℝ} (hd : 0 < d) (hJ : 0 ≤ J)
    (hDet : ∀ x, d ≤ (fderiv ℝ (Y : Space → Space) x).det)
    (hMap : (volume : Measure Space).map Y ≤ ENNReal.ofReal J • volume)
    (hFlow : ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (Y : Space → Space) x‖ ≤ M^i)
    (u v : List Space → SpatialL2) (hu : HasSpatialWeakDerivativesTo m u)
    (hv : HasSpatialWeakDerivativesTo m v)
    (hRep : (v [] : Space → Space) =ᵐ[volume] (u [] : Space → Space) ∘ Y)
    {L : ℝ} (hL : 0 ≤ L) (hSrc : ∀ j ≤ m, spatialWordMaximum u j ≤ L)
    (j : ℕ) (hj : j ≤ m) (w : Fin j → Fin 3) :
    let C := ((m.factorial:ℝ)*(max 1 M)^m)*J^(1/2:ℝ)*((m+1:ℝ)*(3:ℝ)^m)
    ‖v ((List.ofFn w).map axis)‖ ≤ C*L := by
  intro C
  let f (k : ℕ) := spatialMollifierJetField k [] (u [])
  let g (k : ℕ) := f k ∘ (Y : Space → Space)
  have hGs (k : ℕ) : ContDiff ℝ ∞ (g k) := (spatialMollifierJetField_smooth k [] (u [])).comp hY
  have hM : 1 ≤ max 1 M := le_max_left _ _
  have hComposition (k i : ℕ) (hi : i ≤ m) :=
    weighted_lpNorm_iteratedFDeriv_comp_of_map_le hY (spatialMollifierJetField_smooth k [] (u []))
      hJ (zero_le_one.trans hM) hMap i
      (fun l hl₁ hl₂ x =>
        have hM₀ : 0 ≤ M := by
          have h' := hFlow 1 le_rfl (hl₁.trans (hl₂.trans hi)) x
          simpa only [pow_one] using (norm_nonneg _).trans h'
        (hFlow l hl₁ (hl₂.trans hi) x).trans (pow_le_pow_left₀ hM₀ (le_max_right 1 M) _))
      (fun l _ => (spatialMollifier_iteratedFDeriv_bound k m u hu).1 l)
  have hOrderMem (k : ℕ) (l : List Space) (hl : l.length ≤ m) :
      MemLp (orderedDerivative l (g k)) 2 (volume : Measure Space) := by
    let B := ∏ i : Fin l.length, ‖l.get i‖
    have hDom (x : Space) : ‖orderedDerivative l (g k) x‖ ≤ B*‖iteratedFDeriv ℝ l.length (g k) x‖ := by
      have h := iteratedFDeriv_apply_directionWord l.length l.get (hGs k) x
      rw [List.ofFn_get] at h
      rw [← h,mul_comm]
      exact (iteratedFDeriv ℝ l.length (g k) x).le_opNorm l.get
    have hg := (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hGs k).contDiffOn)).continuous
    exact ((hComposition k l.length hl).1.norm.const_smul B).mono' hg.aestronglyMeasurable
      (Eventually.of_forall hDom)
  choose V hV hVRep using fun k => exists_weakSpatialJets_of_smooth (hGs k) m (hOrderMem k)
  obtain ⟨P,_,hP⟩ := exists_spatialPullbackL2 (K := Space) Y hY hd hDet
  have hQuasi : Measure.QuasiMeasurePreserving (Y : Space → Space) volume volume :=
    ⟨hY.continuous.measurable,Measure.absolutelyContinuous_of_le_smul hMap⟩
  have hV₀ (k : ℕ) : V k [] = P (spatialMollifier k (u [])) := by
    apply Lp.ext
    have h := spatialMollifierJetField_ae k [] (u [])
    rw [spatialMollifierJet_nil] at h
    exact (hVRep k [] (by simp)).trans
      ((hP (spatialMollifier k (u []))).trans (hQuasi.ae_eq_comp h)).symm
  have hvP : v [] = P (u []) := Lp.ext (hRep.trans (hP (u [])).symm)
  have hLimit : Tendsto (fun k => V k []) atTop (𝓝 (v [])) := by
    simp_rw [hV₀,hvP]
    exact (P.continuous.tendsto _).comp (spatialMollifier_tendsto (u []))
  let l := (List.ofFn w).map axis
  have hlen : l.length = j := by simp [l]
  apply hv.norm_le_of_base_approximation V hV hLimit l (hlen.symm ▸ hj)
  intro k
  have hJpow : 0 ≤ J^(1/2:ℝ) := Real.rpow_nonneg hJ _
  have hPower : (max 1 M)^j ≤ (max 1 M)^m := pow_le_pow_right₀ hM hj
  have hFactorial : (j.factorial:ℝ) ≤ m.factorial := by
    exact_mod_cast Nat.factorial_le hj
  have hPrefactor : (j.factorial:ℝ)*(max 1 M)^j*J^(1/2:ℝ) ≤
      (m.factorial:ℝ)*(max 1 M)^m*J^(1/2:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hFactorial hPower (by positivity) (by positivity)) hJpow
  have hTerms : (∑ i : Fin (j+1), lpNorm (iteratedFDeriv ℝ i.val (f k)) 2 volume) ≤
      ((m+1:ℝ)*(3:ℝ)^m)*L := calc
    _ ≤ ∑ _i : Fin (j+1), (3:ℝ)^m*L := by
      apply sum_le_sum
      intro i _
      have hi : i.val ≤ m := (Nat.le_of_lt_succ i.isLt).trans hj
      exact ((spatialMollifier_iteratedFDeriv_bound k m u hu).2 _ hi).trans
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) hi) (hSrc _ hi)
          (spatialWordMaximum_nonneg _ _) (by positivity))
    _ = (j+1:ℝ)*((3:ℝ)^m*L) := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    _ ≤ (m+1:ℝ)*((3:ℝ)^m*L) :=
      mul_le_mul_of_nonneg_right (add_le_add (show (j:ℝ) ≤ m from Nat.cast_le.mpr hj) le_rfl)
        (mul_nonneg (by positivity) hL)
    _ = _ := by ring
  have hLp := (hComposition k j hj).1
  have hN : ‖V k l‖ = lpNorm (orderedDerivative l (g k)) 2 volume := by
    rw [Lp.norm_def,← eLpNorm_congr_ae (hVRep k l (hlen.symm ▸ hj)).symm,
      toReal_eLpNorm (hOrderMem k l (hlen.symm ▸ hj)).1]
  rw [hN]
  calc
    _ ≤ lpNorm (iteratedFDeriv ℝ j (g k)) 2 volume :=
      (lpNorm_mono_real hLp.norm (norm_coordinateJet_le_iteratedFDeriv (hGs k) j w)).trans_eq
        (lpNorm_norm hLp.1 2)
    _ ≤ _ := (hComposition k j hj).2
    _ ≤ ((m.factorial:ℝ)*(max 1 M)^m*J^(1/2:ℝ))*(((m+1:ℝ)*(3:ℝ)^m)*L) :=
      mul_le_mul hPrefactor hTerms (sum_nonneg fun _ _ => lpNorm_nonneg) (by positivity)
    _ = _ := by dsimp only [C]; ring

set_option maxHeartbeats 9000000 in
theorem fixedFlowComposition_labelTimeSobolevNorm {T : ℝ} (m : ℕ) (Y : ℝ → Space ≃ₜ Space)
    {d J M : ℝ} (hd : 0 < d) (hJ : 0 ≤ J)
    (hFlow : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (Y t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (Y t : Space → Space) x).det) ∧
      (volume : Measure Space).map (Y t) ≤ ENNReal.ofReal J • volume ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i (Y t : Space → Space) x‖ ≤ M^i)
    (U V : List Space → spaceFirstL2 T) (hU : HasSpatialWeakDerivativesTo m U)
    (hV : HasSpatialWeakDerivativesTo m V)
    (hRep : ∀ᵐ t ∂timeMeasure T, let S := slabSpatialSlices T
      (S.symm (V []) t : Space → Space) =ᵐ[volume] (S.symm (U []) t : Space → Space) ∘ Y t) :
    let C := ((m.factorial:ℝ)*(max 1 M)^m)*J^(1/2:ℝ)*((m+1:ℝ)*(3:ℝ)^m)
    labelTimeSobolevNorm V m ≤ (2:ℝ)^m*C*(3:ℝ)^(m+1)*labelTimeSobolevNorm U m := by
  intro C
  let S := slabSpatialSlices T
  let F := spatialWordTimeControl U m
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hF := spatialWordTimeControl_dominates U m
  have hUTime : HasTimeL2SpatialWeakDerivativesTo m (fun j => S.symm (U j)) := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [S,LinearIsometryEquiv.apply_symm_apply] using hU l e hl
  have hVTime : HasTimeL2SpatialWeakDerivativesTo m (fun j => S.symm (V j)) := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [S,LinearIsometryEquiv.apply_symm_apply] using hV l e hl
  have hVbound (j : ℕ) (hj : j ≤ m) (w : Fin j → Fin 3) :
      ‖V ((List.ofFn w).map axis)‖ ≤ C*‖F‖ := by
    rw [← S.symm.norm_map]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hFlow,hRep,hF,hUTime.coordinateSlices,hVTime.coordinateSlices]
      with t hY hRep hF hdu hdv
    let u (l : List Space) := coordinateJetEvaluation l (fun i => S.symm (U (i.map axis)) t)
    let v (l : List Space) := coordinateJetEvaluation l (fun i => S.symm (V (i.map axis)) t)
    have hu : HasSpatialWeakDerivativesTo m u :=
      fun l e hl => coordinateJetEvaluation_finiteWeakDerivative _ hdu l hl e
    have hv : HasSpatialWeakDerivativesTo m v :=
      fun l e hl => coordinateJetEvaluation_finiteWeakDerivative _ hdv l hl e
    have huEq (l : List (Fin 3)) : u (l.map axis) = S.symm (U (l.map axis)) t :=
      coordinateJetEvaluation_map_axis l _
    have hvEq (l : List (Fin 3)) : v (l.map axis) = S.symm (V (l.map axis)) t :=
      coordinateJetEvaluation_map_axis l _
    have hBase : (v [] : Space → Space) =ᵐ[volume] (u [] : Space → Space) ∘ (Y t) := by
      rw [show v [] = S.symm (V []) t from hvEq [],show u [] = S.symm (U []) t from huEq []]
      exact hRep
    rw [← hvEq (List.ofFn w),Real.norm_of_nonneg hF.1]
    apply fixedFlowComposition_slice_wordBound (Y t) hY.1 hd hJ hY.2.1 hY.2.2.1 hY.2.2.2 u v
      hu hv hBase hF.1 (j := j)
    · intro k hk
      simpa only [spatialWordMaximum,huEq] using hF.2 k hk
    · exact hj
  have hW : ∀ j ≤ m, spatialWordMaximum V j ≤ C*‖F‖ := fun j hj =>
    Finset.sup'_le _ _ fun w _ => hVbound j hj w
  have hFbound : ‖F‖ ≤ (3:ℝ)^(m+1)*labelTimeSobolevNorm U m :=
    norm_spatialWordTimeControl_le_of_wordMaximum U m (labelTimeSobolevNorm_nonneg U m)
      (fun _ hk => spatialWordMaximum_le_labelTimeSobolevNorm U hk)
  calc
    _ ≤ (2:ℝ)^m*(C*‖F‖) := labelTimeSobolevNorm_le_of_wordMaximum V m (by positivity) hW
    _ ≤ (2:ℝ)^m*(C*((3:ℝ)^(m+1)*labelTimeSobolevNorm U m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFbound hC) (by positivity)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
