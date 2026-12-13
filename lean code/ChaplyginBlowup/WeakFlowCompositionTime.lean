import ChaplyginBlowup.WeakFlowComposition
import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import ChaplyginBlowup.SpatialSobolevEndpointNorm
import ChaplyginBlowup.SpatialWordTimeControl

/-! The same flow composition bound on the space-time Sobolev data.
The high flow norm multiplies the low norm of the field. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 17000000 in
theorem exists_weakFlowComposition_timeTame :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (m : ℕ), 3 ≤ m →
    ∀ (Y : ℝ → Space ≃ₜ Space) {d J K H M : ℝ}, 0 < d → 1 ≤ J → 1 ≤ K → 0 < H → 0 ≤ M →
    (∀ᵐ t ∂timeMeasure T, let W (x : Space) := Y t x-x
      ContDiff ℝ ∞ (Y t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (Y t : Space → Space) x).det) ∧
      (volume : Measure Space).map (Y t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (Y t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (Y t : Space → Space) x‖ ≤ M^j) ∧
      (∀ j ≤ m-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ m-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ H) →
    ∀ (U V : List Space → TimeL2 T SpatialL2),
      HasTimeL2SpatialWeakDerivativesTo m U → HasTimeL2SpatialWeakDerivativesTo m V →
      (∀ᵐ t ∂timeMeasure T,
        (V [] t : Space → Space) =ᵐ[volume] (U [] t : Space → Space) ∘ (Y t)) →
    ∀ (u₀ u₁ : TimeL2 T ℝ),
      (∀ᵐ t ∂timeMeasure T, 0 ≤ u₀ t ∧ ∀ j ≤ 3, spatialWordMaximum (fun l => U l t) j ≤ u₀ t) →
      (∀ᵐ t ∂timeMeasure T, 0 ≤ u₁ t ∧ ∀ j ≤ m, spatialWordMaximum (fun l => U l t) j ≤ u₁ t) →
    let r := m-1
    let A := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^r)*max 1 ‖spatialOperatorEntries‖
    let N := (univ : Finset (OrderedFinpartition m)).filter (fun c => 2 ≤ c.length)
    let B := (N.card:ℝ)*(J^(1/2:ℝ)*A^(m+1)*(2*(r:ℝ))^((r:ℝ)^2/2)*K^m)
    ∀ I : Fin m → Fin 3,
      ‖V ((List.ofFn I).map axis)‖ ≤ 2*(C*(1+B)*H*‖u₀‖+B*(3:ℝ)^m*‖u₁‖) := by
  obtain ⟨C,hC,hEst⟩ := exists_weakFlowComposition_tame
  refine ⟨C,hC,?_⟩
  intro T m hm Y d J K H M hd hJ hK hH hM hGeom U V hU hV hEq u₀ u₁ h₀ h₁ r A N B I
  let a := C*(1+B)*H
  let b := B*(3:ℝ)^m
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB : 0 ≤ B := by dsimp only [B,A]; positivity
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hC.le (by linarith only [hB])) hH.le
  have hb : 0 ≤ b := mul_nonneg hB (by positivity)
  apply norm_timeL2_le_of_tame_timeSlices (V ((List.ofFn I).map axis)) u₀ u₁
    (by norm_num : (0:ℝ) ≤ 2) hb ha (h₀.mono fun _ ht => ht.1) (h₁.mono fun _ ht => ht.1)
  filter_upwards [hGeom,hU.coordinateSlices,hV.coordinateSlices,hEq,h₀,h₁]
    with t hGeomₜ hUₜ hVₜ hEqₜ h₀ₜ h₁ₜ
  obtain ⟨hY,hDet,hMap,hYK,hYM,hMem,hNorm⟩ := hGeomₜ
  let u (l : List Space) := coordinateJetEvaluation l (fun j => U (j.map axis) t)
  let v (l : List Space) := coordinateJetEvaluation l (fun j => V (j.map axis) t)
  have hu : HasSpatialWeakDerivativesTo m u := fun l e hl =>
    coordinateJetEvaluation_finiteWeakDerivative _ hUₜ l hl e
  have hv : HasSpatialWeakDerivativesTo m v := fun l e hl =>
    coordinateJetEvaluation_finiteWeakDerivative _ hVₜ l hl e
  have huEq (l : List (Fin 3)) : u (l.map axis) = U (l.map axis) t := coordinateJetEvaluation_map_axis l _
  have hvEq (l : List (Fin 3)) : v (l.map axis) = V (l.map axis) t := coordinateJetEvaluation_map_axis l _
  have hWord (j : ℕ) : spatialWordMaximum u j = spatialWordMaximum (fun l => U l t) j := by
    simp only [spatialWordMaximum,huEq]
  have hBase : (v [] : Space → Space) =ᵐ[volume] (u [] : Space → Space) ∘ (Y t) := by
    rw [show v [] = V [] t from hvEq [],show u [] = U [] t from huEq []]
    exact hEqₜ
  have hSlice : ‖V ((List.ofFn I).map axis) t‖ ≤ a*u₀ t+b*u₁ t := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let e := ε/(a+1)
    have he : 0 < e := div_pos hε (by linarith only [ha])
    have hTame := hEst m hm (Y t) hY hd hJ hK hH hM hDet hMap hYK hYM hMem hNorm
      u v hu hv hBase (add_pos_of_nonneg_of_pos h₀ₜ.1 he) h₁ₜ.1
      (fun j hj => (hWord j).le.trans ((h₀ₜ.2 j hj).trans (le_add_of_nonneg_right he.le)))
      (fun j hj => (hWord j).le.trans (h₁ₜ.2 j hj))
    have hVbd : spatialWordMaximum v m ≤ C*(u₀ t+e)*H+
        B*((3:ℝ)^m*u₁ t+C*(u₀ t+e)*H) := hTame
    have hδ : a*e ≤ ε := by
      calc
        _ ≤ (a+1)*e := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le
        _ = ε := by
          dsimp only [e]
          field_simp [ne_of_gt (show 0 < a+1 by linarith only [ha])]
    calc
      ‖V ((List.ofFn I).map axis) t‖ ≤ spatialWordMaximum v m := by
        rw [← hvEq (List.ofFn I)]
        exact norm_weakWord_le_maximum v I
      _ ≤ _ := hVbd
      _ = a*u₀ t+b*u₁ t+a*e := by dsimp only [a,b]; ring
      _ ≤ _ := add_le_add le_rfl hδ
  refine hSlice.trans ?_
  rw [two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

set_option maxHeartbeats 16000000 in
theorem exists_tame_flowComposition_timeSobolev_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} {b m : ℕ}, 3 ≤ b → b ≤ m →
    ∀ (Y : ℝ → Space ≃ₜ Space) {d J K H M : ℝ}, 0 < d → 1 ≤ J → 1 ≤ K → 0 < H → 0 ≤ M →
    (∀ᵐ t ∂timeMeasure T, let W (x : Space) := Y t x-x
      ContDiff ℝ ∞ (Y t : Space → Space) ∧
      (∀ x, d ≤ (fderiv ℝ (Y t : Space → Space) x).det) ∧
      (volume : Measure Space).map (Y t) ≤ ENNReal.ofReal J • volume ∧
      (∀ x, ‖fderiv ℝ (Y t : Space → Space) x‖ ≤ K ∧ ‖fderiv ℝ W x‖ ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (Y t : Space → Space) x‖ ≤ M^j) ∧
      (∀ j ≤ m-1, MemLp (iteratedFDeriv ℝ (j+1) W) 2 (volume : Measure Space)) ∧
      ∀ j ≤ m-1, lpNorm (iteratedFDeriv ℝ (j+1) W) 2 volume ≤ H) →
    ∀ (U V : List Space → TimeL2 T SpatialL2),
      HasTimeL2SpatialWeakDerivativesTo m U → HasTimeL2SpatialWeakDerivativesTo m V →
      (∀ᵐ t ∂timeMeasure T,
        (V [] t : Space → Space) =ᵐ[volume] (U [] t : Space → Space) ∘ (Y t)) →
    let F (j : ℕ) := labelTimeSobolevNorm (fun l => slabSpatialSlices T (U l)) j
    let r := m-1
    let A := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^r)*max 1 ‖spatialOperatorEntries‖
    let N := (univ : Finset (OrderedFinpartition m)).filter (fun c => 2 ≤ c.length)
    let B := (N.card:ℝ)*(J^(1/2:ℝ)*A^(m+1)*(2*(r:ℝ))^((r:ℝ)^2/2)*K^m)
    labelTimeSobolevNorm (fun l => slabSpatialSlices T (V l)) m ≤
      (2:ℝ)^m*(Real.sqrt (d⁻¹)*F m+
        2*(C*(1+B)*H*((3:ℝ)^(b+1)*F b)+B*(3:ℝ)^m*((3:ℝ)^(m+1)*F m))) := by
  obtain ⟨C,hC,hFlow⟩ := exists_weakFlowComposition_timeTame
  refine ⟨C,hC,?_⟩
  intro T b m hb hbm Y d J K H M hd hJ hK hH hM hGeom U V hU hV hRep F r A N B
  let u₀ := timeSpatialWordControl U b
  let u₁ := timeSpatialWordControl U m
  have hNorm (j : ℕ) : 0 ≤ F j := labelTimeSobolevNorm_nonneg _ _
  have hWord (j k : ℕ) (hk : k ≤ j) (I : Fin k → Fin 3) :
      ‖U ((List.ofFn I).map axis)‖ ≤ F j := by
    let W (l : List Space) := slabSpatialSlices T (U l)
    have h := (norm_weakWord_le_maximum W I).trans (spatialWordMaximum_le_labelTimeSobolevNorm W hk)
    simpa only [W,F,LinearIsometryEquiv.norm_map] using h
  have h₀ : ‖u₀‖ ≤ (3:ℝ)^(b+1)*F b :=
    norm_timeSpatialWordControl_le_of_wordNorm U b (hNorm b) (fun k hk I => hWord b k hk I)
  have h₁ : ‖u₁‖ ≤ (3:ℝ)^(m+1)*F m :=
    norm_timeSpatialWordControl_le_of_wordNorm U m (hNorm m) (fun k hk I => hWord m k hk I)
  have hZ : ‖U []‖ ≤ F m := by
    let I : Fin 0 → Fin 3 := Fin.elim0
    have h := hWord m 0 (Nat.zero_le _) I
    have hn : (List.ofFn I).map axis = [] :=
      List.eq_nil_of_length_eq_zero (by simp only [List.length_map,List.length_ofFn])
    simpa only [hn] using h
  have hLow := timeSpatialWordControl_dominates U b
  have hHigh := timeSpatialWordControl_dominates U m
  have hTop := hFlow m (hb.trans hbm) Y hd hJ hK hH hM hGeom U V hU hV hRep u₀ u₁
    (hLow.mono fun _ h => ⟨h.1,fun j hj => h.2 j (hj.trans hb)⟩) hHigh
  have hB : 0 ≤ B := by dsimp only [B,A]; positivity
  let D := 2*(C*(1+B)*H*((3:ℝ)^(b+1)*F b)+B*(3:ℝ)^m*((3:ℝ)^(m+1)*F m))
  have hD : 0 ≤ D := by
    have hFb := hNorm b
    have hFm := hNorm m
    dsimp only [D]
    positivity
  have hComp := labelTimeSobolevNorm_le_of_flowComposition_bounds hd hD m Y
    (hGeom.mono fun _ h => ⟨h.1,h.2.1⟩) U V hV hRep (fun I => (hTop I).trans (by
      change 2*(C*(1+B)*H*‖u₀‖+B*(3:ℝ)^m*‖u₁‖) ≤ D
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h₀ (by positivity)) (mul_le_mul_of_nonneg_left h₁ (by positivity)))
        (by norm_num)))
  exact hComp.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hZ (Real.sqrt_nonneg _)) le_rfl) (by positivity))

end ChaplyginBlowup.Acoustic
