import ChaplyginBlowup.PiolaFiniteCommutatorSlices
import ChaplyginBlowup.SpatialOperatorEntries
import ChaplyginBlowup.SoundJetFormula
import ChaplyginBlowup.WeakSobolevCommutatorSum
import ChaplyginBlowup.FiniteCoordinateWeakJets
import ChaplyginBlowup.SpatialWordTimeControl
import ChaplyginBlowup.SmoothSpatialWeakJets

/-! Use the Sobolev commutator estimate for the actual finite-order
Piola products. The preceding differentiated solution supplies the
required field regularity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 23000000 in
/-- The high coefficient norm multiplies only the fixed-order field.
Higher coefficient derivatives are used on their actual L² product domains. -/
theorem exists_tame_finitePiolaCommutator_norm_of_predecessor :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T : ℝ} (n : ℕ) (I : List (Fin 3)) (b : ℕ),
    let m := I.length
    let l := I.map axis
    m ≤ n → 4 ≤ b → b < m →
    ∀ (C C₀ : List Space → SpaceTime → Space →L[ℝ] Space)
      (hC : FinitePiolaSpatialCoefficients T n C)
      (u : List Space → spaceFirstL2 T)
      (hu : HasSpatialWeakDerivativesTo (m-1) u)
      {B₀ B₁ : ℝ},
      0 < B₀ → 0 ≤ B₁ →
      let _Q := (slabSpatialSlices T).symm
      let a (t : ℝ) (j : List Space) (x : Space) := spatialOperatorEntries (C₀ j (t,x))
      let u₀ := spatialWordTimeControl u b
      let u₁ := spatialWordTimeControl u (m-1)
      (∀ᵐ t ∂timeMeasure T,
        (∀ j ≠ [], ∀ x, C₀ j (t,x) = C j (t,x)) ∧
        (∀ j, ContDiff ℝ ∞ (a t j)) ∧
        (∀ j (e : Space) x, fderiv ℝ (a t j) x e = a t (e::j) x) ∧
        (∀ j : List Space, j.length ≤ m → MemLp (a t j) 2 (volume : Measure Space)) ∧
        (∀ J : List (Fin 3), J.length ≤ b → lpNorm (a t (J.map axis)) 2 volume ≤ B₀) ∧
        ∀ J : List (Fin 3), J.length ≤ m → lpNorm (a t (J.map axis)) 2 volume ≤ B₁) →
      ‖spatialProductCommutator (fun j => piolaSlabProduct (C j)) u l‖ ≤
        K*(2:ℝ)^m*(B₁*‖u₀‖+B₀*‖u₁‖) := by
  obtain ⟨D,hD,hBound⟩ := exists_multiplierCommutator_wordSum_bound
    (K := SpatialMatrixEntries) (L := Space) (E := Space)
  let K := D*(‖spatialMatrixAction‖+1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro T n I b m l hI hb hbm C C₀ hC u hu B₀ B₁ hB₀ hB₁ Q a u₀ u₁ hTime
  let V := spatialProductCommutator (fun j => piolaSlabProduct (C j)) u l
  have hl : l.length ≤ n := by simpa only [l,List.length_map] using hI
  have hV := hC.commutator_slices_ae (hb.trans (hbm.le.trans hI)) u hu l
    (by simpa only [l,List.length_map,m] using (show I.length ≤ I.length-1+1 by omega)) hl
  have hUp₀ := spatialWordTimeControl_dominates u b
  have hUp₁ := spatialWordTimeControl_dominates u (m-1)
  apply norm_spaceFirstL2_le_of_tame_timeSlices V u₀ u₁ (by positivity : 0 ≤ K*(2:ℝ)^m)
    hB₀.le hB₁ (hUp₀.mono fun _ h => h.1) (hUp₁.mono fun _ h => h.1)
  filter_upwards [hTime,hV,hUp₀,hUp₁,ae_coordinateWord_weakDerivative_slices hu] with t ht hVal hU₀ hU₁ hCoord
  obtain ⟨hSame,hSmooth,hDer,hLp,hLowB₀,hHighB₀⟩ := ht
  obtain ⟨ht₀,hLowU⟩ := hU₀
  obtain ⟨ht₁,hHighU⟩ := hU₁
  let B (j : List Space) : HilbertSpatialL2 SpatialMatrixEntries :=
    if hj : j.length ≤ m then (hLp j hj).toLp (a t j) else 0
  have hRep (j : List Space) (hj : j.length ≤ m) : (B j : Space → SpatialMatrixEntries) =ᵐ[volume] a t j := by
    simpa only [B,dif_pos hj] using (hLp j hj).coeFn_toLp
  have hWB (j : List Space) (hj : j.length < m) (e : Space) :
      IsSpatialWeakDerivative e (B j) (B (e::j)) := by
    apply spatialWeakDerivative_of_differentiable_ae ((hSmooth j).differentiable (by simp)) e (hRep j hj.le)
    refine (hRep (e::j) (by simpa only [List.length_cons,Nat.succ_le_iff] using hj)).mono ?_
    intro x hx
    simpa only [hDer] using hx
  have hMax (k : ℕ) (hk : k ≤ m) {Q₀ : ℝ}
      (hWords : ∀ J : List (Fin 3), J.length = k → lpNorm (a t (J.map axis)) 2 volume ≤ Q₀) :
      spatialWordMaximum B k ≤ Q₀ := by
    unfold spatialWordMaximum
    apply Finset.sup'_le
    intro J _
    let w := List.ofFn J
    have hw : w.length = k := List.length_ofFn
    have hl : (w.map axis).length ≤ m := by simpa only [List.length_map,hw] using hk
    change ‖B (w.map axis)‖ ≤ Q₀
    rw [Lp.norm_def,eLpNorm_congr_ae (hRep _ hl),toReal_eLpNorm (hLp _ hl).1]
    exact hWords w hw
  have hLowB (k : ℕ) (hk : k ≤ b) : spatialWordMaximum B k ≤ B₀ :=
    hMax k (hk.trans hbm.le) (fun J hJ => hLowB₀ J (hJ.symm ▸ hk))
  have hHighB (k : ℕ) (hk : k ≤ m) : spatialWordMaximum B k ≤ B₁ :=
    hMax k hk (fun J hJ => hHighB₀ J (hJ.symm ▸ hk))
  let raw (j : List Space) := Q (u j) t
  let U (j : List Space) := coordinateJetEvaluation j (fun w : List (Fin 3) => raw (w.map axis))
  have hAxis (w : List (Fin 3)) : U (w.map axis) = raw (w.map axis) :=
    coordinateJetEvaluation_map_axis w _
  have hWord (k : ℕ) : spatialWordMaximum U k = spatialWordMaximum raw k := by
    simp only [spatialWordMaximum,hAxis]
  have hWU (w : List Space) (hw : w.length < m-1) (e : Space) :
      IsSpatialWeakDerivative e (U w) (U (e::w)) := by
    apply coordinateJetEvaluation_weakDerivative_of_length
    intro j hj i
    exact hCoord j (by omega) i
  let F : Space → Space := ((commutatorPartitions I).map (fun p x =>
    spatialMatrixAction (a t (p.1.map axis) x) (U (p.2.map axis) x))).sum
  have hEq : (Q V t : Space → Space) =ᵐ[volume] F := by
    filter_upwards [hVal] with x hx
    rw [hx]
    unfold F
    have hParts : commutatorPartitions l =
        (commutatorPartitions I).map (fun p => (p.1.map axis,p.2.map axis)) := by
      simpa only [l] using commutatorPartitions_map_eq axis I
    let term (p : List (Fin 3) × List (Fin 3)) (x : Space) :=
      spatialMatrixAction (a t (p.1.map axis) x) (U (p.2.map axis) x)
    have he (s : List (List (Fin 3) × List (Fin 3))) :
        (s.map term).sum x = (s.map (fun p => term p x)).sum := by
      induction s with
      | nil => rfl
      | cons p s ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]
    change _ = ((commutatorPartitions I).map term).sum x
    rw [hParts,List.map_map,he]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hp₁ : p.1 ≠ [] := by
      have hFilter := (List.mem_filter.mp hp).2
      intro hnil
      simp [hnil] at hFilter
    have he : p.1.map axis ≠ [] := by
      intro hnil
      exact hp₁ (List.map_eq_nil_iff.mp hnil)
    change C (p.1.map axis) (t,x) (Q (u (p.2.map axis)) t x) =
      spatialMatrixAction (spatialOperatorEntries (C₀ (p.1.map axis) (t,x)))
        (U (p.2.map axis) x)
    rw [spatialMatrixAction_entries_apply,hSame (p.1.map axis) he x,hAxis]
  let scale := K*(2:ℝ)^m
  have hSlice (δ : ℝ) (hδ : 0 < δ) :
      ‖Q V t‖ ≤ scale*max (B₁*(u₀ t+δ)) (B₀*u₁ t) := by
    have hPos : 0 < u₀ t+δ := add_pos_of_nonneg_of_pos ht₀ hδ
    have hTame := hBound (a t) B U hSmooth (fun j i x => hDer j (axis i) x) I b hb hbm hRep hWB hWU
      hB₀ hPos hLowB (fun j hj => (hWord j).trans_le ((hLowU j hj).trans (le_add_of_nonneg_right hδ.le)))
      hHighB (fun j hj => (hWord j).trans_le (hHighU j hj)) spatialMatrixAction
    change MemLp F 2 (volume : Measure Space) ∧ lpNorm F 2 volume ≤
      (2:ℝ)^m*(D*‖spatialMatrixAction‖*max (B₁*(u₀ t+δ)) (B₀*u₁ t)) at hTame
    rw [Lp.norm_def,eLpNorm_congr_ae hEq,toReal_eLpNorm hTame.1.1]
    refine hTame.2.trans ?_
    have hN : 0 ≤ max (B₁*(u₀ t+δ)) (B₀*u₁ t) :=
      (mul_nonneg hB₁ hPos.le).trans (le_max_left ..)
    calc
      _ ≤ (2:ℝ)^m*(K*max (B₁*(u₀ t+δ)) (B₀*u₁ t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hD.le) hN) (by positivity)
      _ = _ := by dsimp only [scale]; ring
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hProd : Tendsto (fun j => B₁*(u₀ t+δ j)) atTop (𝓝 (B₁*u₀ t)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := u₀ t)).add hδ).const_mul B₁
  have hLim : Tendsto (fun j => scale*max (B₁*(u₀ t+δ j)) (B₀*u₁ t)) atTop
      (𝓝 (scale*max (B₁*u₀ t) (B₀*u₁ t))) :=
    (hProd.max tendsto_const_nhds).const_mul scale
  exact ge_of_tendsto' hLim (fun j => hSlice (δ j) (by dsimp only [δ]; positivity))

end ChaplyginBlowup.Acoustic
