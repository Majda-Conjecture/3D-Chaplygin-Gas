import ChaplyginBlowup.ProfileGeometryTotalJetReadout
import ChaplyginBlowup.SoundProfilePhaseCoefficientMixedWeight
import ChaplyginBlowup.SoundProfileMeanInverseBaseBudget

/-! Phase data for the packet residual on the original closed slab.
Only positive spatial derivatives of the graph are needed, since the
transported phase need not be bounded at spatial infinity. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

private theorem norm_iteratedFDeriv_id_succ_le_one (x : Space) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (id : Space → Space) x‖ ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (id : Space → Space) =
      fun _ => ContinuousLinearMap.id ℝ Space from funext (fun _ => fderiv_id),iteratedFDeriv_succ_const]
    simp

set_option maxHeartbeats 10000000 in
/-- The positive graph derivatives and both cylinder arrays refer to the
same transported phase, including its closed-time rate. -/
theorem closedPacketPhaseGraph_words_of_closed_phase
    {T A r : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hr : 1 ≤ r) {N : ℕ}
    (φ ψ : SpaceTime → ℝ) (m : SpaceTime → Space) (H Hψ : ℕ → ℝ)
    (hH : ∀ j, 0 ≤ H j) (hHψ : ∀ j, 0 ≤ Hψ j) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let toCov : Space →L[ℝ] (Space →L[ℝ] ℝ) :=
      (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    let χ (z : ℝ × (Space × ℝ)) := fderivWithin ℝ φ S (z.1,z.2.1) (1,0)
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ ψ S →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) (toCov (m (t,x))) x) →
    EqOn (fun z => fderivWithin ℝ φ S z (1,0)) ψ S →
    ProfileTotalJetBound T m N 0 A r H → ProfileTotalJetBound T ψ N 0 A r Hψ →
    (∀ (t : I) n, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ (1+‖toCov‖*H 0)*weight n A r) ∧
    (∀ (t : I) j, j ≤ N → ∀ l x,
      ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profilePhaseDirection m) j t) x l‖ ≤
        H j*weight (l+j) A (2*r)) ∧
    (∀ (t : I) j, j ≤ N → ∀ l x,
      ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T χ j t) x l‖ ≤
        Hψ j*weight (l+j) A (2*r)) := by
  intro I S toCov χ sφ sm sψ grad rate normalWords timeWords
  have hr₀ := zero_le_one.trans hr
  have hCov : 0 ≤ ‖toCov‖ := norm_nonneg toCov
  refine ⟨?_,?_,?_⟩
  · intro t n hn x
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let f : Space → ℝ := fun y => φ (t,y)
    let b : Space → Space := fun y => m (t,y)
    have sf : ContDiff ℝ ∞ f := sφ.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun y => ⟨t.property,mem_univ y⟩)
    have sb : ContDiff ℝ ∞ b := sm.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun y => ⟨t.property,mem_univ y⟩)
    have db : fderiv ℝ f = toCov ∘ b := funext fun y => (grad t y).fderiv
    have slice : profileSlabTimeSlice T m 0 t = b := by
      funext y
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero,b]
    have size : ‖iteratedFDeriv ℝ k b x‖ ≤ H 0*weight k A r := by
      simpa only [slice,Nat.add_zero] using normalWords t 0 (Nat.zero_le N) x k
    have cap : ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ (‖toCov‖*H 0)*weight (k+1) A r := by
      rw [← norm_iteratedFDeriv_fderiv, db]
      calc
        _ ≤ ‖toCov‖*‖iteratedFDeriv ℝ k b x‖ :=
          toCov.norm_iteratedFDeriv_comp_left sb.contDiffAt (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
        _ ≤ ‖toCov‖*(H 0*weight k A r) := mul_le_mul_of_nonneg_left size hCov
        _ = (‖toCov‖*H 0)*weight k A r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (weight_mono_order hA hr (Nat.le_succ _))
          (mul_nonneg hCov (hH 0))
    have hw : 1 ≤ weight (k+1) A r := by
      simpa [weight] using weight_mono_order hA hr (Nat.zero_le (k+1))
    have hc : 0 ≤ ‖toCov‖*H 0 := mul_nonneg hCov (hH 0)
    change ‖iteratedFDeriv ℝ (k+1) (fun y => ((id : Space → Space) y,f y)) x‖ ≤ _
    rw [iteratedFDeriv_prodMk (contDiff_id (𝕜 := ℝ) (E := Space)).contDiffAt sf.contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl (k+1)),ContinuousMultilinearMap.opNorm_prod]
    apply max_le
    · exact (norm_iteratedFDeriv_id_succ_le_one x k).trans
        (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hc) hw)
    · exact cap.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hw))
  · intro t j hj l x
    have read : profileSlabTimeSlice T (profilePhaseDirection m) j t =
        (fun y : Space × ℝ => iteratedDerivWithin j (fun s => m (s,y.1)) I (t:ℝ)) := by
      funext y
      rfl
    rw [read]
    simpa only [Nat.add_zero] using normalWords.labelAngleLift hT hr₀ hH sm t j hj x l
  · intro t j hj l x
    have read : profileSlabTimeSlice T χ j t =
        (fun y : Space × ℝ => iteratedDerivWithin j (fun s => ψ (s,y.1)) I (t:ℝ)) := by
      funext y
      exact iteratedDerivWithin_congr (fun q hq => rate ⟨hq,mem_univ y.1⟩) t.property
    rw [read]
    simpa only [Nat.add_zero] using timeWords.labelAngleLift hT hr₀ hHψ sψ t j hj x l

end ChaplyginBlowup.Acoustic
