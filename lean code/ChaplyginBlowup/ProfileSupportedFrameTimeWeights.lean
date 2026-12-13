import ChaplyginBlowup.ProfileTimeProductWeight
import ChaplyginBlowup.ProfileClosedSlabZeroExtension
import ChaplyginBlowup.TransversePhysicalForcingMemLp
import Mathlib.Data.Nat.Choose.Sum

/-! Multiply the actual frame by its normalized amplitude on the label
chart, and extend precisely that supported profile by zero. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 17800000 in
theorem profile_supported_frameTimeJets_le_weight {T ℓ a R : ℝ} (hT : 0 < T)
    {O : Set (Space × ℝ)} {K : Set Space} (hO : IsOpen O) (hK : IsClosed K)
    (hKO : K ×ˢ (univ : Set ℝ) ⊆ O) (hRegion : transverseLabelAngleRegion ℓ ⊆ O)
    (B : ℝ × (Space × ℝ) → E →L[ℝ] V) (W : ℝ × (Space × ℝ) → E)
    (N : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) {A s C H : ℝ}
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hC : 0 ≤ C) (hH : 0 ≤ H) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ O
    let F (z : ℝ × (Space × ℝ)) := B z (W z)
    ContDiffOn ℝ ∞ B S → ContDiffOn ℝ ∞ W S →
    (∀ (t : I) (z : Space × ℝ), z ∈ O → z.1 ∉ K → F (t,z) = 0) →
    let bJ (j : ℕ) (z : Space × ℝ) := iteratedDerivWithin j (fun r => B (r,z)) I t
    let wJ (j : ℕ) (z : Space × ℝ) := iteratedDerivWithin j (fun r => W (r,z)) I t
    let ν := transverseWeightedLabelAngleMeasure ℓ a R
    (∀ j ≤ N, ∀ m (z : transverseLabelAngleRegion ℓ),
      ‖orderedWordJet transverseLabelAngleAxis (bJ j) (z:Space × ℝ) m‖ ≤ C*weight m A s) →
    (∀ j ≤ N, ∀ m, let jet (z : transverseLabelAngleRegion ℓ) :=
      q • orderedWordJet transverseLabelAngleAxis (wJ j) (z:Space × ℝ) m
      MemLp jet p ν ∧ lpNorm jet p ν ≤ H*weight m A s) →
    let U := ((univ : Set ℝ) ×ˢ O).indicator F
    let uJ (j : ℕ) (z : Space × ℝ) := iteratedDerivWithin j (fun r => U (r,z)) I t
    ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set (Space × ℝ))) ∧
    (∀ (τ : I) (z : Space × ℝ), z.1 ∉ K → U (τ,z) = 0) ∧
    ∀ j ≤ N, ∀ m, let jet (z : transverseLabelAngleRegion ℓ) :=
      q • orderedWordJet transverseLabelAngleAxis (uJ j) (z:Space × ℝ) m
      MemLp jet p ν ∧ lpNorm jet p ν ≤ ((2:ℝ)^N*(3*C*H))*weight m A s := by
  intro I S F hB hW hZero bJ wJ ν hCoeff hNorm U uJ
  have hF : ContDiffOn ℝ ∞ F S := hB.clm_apply hW
  let rate (z : ℝ × (Space × ℝ)) := derivWithin (fun r => F (r,z.2)) I z.1
  have hRate (r : ℝ) (hr : r ∈ I) (z : Space × ℝ) (hz : z ∈ O) :
      HasDerivWithinAt (fun s => F (s,z)) (rate (r,z)) I r := by
    have hFs : ContDiffOn ℝ ∞ (fun s => F (s,z)) I :=
      hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => ⟨hs,hz⟩)
    exact ((hFs.differentiableOn (by simp)) r hr).hasDerivWithinAt
  obtain ⟨hSmooth,_,_,hJets⟩ := profile_zeroExtension_on_closedSlab hO (hK.prod isClosed_univ) hKO F rate hF
    (fun τ hτ z hz hKz => hZero ⟨τ,hτ⟩ z hz (fun h => hKz ⟨h,mem_univ _⟩)) hRate
  refine ⟨hSmooth,?_,?_⟩
  · intro τ z hKz
    simpa only [iteratedDerivWithin_zero] using (hJets 0 τ τ.property).2 z (fun h => hKz h.1)
  · intro j hj m
    let vJ (z : Space × ℝ) := iteratedDerivWithin j (fun r => F (r,z)) I t
    have hJ : EqOn (uJ j) vJ O := (hJets j t t.property).1
    have hEq : (fun z : transverseLabelAngleRegion ℓ => q • orderedWordJet transverseLabelAngleAxis (uJ j) (z:Space × ℝ) m) =
        fun z : transverseLabelAngleRegion ℓ => q • orderedWordJet transverseLabelAngleAxis vJ (z:Space × ℝ) m := by
      funext z
      congr 1
      apply PiLp.ext
      intro u
      exact orderedDerivative_congr hO (List.ofFn (transverseLabelAngleAxis ∘ u)) hJ (hRegion z.property)
    rw [hEq]
    obtain ⟨hMem,hL⟩ := profile_timeProduct_le_weight (ν := ν) hp hT hO Subtype.val continuous_subtype_val
      (fun z : transverseLabelAngleRegion ℓ => hRegion z.property) transverseLabelAngleAxis B W j t q
      (fun _ => C) (fun _ => H) hA hs (fun _ _ => hC) (fun _ _ => hH) hB hW
      (fun k hk => hCoeff k (hk.trans hj)) (fun k hk => hNorm k (hk.trans hj)) m
    have hChoose : (∑ k ∈ range (j+1), (j.choose k:ℝ)) = (2:ℝ)^j := by
      exact_mod_cast Nat.sum_range_choose j
    refine ⟨hMem,hL.trans (mul_le_mul_of_nonneg_right ?_ (by unfold weight; positivity))⟩
    rw [← sum_mul,hChoose]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)

end ChaplyginBlowup.Ray
