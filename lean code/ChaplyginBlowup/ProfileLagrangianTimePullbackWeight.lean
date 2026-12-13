import ChaplyginBlowup.ProfileLagrangianTimePullback
import ChaplyginBlowup.ProfileTransportFiniteMixedGrades
import ChaplyginBlowup.ProfileTransportEvaluationWeight
import ChaplyginBlowup.ProfileCylinderMeasure
import ChaplyginBlowup.ProfileMixedWordBilinearWeight

/-! Bound the time jets of the actual label pullback in physical
coordinates, before the last spatial change of variables. The scalar
comparison factor belongs to the readout time of the completed jet. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight

set_option maxHeartbeats 6800000 in
theorem exists_profile_lagrangianTimeJet_physicalPullback_le_weight {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T a R A r θ C H : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p),
    0 ≤ A → 1 ≤ r → 0 < θ → θ ≤ 1 → 0 ≤ C → 0 ≤ H →
    ∀ (X Y v : SpaceTime → Space) (F : ℝ × (Space × ℝ) → E),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := I ×ˢ (univ : Set (Space × ℝ))
    let G (z : ℝ × (Space × ℝ)) := F (z.1,(X (z.1,z.2.1),z.2.2))
    let L (j : ℕ) (z : ℝ × (Space × ℝ)) :=
      iteratedDerivWithin j (fun s => G (s,(Y (z.1,z.2.1),z.2.2))) I z.1
    let B (z : ℝ × (Space × ℝ)) : Space × ℝ := (-v (z.1,z.2.1),0)
    let μ := profileCylinderMeasure a R
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ F Ω →
    (∀ (t : I) y, HasDerivWithinAt (fun s => X (s,y)) (v (t,X (t,y))) I (t:ℝ)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    ∀ (t : I) (N : ℕ) (q : ℝ),
    (∀ k < N, ∀ m x, ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T B k t) x m‖ ≤
      C*weight m A r) →
    (∀ k ≤ N, ∀ m, let J := profileSlabTimeWordJet transverseLabelAngleAxis q F k t m
      MemLp J p μ ∧ lpNorm J p μ ≤ H*weight m A r) →
    let A' : ℕ → ℝ := Nat.rec A (fun _ b => b+θ*(1+b))
    let r' : ℕ → ℝ := Nat.rec r (fun _ s => 8*s)
    let K (j : ℕ) := 4*r' j*Real.exp (Cshift*(1+A' j)*2^16*(θ⁻¹)^15)
    let H' : ℕ → ℝ := Nat.rec H (fun j h => h*(1+(2:ℝ)^N*(3*C*K j)))
    ∀ j k, j+k ≤ N → ∀ m, let J := profileSlabTimeWordJet transverseLabelAngleAxis q (L j) k t m
      MemLp J p μ ∧ lpNorm J p μ ≤ H' j*weight m (A' j) (r' j) := by
  obtain ⟨Cshift,hCshift,hBound⟩ := exists_profile_transport_finiteMixedGrades_le_weight (E := E)
  refine ⟨Cshift,hCshift,?_⟩
  intro T a R A r θ C H hT p hp hA hr hθ hθ₁ hC hH X Y v F I S Ω G L B μ hX hY hv hF hPath hYX hXY
    t N q hBJet hFJet A' r' K H'
  have hVel : ContDiffOn ℝ ∞ B Ω := by
    let toSpaceTime (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
    have hTo : ContDiff ℝ ∞ toSpaceTime := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    exact ((hv.comp hTo.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)).neg).prodMk contDiffOn_const
  obtain ⟨hZero,hSmooth,hStep⟩ := profile_lagrangianTimeJet_pullback_recurrence hT X Y v F hX hY hv hF hPath hYX hXY
  have hRec (j : ℕ) : EqOn (L (j+1)) (fun z => derivWithin (fun s => L j (s,z.2)) I z.1 -
      (ContinuousLinearMap.apply ℝ E) (B z) (fderiv ℝ (fun x => L j (z.1,x)) z.2)) Ω := by
    intro z hz
    have h := hStep j hz
    change L (j+1) z = derivWithin (fun s => L j (s,z.2)) I z.1 +
      fderiv ℝ (fun x => L j (z.1,x)) z.2 (v (z.1,z.2.1),0) at h
    change L (j+1) z = derivWithin (fun s => L j (s,z.2)) I z.1 -
      fderiv ℝ (fun x => L j (z.1,x)) z.2 (-v (z.1,z.2.1),0)
    rw [show ((-v (z.1,z.2.1),0):Space × ℝ) = -((v (z.1,z.2.1),0):Space × ℝ) by simp,
      map_neg,sub_neg_eq_add]
    exact h
  have hEvaluation (k : ℕ) (hk : k < N) (m : ℕ) (x : Space × ℝ) :=
    (norm_transportEvaluation_timeJet_le (E := E) hT isOpen_univ hVel t k m x (mem_univ x)).trans (hBJet k hk m x)
  have hBase (k : ℕ) (hk : k ≤ N) (m : ℕ) :
      let J := profileSlabTimeWordJet transverseLabelAngleAxis q (L 0) k t m
      MemLp J p μ ∧ lpNorm J p μ ≤ H*weight m A r := by
    have hEq : profileSlabTimeSlice T (L 0) k t = profileSlabTimeSlice T F k t := by
      funext x
      exact iteratedDerivWithin_congr (fun s hs => hZero (show (s,x) ∈ Ω from ⟨hs,mem_univ _⟩)) t.property
    change (let J (x : Space × ℝ) :=
        q • orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (L 0) k t) x m
      MemLp J p μ ∧ lpNorm J p μ ≤ H*weight m A r)
    rw [hEq]
    exact hFJet k hk m
  exact hBound (ν := μ) hp hT isOpen_univ id continuous_id (fun _ => mem_univ _) L B N t q
    hA hr hθ hθ₁ hC hH (fun j _ => hSmooth j) hVel (fun j _ => hRec j) hEvaluation hBase

end ChaplyginBlowup.Ray
