import ChaplyginBlowup.ProfileLagrangianTimeLabelWeight

/-! A single label weight for the finitely many closed time grades
of the pulled-back physical source. The measure and the normalization
scalar at the slice time are those of the original pullback. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight

set_option maxHeartbeats 4000000 in
theorem exists_profile_lagrangianTimeJet_uniformLabel_le_weight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T ℓ a R Δ J A r ρ D θ C H : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p),
    0 ≤ a → 0 < R → 0 ≤ A → 1 ≤ r → 1 ≤ ρ → 0 ≤ D → 0 < θ → θ ≤ 1 → 0 ≤ C → 0 ≤ H →
    ∀ (X Y v : SpaceTime → Space) (F : ℝ × (Space × ℝ) → E),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := I ×ˢ (univ : Set (Space × ℝ))
    let G (z : ℝ × (Space × ℝ)) := F (z.1,(X (z.1,z.2.1),z.2.2))
    let B (z : ℝ × (Space × ℝ)) : Space × ℝ := (-v (z.1,z.2.1),0)
    let μ := profileCylinderMeasure a R
    let ν := transverseWeightedLabelAngleMeasure ℓ a R
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ F Ω →
    (∀ (t : I) y, HasDerivWithinAt (fun s => X (s,y)) (v (t,X (t,y))) I (t:ℝ)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    ∀ (t : I) (N : ℕ) (q : ℝ),
    (∀ x, ‖Y (t,x)-x‖ ≤ Δ) → (∀ x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ J) →
    (∀ n > 0, ∀ y, ‖iteratedFDeriv ℝ n (fun x => X (t,x)) y‖ ≤ D*weight n A ρ) →
    (∀ k < N, ∀ m x, ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T B k t) x m‖ ≤
      C*weight m A r) →
    (∀ k ≤ N, ∀ m, let U := profileSlabTimeWordJet transverseLabelAngleAxis q F k t m
      MemLp U p μ ∧ lpNorm U p μ ≤ H*weight m A r) →
    let A' : ℕ → ℝ := Nat.rec A (fun _ b => b+θ*(1+b))
    let r' : ℕ → ℝ := Nat.rec r (fun _ s => 8*s)
    let K (j : ℕ) := 4*r' j*Real.exp (Cshift*(1+A' j)*2^16*(θ⁻¹)^15)
    let H' : ℕ → ℝ := Nat.rec H (fun j h => h*(1+(2:ℝ)^N*(3*C*K j)))
    let Cflow := (1+Δ/R)^(2*a)*J
    let ρj (j : ℕ) := 2*(ρ*((D+1)*(4*r' j)+2)*Real.exp (A' j))
    let ρmax := ∑ j ∈ range (N+1), ρj j
    let Hmax := Cflow^(1/p).toReal * ∑ j ∈ range (N+1), H' j
    0 ≤ ρmax ∧ 0 ≤ Hmax ∧ ∀ j ≤ N, ∀ m,
      let U (y : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet transverseLabelAngleAxis q G j t m y.val
      MemLp U p ν ∧ lpNorm U p ν ≤ Hmax*weight m (A' N) ρmax := by
  obtain ⟨Cshift,hCshift,hPull⟩ := exists_profile_lagrangianTimeJet_label_le_weight (E := E)
  refine ⟨Cshift,hCshift,?_⟩
  intro T ℓ a R Δ J A r ρ D θ C H hT p hp ha hR hA hr hρ hD hθ hθ₁ hC hH X Y v F
    I S Ω G B μ ν hX hY hv hF hPath hYX hXY t N q hDisp hDet hXJet hBJet hFJet
    A' r' K H' Cflow ρj ρmax Hmax
  have hA' (j : ℕ) : 0 ≤ A' j := by
    induction j with
    | zero => exact hA
    | succ j ih =>
      change 0 ≤ A' j + θ * (1+A' j)
      positivity
  have hAmono : Monotone A' := monotone_nat_of_le_succ fun j => by
    change A' j ≤ A' j + θ * (1+A' j)
    have := hA' j
    exact le_add_of_nonneg_right (by positivity)
  have hr' (j : ℕ) : 0 ≤ r' j := by
    induction j with
    | zero => exact zero_le_one.trans hr
    | succ j ih =>
      change 0 ≤ 8 * r' j
      positivity
  have hρj (j : ℕ) : 0 ≤ ρj j := by
    have := hr' j
    dsimp only [ρj]
    positivity
  have hH' (j : ℕ) : 0 ≤ H' j := by
    induction j with
    | zero => exact hH
    | succ j ih =>
      have := hr' j
      change 0 ≤ H' j * (1+(2:ℝ)^N*(3*C*K j))
      dsimp only [K]
      positivity
  have hΔ : 0 ≤ Δ := (norm_nonneg _).trans (hDisp 0)
  have hJ : 0 ≤ J := (abs_nonneg _).trans (hDet 0)
  have hFlow : 0 ≤ Cflow ^ (1/p).toReal := by
    dsimp only [Cflow]
    positivity
  have hρmax : 0 ≤ ρmax := sum_nonneg (fun j _ => hρj j)
  refine ⟨hρmax,mul_nonneg hFlow (sum_nonneg fun j _ => hH' j),?_⟩
  intro j hj m U
  obtain ⟨hMem,hBound⟩ := hPull hT hp ha hR hA hr hρ hD hθ hθ₁ hC hH X Y v F
    hX hY hv hF hPath hYX hXY t N q hDisp hDet hXJet hBJet hFJet j hj m
  have hj' : j ∈ range (N+1) := mem_range.mpr (Nat.lt_succ_of_le hj)
  have hRad : ρj j ≤ ρmax := single_le_sum (fun i _ => hρj i) hj'
  have hAmp : H' j ≤ ∑ i ∈ range (N+1), H' i := single_le_sum (fun i _ => hH' i) hj'
  have hWeight : weight m (A' j) (ρj j) ≤ weight m (A' N) ρmax := by
    unfold weight
    have := hρj j
    have := hAmono hj
    gcongr
  exact ⟨hMem,hBound.trans (mul_le_mul (mul_le_mul_of_nonneg_left hAmp hFlow) hWeight
    (by have := hρj j; unfold weight; positivity)
    (mul_nonneg hFlow (sum_nonneg fun i _ => hH' i)))⟩

end ChaplyginBlowup.Ray
