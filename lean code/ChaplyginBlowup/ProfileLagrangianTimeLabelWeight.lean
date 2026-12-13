import ChaplyginBlowup.ProfileLagrangianTimePullbackWeight
import ChaplyginBlowup.ProfileForwardLabelCylinderWeight

/-! Move the original closed time and spatial-angle norm to the
forward label cylinder. Normalization is performed at the slice time
after taking the actual mixed derivative. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight

set_option maxHeartbeats 10200000 in
theorem exists_profile_lagrangianTimeJet_label_le_weight {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] : ∃ Cshift : ℝ, 0 < Cshift ∧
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
    ∀ j ≤ N, ∀ m,
      let U (y : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet transverseLabelAngleAxis q G j t m y.val
      MemLp U p ν ∧ lpNorm U p ν ≤
        (Cflow^(1/p).toReal*H' j)*weight m (A' j) (2*(ρ*((D+1)*(4*r' j)+2)*Real.exp (A' j))) := by
  obtain ⟨Cshift,hPositive,hPull⟩ := exists_profile_lagrangianTimeJet_physicalPullback_le_weight (E := E)
  refine ⟨Cshift,hPositive,?_⟩
  intro T ℓ a R Δ J A r ρ D θ C H hT p hp ha hR hA hr hρ hD hθ hθ₁ hC hH X Y v F I S Ω G B μ ν
    hX hY hv hF hPath hYX hXY t N q hDisp hDet hXJet hBJet hFJet A' r' K H' Cflow j hj
  let L (j : ℕ) (z : ℝ × (Space × ℝ)) :=
    iteratedDerivWithin j (fun s => G (s,(Y (z.1,z.2.1),z.2.2))) I z.1
  obtain ⟨_,hSmooth,_⟩ := profile_lagrangianTimeJet_pullback_recurrence hT X Y v F hX hY hv hF hPath hYX hXY
  let f (x : Space × ℝ) := L j (t,x)
  have hf : ContDiff ℝ ∞ f := contDiffOn_univ.mp ((hSmooth j).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  let d := transverseLabelAngleAxis
  have hSmul {g : Space × ℝ → E} (hg : ContDiff ℝ ∞ g) (m : ℕ) :
      (fun x => orderedWordJet d (fun y => q • g y) x m) = fun x => q • orderedWordJet d g x m := by
    funext x
    simpa only [one_smul,Pi.smul_apply] using congrFun (orderedWordJet_const_smul d q 1 hg m) x
  have hF₀ (m : ℕ) :
      let U (x : Space × ℝ) := orderedWordJet d (fun x => q • f x) x m
      MemLp U p μ ∧ lpNorm U p μ ≤ H' j*weight m (A' j) (r' j) := by
    have h := hPull hT hp hA hr hθ hθ₁ hC hH X Y v F hX hY hv hF hPath hYX hXY t N q hBJet hFJet j 0
      (by simpa only [Nat.add_zero] using hj) m
    change (let U (x : Space × ℝ) := q • orderedWordJet d (profileSlabTimeSlice T (L j) 0 t) x m
      MemLp U p μ ∧ lpNorm U p μ ≤ H' j*weight m (A' j) (r' j)) at h
    have hZero : profileSlabTimeSlice T (L j) 0 t = f := by
      funext x
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero,f]
    rw [hZero] at h
    dsimp only []
    rw [hSmul hf]
    exact h
  have hAj (j : ℕ) : A ≤ A' j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have h := hA.trans ih
      exact ih.trans (le_add_of_nonneg_right (by positivity))
  have hrj (j : ℕ) : 1 ≤ r' j := by
    induction j with
    | zero => exact hr
    | succ j ih => change 1 ≤ 8*r' j; linarith
  have hHj (j : ℕ) : 0 ≤ H' j := by
    induction j with
    | zero => exact hH
    | succ j ih =>
      have hRj : 0 ≤ r' j := zero_le_one.trans (hrj j)
      change 0 ≤ H' j*(1+(2:ℝ)^N*(3*C*K j))
      dsimp only [K]
      positivity
  have hXt : ContDiff ℝ ∞ (fun x => X (t,x)) := contDiffOn_univ.mp
    (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hYt : ContDiff ℝ 1 (fun x => Y (t,x)) := contDiffOn_univ.mp
    ((hY.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hXj (n : ℕ) (hn : 0 < n) (y : Space) :
      ‖iteratedFDeriv ℝ n (fun x => X (t,x)) y‖ ≤ D*weight n (A' j) ρ := by
    refine (hXJet n hn y).trans (mul_le_mul_of_nonneg_left ?_ hD)
    unfold weight
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hAj j) (by positivity))) (by positivity)
  obtain ⟨_,hLabel⟩ := profile_forwardLabel_orderedJet_le_weight (ℓ := ℓ) (a := a) (R := R)
    hXt hYt (hYX t) (hXY t) ha hR hDisp hDet (hA.trans (hAj j)) hρ (zero_le_one.trans (hrj j)) hD (hHj j)
    hXj (fun x => q • f x) (hf.const_smul q) hp hF₀
  have hRead : f ∘ Prod.map (fun x => X (t,x)) (id : ℝ → ℝ) = profileSlabTimeSlice T G j t := by
    funext x
    change iteratedDerivWithin j (fun s => G (s,(Y (t,X (t,x.1)),x.2))) I t = _
    rw [hYX t x.1]
    rfl
  have hScaledRead : (fun x => q • f x) ∘ Prod.map (fun x => X (t,x)) (id : ℝ → ℝ) =
      fun x => q • profileSlabTimeSlice T G j t x :=
    funext fun x => congrArg (q • ·) (congrFun hRead x)
  have hG : ContDiff ℝ ∞ (profileSlabTimeSlice T G j t) := by
    rw [← hRead]
    exact hf.comp ((hXt.comp contDiff_fst).prodMk contDiff_snd)
  intro m
  have h := hLabel m
  change (let U (y : transverseLabelAngleRegion ℓ) :=
      orderedWordJet d ((fun x => q • f x) ∘ Prod.map (fun x => X (t,x)) id) y.val m
    MemLp U p ν ∧ lpNorm U p ν ≤ _) at h
  rw [hScaledRead] at h
  have hEq := hSmul hG m
  have hSame : (fun y : transverseLabelAngleRegion ℓ =>
      orderedWordJet d (fun x => q • profileSlabTimeSlice T G j t x) y.val m) =
      fun y => profileSlabTimeWordJet d q G j t m y.val := by
    funext y
    exact congrFun hEq y.val
  simpa only [hSame] using h

end ChaplyginBlowup.Ray
