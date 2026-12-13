import ChaplyginBlowup.PreparedPacketClosedFlowFromProfiles

/-! First-order inputs for the packet lift come from the original phase
and transverse polarization, with the same fixed-order profile budget. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped NNReal

namespace ChaplyginBlowup.Acoustic
open Seed

/-- The physical first profile is transverse to the advected phase.
After pullback by the original parent flow it is transverse to the fixed
label covector, including on the two endpoint slices. -/
theorem preparedPacket_pulled_firstProfile_transverse {T : ℝ}
    (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space)
    (flow : ClosedSlabFlowRegularity T (fun z => Φ z.1 z.2) v)
    (φ : SpaceTime → ℝ) (m : SpaceTime → Space) (l : Space →L[ℝ] ℝ)
    (V : ℕ → SoundProfile)
    (diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (Φ t : Space → Space))
    (phase : ∀ t ∈ Icc 0 T, ∀ y, φ (t,Φ t y) = l y)
    (phaseDeriv : ∀ t ∈ Icc 0 T, ∀ y, HasFDerivAt (fun x => φ (t,x)) (innerSL ℝ (m (t,y))) y)
    (perp : ∀ t ∈ Icc 0 T, ∀ x θ, inner ℝ (m (t,x)) (V 1 ((t,x),θ)).fst = 0) :
    ∀ t ∈ Icc 0 T, ∀ q, l (seedPulledProfileVelocity (fun z => Φ z.1 z.2) V 1 t q) = 0 := by
  intro t ht q
  let X : SpaceTime → Space := fun z => Φ z.1 z.2
  let p := (V 1 ((t,X (t,q.1)),q.2)).fst
  let J := velocityJacobian X (t,q.1)
  let P := inverseFlowJacobian X (t,q.1)
  let M := innerSL ℝ (m (t,X (t,q.1)))
  have chain : HasFDerivAt ((fun x => φ (t,x)) ∘ Φ t) (M.comp J) q.1 :=
    (phaseDeriv t ht (Φ t q.1)).comp q.1 (diff t ht q.1).hasFDerivAt
  rw [show (fun x => φ (t,x)) ∘ Φ t = l from funext (phase t ht)] at chain
  have read : l = M.comp J := l.hasFDerivAt.unique chain
  have undo : J (P p) = p :=
    congrArg (fun A : Space →L[ℝ] Space => A p)
      (Ring.mul_inverse_cancel J (flow.jacobian_isUnit ⟨t,ht⟩ q.1))
  change l (P p) = 0
  calc
    l (P p) = M (J (P p)) := congrArg (fun A : Space →L[ℝ] ℝ => A (P p)) read
    _ = M p := congrArg M undo
    _ = 0 := perp t ht (Φ t q.1) q.2

/-- Pay the fixed first-order lifted rate using one finite profile
constant. The distortion cost only sees this constant multiplied by
the length of the closed interval. -/
theorem preparedPacket_profileFlow_budgets {T freq : ℝ}
    (hT : 0 ≤ T) (hf : 1 ≤ freq) (N : ℕ) (J Q C₁ C₃ : ℝ≥0) :
    let D := Q+J*max 1 J
    let rate := 2*freq⁻¹*((D*C₁:ℝ≥0):ℝ)+
      ((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*((D*C₃:ℝ≥0):ℝ)
    let A := T*(2*((D*C₁:ℝ≥0):ℝ)+((Finset.Icc 3 N).card:ℝ)*((D*C₃:ℝ≥0):ℝ))
    let K := max 1 (J*Real.toNNReal (1+freq*(rate*T)*Real.exp 1))
    A ≤ freq → rate*T ≤ 1 ∧
      (K:ℝ) ≤ max 1 ((J:ℝ)*(1+A*Real.exp 1)) := by
  intro D rate A K pay
  have hf0 := zero_lt_one.trans_le hf
  have hf1 : freq⁻¹ ≤ 1 := (inv_le_one₀ hf0).mpr hf
  have rateEq :
      freq*rate = 2*((D*C₁:ℝ≥0):ℝ)+
        ((Finset.Icc 3 N).card:ℝ)*freq⁻¹*((D*C₃:ℝ≥0):ℝ) := by
    dsimp only [rate]
    field_simp [hf0.ne']
  have bound : freq*(rate*T) ≤ A := calc
    _ = T*(freq*rate) := by ring
    _ ≤ A := by
      rw [rateEq]
      apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hT
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hf1 (by positivity)).trans_eq (mul_one _)) (by positivity)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have small : rate*T ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hf0).mp
    simpa only [mul_comm freq (rate*T),one_mul,mul_one] using (bound.trans pay)
  refine ⟨small,?_⟩
  have non : 0 ≤ 1+A*Real.exp 1 := by positivity
  have convert : K ≤ max 1 (J*Real.toNNReal (1+A*Real.exp 1)) :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (Real.toNNReal_mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right bound (Real.exp_nonneg _))))
      J.coe_nonneg)
  simpa only [NNReal.coe_max, NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ non]
    using (NNReal.coe_le_coe.mpr convert)

end ChaplyginBlowup.Acoustic
