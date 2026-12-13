import ChaplyginBlowup.SeedPreparedSoundAllTime
import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! The transported phase and the exact parent have first physical jets
bounded independently of the Mach number, the spatial scale and the cutoff. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem closed_seed_time_space_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : SpaceTime →L[ℝ] E) :
    ‖L‖ ≤ ‖L (1,0)‖ + ‖L.comp (inr ℝ ℝ Space)‖ := by
  let J := L.comp (inr ℝ ℝ Space)
  apply opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  have e : v = v.1 • ((1,0):SpaceTime)+(0,v.2) := by ext <;> simp
  have lin : L v = v.1 • L (1,0)+J v.2 := by
    conv_lhs => rw [e,map_add,map_smul]
    rfl
  rw [lin,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  · exact (J.le_opNorm v.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

private theorem seed_field_first_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {f : SpaceTime → E} (sm : DifferentiableOn ℝ f (I ×ˢ (univ : Set Space)))
    {z : SpaceTime} (hz : z.1 ∈ I) {a b : ℝ}
    (t : ‖fderivWithin ℝ f (I ×ˢ (univ : Set Space)) z (1,0)‖ ≤ a)
    (space : ∀ i, ‖fderiv ℝ (fun x => f (z.1,x)) z.2 (axis i)‖ ≤ b) :
    ‖fderivWithin ℝ f (I ×ˢ (univ : Set Space)) z‖ ≤ a+3*b := by
  apply (closed_seed_time_space_norm _).trans
  apply add_le_add t
  rw [← fderiv_spaceSlice sm hz z.2]
  exact (opNorm_le_sum_axis _).trans ((Finset.sum_le_sum (fun i _ => space i)).trans_eq (by simp))

set_option maxHeartbeats 2500000 in
theorem PreparedFiniteSeedHistory.parent_phase_first_derivatives
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ∀ z ∈ S, ‖W z‖ ≤ H ∧ ‖fderivWithin ℝ W S z‖ ≤ H ∧ ‖fderivWithin ℝ φ S z‖ ≤ H := by
  obtain ⟨Hv,Dv,pv,dv,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨Hc,Dc,pc,dc,sound⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let A₀ := max 1 (max Hv Hc)
  let A₁ := max (Hv+3*(Hv*Dv)) (Hc+3*(Hc*Dc))
  let F := Real.sqrt P
  let Bφ := F*Hv+F
  let H := max A₀ (max A₁ Bφ)
  refine ⟨H,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro X τ μ ht hm hu N w φ m a P₂ V K data S W z hz
  let t : Icc (0:ℝ) (τ/μ) := ⟨z.1,hz.1⟩
  let v (y : SpaceTime) := w.v y.1 y.2
  let c (y : SpaceTime) := (w.ρ y.1 y.2)⁻¹
  have vel := velocity ht hm hu data t
  have snd := (sound ht hm hu data).2.2 t
  have sq1 : μ^2 ≤ 1 := pow_le_one₀ hm.le hu
  have sv : ‖v z‖ ≤ Hv := (show ‖v z‖ ≤ Hv*μ by
    simpa [v,t,orderedDerivative,orderedDerivativeWithin] using vel 0 (by decide) [] z.2).trans
    (mul_le_of_le_one_right pv.le hu)
  have sc : ‖c z‖ ≤ Hc := by
    have value := (snd.2 0 (by decide)).1 [] z.2
    simpa [c,t,orderedDerivative,orderedDerivativeWithin] using value
  have both := data
  obtain ⟨_,_,_,_,_,_,sW,sφ,_,_,_,_,normal,_,_,_,_,_,_,_,_,norms,_⟩ := both
  have diff := sW.differentiableOn (by simp)
  have vd : ‖fderivWithin ℝ v S z‖ ≤ Hv+3*(Hv*Dv) := by
    apply seed_field_first_derivative diff.fst hz.1
    · have g := vel 1 le_rfl [] z.2
      exact (show ‖fderivWithin ℝ v S z (1,0)‖ ≤ Hv*μ^2 by
        simpa [v,t,orderedDerivative,orderedDerivativeWithin] using g).trans (mul_le_of_le_one_right pv.le sq1)
    · intro i
      have g := vel 0 (by decide) [i] z.2
      exact (show ‖fderiv ℝ (fun x => v (z.1,x)) z.2 (axis i)‖ ≤ (Hv*μ)*Dv by
        simpa [v,t,orderedDerivative,orderedDerivativeWithin,directional] using g).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pv.le hu) dv.le)
  have cd : ‖fderivWithin ℝ c S z‖ ≤ Hc+3*(Hc*Dc) := by
    apply seed_field_first_derivative diff.snd hz.1
    · exact (show ‖fderivWithin ℝ c S z (1,0)‖ ≤ Hc*μ^2 by
        simpa [c,t,orderedDerivativeWithin,orderedDerivative] using (snd.2 1 le_rfl).1 [] z.2).trans
        (mul_le_of_le_one_right pc.le sq1)
    · intro i
      simpa [c,t,orderedDerivativeWithin,orderedDerivative,directional] using (snd.2 0 (by decide)).1 [i] z.2
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc (div_pos ht hm)).prod uniqueDiffOn_univ
  let L := fderivWithin ℝ φ S z
  let J := L.comp (inr ℝ ℝ Space)
  have phase := normal z hz
  have jnorm : ‖J‖ ≤ F := by
    have rep : J = (toDual ℝ Space) (m z) := by
      rw [phase.1,toDual_gradient]
      exact (fderiv_spaceSlice (sφ.differentiableOn (by simp)) hz.1 z.2).symm
    rw [rep,LinearIsometryEquiv.norm_map]
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (norms z hz).2)).mpr (norms z hz).2
  have trans : L (1,0) = -J (v z) := by
    apply eq_neg_of_add_eq_zero_left
    change L ((1,0):SpaceTime) + L (0,v z) = 0
    rw [← map_add]
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using phase.2.2
  have phit : ‖L (1,0)‖ ≤ F*Hv := by
    rw [trans,norm_neg]
    exact (J.le_opNorm _).trans (mul_le_mul jnorm sv (norm_nonneg _) (Real.sqrt_nonneg _))
  have wp : fderivWithin ℝ W S z = (fderivWithin ℝ v S z).prod (fderivWithin ℝ c S z) :=
    (((diff.fst z hz).hasFDerivWithinAt).prodMk (diff.snd z hz).hasFDerivWithinAt).fderivWithin (unique z hz)
  refine ⟨(max_le_max sv sc).trans ((le_max_right _ _).trans (le_max_left _ _)),?_,?_⟩
  · rw [wp]
    apply le_trans _ ((le_max_left A₁ Bφ).trans (le_max_right A₀ _))
    apply opNorm_le_bound _ ((norm_nonneg _).trans (vd.trans (le_max_left _ _)))
    intro h
    exact max_le ( ((fderivWithin ℝ v S z).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (vd.trans (le_max_left _ _)) (norm_nonneg _))) (
      ((fderivWithin ℝ c S z).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (cd.trans (le_max_right _ _)) (norm_nonneg _)))
  · exact (closed_seed_time_space_norm L).trans ((add_le_add phit jnorm).trans
      ((le_max_right A₁ Bφ).trans (le_max_right A₀ _)))

end ChaplyginBlowup.Seed
