import ChaplyginBlowup.SeedParticleMaterialAcceleration
import ChaplyginBlowup.SeedPhysicalVelocityTimeJets
import ChaplyginBlowup.SeedPhysicalAdvectionClass

/-! All spatial orders of the material acceleration in the first line of
`eq:flow-time-chain`. The time derivative on the left is one-sided at
each endpoint of the same seed interval. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

private theorem weight_mono_parameters (m : ℕ) {A A' K K' : ℝ} (k : 0 ≤ K)
    (hK : K ≤ K') (hA : A ≤ A') : weight m A K ≤ weight m A' K' := by
  dsimp only [weight]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k hK m) (sq_nonneg _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (by positivity))) (Real.exp_pos _).le
    (mul_nonneg (pow_nonneg (k.trans hK) m) (sq_nonneg _))

private theorem closed_time_rate_smooth {T : ℝ} (hT : 0 < T) {f : Flow}
    (sm : ContDiffOn ℝ ∞ (Function.uncurry f.v) (Icc 0 T ×ˢ (univ : Set Space))) (t : Icc (0:ℝ) T) :
    ContDiff ℝ ∞ (fun x => derivWithin (fun s => f.v s x) (Icc 0 T) (t:ℝ)) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let u := Function.uncurry f.v
  let d (z : SpaceTime) := fderivWithin ℝ u S z (1,0)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sd : ContDiffOn ℝ ∞ d S := (sm.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have eq (x : Space) : derivWithin (fun s => f.v s x) I (t:ℝ) = d (t,x) := by
    have p : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I (t:ℝ) :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
    have embed : MapsTo (fun s : ℝ => (s,x)) I S := fun _ h => ⟨h,mem_univ _⟩
    have base : HasFDerivWithinAt u (fderivWithin ℝ u S (t,x)) S (t,x) :=
      ((sm.differentiableOn (by simp)) (t,x) ⟨t.property,mem_univ x⟩).hasFDerivWithinAt
    have fixed := HasFDerivWithinAt.comp_hasDerivWithinAt (l := u)
      (l' := fderivWithin ℝ u S (t,x)) (f := fun s : ℝ => (s,x)) (t:ℝ) base p embed
    change derivWithin (u ∘ (fun s : ℝ => (s,x))) I (t:ℝ) = fderivWithin ℝ u S (t,x) (1,0)
    exact fixed.derivWithin (uniqueDiffOn_Icc hT t t.property)
  change ContDiff ℝ ∞ (fun x => derivWithin (fun s => f.v s x) I (t:ℝ))
  simp_rw [eq]
  exact sd.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)

theorem physical_material_acceleration_class :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a R B : ℝ} {f : Flow}, 0 < T → 0 ≤ a →
    WeightedSeedStateClass f T a R B →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc (0:ℝ) T ×ˢ (univ : Set Space)) →
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    ∃ H K A : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ C*(1+B) ∧
      ∀ (t : Icc (0:ℝ) T) (m : ℕ),
        let J := iteratedFDeriv ℝ m (seedMaterialAcceleration T f t)
        MemLp J 2 ν ∧ lpNorm J 2 ν ≤ H*weight m A K ∧
          ∀ x, conjugatingWeight a R x*‖J x‖ ≤ H*weight m A K := by
  obtain ⟨c,cp,advection⟩ := physical_advection_class
  refine ⟨c+1,by linarith only [cp],?_⟩
  intro T a R B f hT ha state sm ν
  obtain ⟨H,K,A,hH,hK,hA,cost,timeJets⟩ := state.physical_velocity_time_jets hT sm
  obtain ⟨F,L,E,hF,hL,hE,price,spaceJets⟩ := advection ha state sm
  have hp := zero_lt_one.trans_le hH
  have fp := zero_lt_one.trans_le hF
  have kp := zero_lt_one.trans_le hK
  have lp := zero_lt_one.trans_le hL
  have hp' := zero_le_one.trans hH
  have fp' := zero_le_one.trans hF
  let cap := 2*H*F
  have hcap : 1 ≤ cap := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hH) hF
  have sumcap : H+F ≤ cap := by
    have h1 := le_mul_of_one_le_right hp' hF
    have h2 := le_mul_of_one_le_left fp' hH
    dsimp only [cap]
    linarith only [h1,h2]
  have logcap : Real.log cap + Real.log (K*L)+(A+E) ≤ (c+1)*(1+B) := by
    dsimp only [cap]
    rw [Real.log_mul (mul_pos (by norm_num) hp).ne' fp.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne', Real.log_mul kp.ne' lp.ne']
    have two : Real.log (2:ℝ) ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))).trans_eq (by norm_num)
    linarith only [cost,price,two]
  refine ⟨cap,K*L,A+E,hcap,one_le_mul_of_one_le_of_one_le hK hL,add_nonneg hA hE,logcap,?_⟩
  intro t m J
  let b (x : Space) := derivWithin (fun s => f.v s x) (Icc 0 T) (t:ℝ)
  let p (x : Space) := fderiv ℝ (f.v t) x (f.v t x)
  let Db := iteratedFDeriv ℝ m b
  let Dp := iteratedFDeriv ℝ m p
  let W := weight m (A+E) (K*L)
  have wpos : 0 ≤ W := by dsimp only [W,weight]; positivity
  have w₁ : weight m A K ≤ W := weight_mono_parameters m kp.le (le_mul_of_one_le_right kp.le hL)
    (le_add_of_nonneg_right hE)
  have w₂ : weight m E L ≤ W := weight_mono_parameters m lp.le (le_mul_of_one_le_left lp.le hK)
    (le_add_of_nonneg_left hA)
  have d₁ : MemLp Db 2 ν ∧ lpNorm Db 2 ν ≤ H*weight m A K ∧
      ∀ x, conjugatingWeight a R x*‖Db x‖ ≤ H*weight m A K := by
    simpa only [Db,b,show (1 : Fin 3).val = 1 from rfl,iteratedDerivWithin_one,weight,mul_assoc]
      using timeJets 1 m t
  have d₂ : MemLp Dp 2 ν ∧ lpNorm Dp 2 ν ≤ F*weight m E L ∧
      ∀ x, conjugatingWeight a R x*‖Dp x‖ ≤ F*weight m E L := spaceJets t m
  have sb : ContDiff ℝ ∞ b := closed_time_rate_smooth hT sm.fst t
  have sv : ContDiff ℝ ∞ (f.v t) := sm.fst.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun x : Space => ⟨t.property,mem_univ x⟩)
  have sp : ContDiff ℝ ∞ p := (sv.fderiv_right (m := ∞) (by simp)).clm_apply sv
  have eq : J = Db+Dp := iteratedFDeriv_add (contDiff_infty.mp sb m) (contDiff_infty.mp sp m)
  have addCap : H*weight m A K+F*weight m E L ≤ cap*W := calc
    _ ≤ H*W+F*W := add_le_add (mul_le_mul_of_nonneg_left w₁ hp') (mul_le_mul_of_nonneg_left w₂ fp')
    _ = (H+F)*W := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right sumcap wpos
  rw [eq]
  refine ⟨d₁.1.add d₂.1,(lpNorm_add_le d₁.1 (by norm_num)).trans ((add_le_add d₁.2.1 d₂.2.1).trans addCap),?_⟩
  intro x
  calc
    _ ≤ conjugatingWeight a R x*(‖Db x‖+‖Dp x‖) := mul_le_mul_of_nonneg_left
      (norm_add_le (Db x) (Dp x)) (conjugatingWeight_pos a R x).le
    _ = _ := mul_add _ _ _
    _ ≤ _ := (add_le_add (d₁.2.2 x) (d₂.2.2 x)).trans addCap

end ChaplyginBlowup.Seed
