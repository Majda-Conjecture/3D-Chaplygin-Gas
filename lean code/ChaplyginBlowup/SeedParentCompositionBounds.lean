import ChaplyginBlowup.SeedTwoTimeFlowSpatialDerivativeClass
import ChaplyginBlowup.FlowPartitionWeightedSlice

/-! The composition estimate of the supplement on the initialized
particle map. The physical velocity and material acceleration use this
same estimate. Low orders use the Jacobian, and the higher-order
composition places one factor in weighted L². -/
noncomputable section
open Set Filter Function MeasureTheory Finset ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxHeartbeats 10000000 in
theorem parent_composition_spatial_bounds {T a R B Bflow speed H L A : ℝ} {f : Flow}
    (ht : 0 < T) (ha : 0 ≤ a) (hu : a ≤ 3/2) (hr : 1 ≤ R) (sp : 0 ≤ speed)
    (state : WeightedSeedStateClass f T a R B) (flow : HasSeedFlowDistortion f T Bflow)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)))
    (cap : ∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed)
    (field : Icc (0:ℝ) T → Space → Space) (regularF : ∀ t, ContDiff ℝ ∞ (field t))
    (oneH : 1 ≤ H) (oneL : 1 ≤ L) (nonA : 0 ≤ A)
    (data : ∀ (t : Icc (0:ℝ) T) (m : ℕ), let D := iteratedFDeriv ℝ m (field t)
      let ν := densityMeasure fun x => conjugatingWeight a R x^2
      MemLp D 2 ν ∧ lpNorm D 2 ν ≤ H*weight m A L ∧ ∀ x, conjugatingWeight a R x*‖D x‖ ≤ H*weight m A L) :
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) (Icc 0 T) (t:ℝ)) →
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let radius := (1+speed*T/R)^a
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ∃ K : ℝ, 1 ≤ K ∧ Real.log K ≤ Bflow ∧ ∀ (t : I) (r : ℕ),
      let m := r-1
      let J := (1+speed*T/R)^(2*a)*(6*K^3)
      let U := 1+K
      let G := H*weight 1 A L
      let size := H*weight r A L
      let W := (r.factorial:ℝ)^2*Real.exp (40*C*(r:ℝ)^16)
      let C₀ := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
      let N := (univ : Finset (OrderedFinpartition r)).filter fun p => 2 ≤ p.length
      MemLp (iteratedFDeriv ℝ r (field t ∘ (Φ t : Space → Space))) 2 ν ∧ lpNorm (iteratedFDeriv ℝ r (field t ∘ (Φ t : Space → Space))) 2 ν ≤
        if r ≤ 1 then 2*K*J^(1/2:ℝ)*size else
          G*W+(N.card:ℝ)*(J^(1/2:ℝ)*C₀^(r+1)*(2*(m:ℝ)+|a|/R)^((m:ℝ)^2/2)*U^r)*(size+G*W) := by
  intro Φ start ode I ν D radius C
  obtain ⟨_,_,_,_,_,_,_,displ⟩ :=
    corrected_seed_two_time_spatial_class ht ha hu hr sp state smooth cap flow Φ start ode
  obtain ⟨Ψ,sx,sy,_,_,_,_,unique⟩ := exists_smooth_particles_on_corrected_state ht ha sp state smooth.fst cap
  have same (t : I) : Φ t = Ψ t := unique Φ start ode t.property
  have sxΦ : ContDiffOn ℝ ∞ (fun q : SpaceTime => Φ q.1 q.2) (I ×ˢ (univ : Set Space)) :=
    sx.congr (fun q hq => congrArg (fun Z : Space ≃ₜ Space => Z q.2) (same ⟨q.1,hq.1⟩))
  have syΦ : ContDiffOn ℝ ∞ (fun q : SpaceTime => (Φ q.1).symm q.2) (I ×ˢ (univ : Set Space)) :=
    sy.congr (fun q hq => congrArg (fun Z : Space ≃ₜ Space => Z.symm q.2) (same ⟨q.1,hq.1⟩))
  obtain ⟨K,oneK,priceK,both,inv⟩ := seed_jacobians_of_same_newton_velocity ha state smooth.fst flow Φ sxΦ syΦ start ode
  have rp := zero_lt_one.trans_le hr
  have hp := zero_lt_one.trans_le oneH
  have lp := zero_lt_one.trans_le oneL
  have firstWeight : 0 < H*weight 1 A L := by unfold weight; positivity
  have rising {i r : ℕ} (h : i ≤ r) : weight i A L ≤ weight r A L := by
    have fact : (i.factorial:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le h
    unfold weight
    exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ oneL h)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) fact 2) (sq_nonneg _) (pow_nonneg lp.le _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr h) 16) nonA)) (Real.exp_pos _).le (by positivity)
  refine ⟨K,oneK,priceK,?_⟩
  intro t r m J U G size W C₀ N
  let F := field t
  let X : Space → Space := Φ t
  let Y : Space → Space := (Φ t).symm
  let diff (x : Space) := X x - x
  have sF : ContDiff ℝ ∞ F := regularF t
  have sX : ContDiff ℝ ∞ X := sxΦ.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun x : Space => ⟨t.property,mem_univ x⟩)
  have sY : ContDiff ℝ ∞ Y := syΦ.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun x : Space => ⟨t.property,mem_univ x⟩)
  have initialized (x : Space) : (Φ 0).symm x = x :=
    (start ((Φ 0).symm x)).symm.trans ((Φ 0).apply_symm_apply x)
  have dX (x : Space) : ‖fderiv ℝ X x‖ ≤ K := (both t x).1
  have dW (x : Space) : ‖fderiv ℝ diff x‖ ≤ U := by
    have h : HasFDerivAt diff (fderiv ℝ X x-ContinuousLinearMap.id ℝ Space) x :=
      (sX.differentiable (by simp) x).hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) x)
    rw [h.fderiv]
    exact (norm_sub_le _ _).trans ((add_le_add (dX x) ContinuousLinearMap.norm_id_le).trans_eq (add_comm _ _))
  have dF (x : Space) : ‖fderiv ℝ F x‖ ≤ G := by
    have χ : 1 ≤ conjugatingWeight a R x :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    have low := (data t 1).2.2 x
    rw [norm_iteratedFDeriv_one] at low
    exact (le_mul_of_one_le_left (norm_nonneg _) χ).trans low
  have move (x : Space) : ‖X x-x‖ ≤ speed*T := by
    have d := Ray.particleFlow_displacement_le (v := Function.uncurry f.v)
      (X := fun q => Φ q.1 q.2) (fun s hs => ode ⟨s,hs⟩) (fun s hs => cap ⟨s,hs⟩)
      (show (0:ℝ) ∈ I from ⟨le_rfl,ht.le⟩) t.property x
    change ‖X x-Φ 0 x‖ ≤ speed*|(t:ℝ)-0| at d
    rw [start x,sub_zero,abs_of_nonneg t.property.1] at d
    exact d.trans (mul_le_mul_of_nonneg_left t.property.2 sp)
  have invMove (x : Space) : ‖Y x-x‖ ≤ speed*T := by
    have d := move (Y x)
    rw [show X (Y x)=x from (Φ t).apply_symm_apply x,norm_sub_rev] at d
    exact d
  have det (x : Space) : |(fderiv ℝ Y x).det| ≤ 6*K^3 :=
    (abs_det_spaceMap_le _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (inv t x) 3) (by norm_num))
  have map : ν.map X ≤ ENNReal.ofReal J • ν := map_conjugatingWeight_le_of_inverse
    (Φ t).continuous (sY.of_le (by simp)) (Φ t).apply_symm_apply (Φ t).symm_apply_apply ha rp invMove det
  have j₁ : 1 ≤ J := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (mul_nonneg sp ht.le) rp.le)) (by positivity))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ oneK))
  have hsize : 0 ≤ size := by dsimp only [size,weight]; positivity
  have k₀ := zero_le_one.trans oneK
  have j₀ := zero_le_one.trans j₁
  have jac₀ : 0 ≤ J^(1/2:ℝ) := Real.rpow_nonneg j₀ _
  by_cases low : r ≤ 1
  · rw [if_pos low]
    have first (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) (x : Space) : ‖iteratedFDeriv ℝ i X x‖ ≤ K^i := by
      obtain rfl : i = 1 := by omega
      simpa only [norm_iteratedFDeriv_one,pow_one] using dX x
    obtain ⟨member,estimate⟩ := weighted_lpNorm_iteratedFDeriv_comp_of_map_le sX sF j₀ k₀ map r first
      (fun i _ => (data t i).1)
    have count : ((r+1:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show r+1 ≤ 2 by omega)
    have mass : (∑ i : Fin (r+1), lpNorm (iteratedFDeriv ℝ i.val F) 2 ν) ≤ 2*size := calc
      _ ≤ ∑ _i : Fin (r+1), size := Finset.sum_le_sum fun i _ =>
        (data t i.val).2.1.trans (mul_le_mul_of_nonneg_left (rising (Nat.le_of_lt_succ i.isLt)) hp.le)
      _ = ((r+1:ℕ):ℝ)*size := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right count hsize
    have factors : (r.factorial:ℝ)*K^r ≤ K := by
      interval_cases r <;> simp [oneK]
    have mass₀ : 0 ≤ ∑ i : Fin (r+1), lpNorm (iteratedFDeriv ℝ i.val F) 2 ν :=
      Finset.sum_nonneg fun i _ => lpNorm_nonneg
    exact ⟨member,estimate.trans ((mul_le_mul (mul_le_mul_of_nonneg_right factors jac₀) mass mass₀
      (mul_nonneg k₀ jac₀)).trans_eq (by ring))⟩
  rw [if_neg low]
  have ord : 2 ≤ r := by omega
  have high (j : ℕ) (hj : j ≤ m) :
      MemLp (iteratedFDeriv ℝ (j+1) F) 2 ν ∧ MemLp (iteratedFDeriv ℝ (j+1) diff) 2 ν ∧
      lpNorm (iteratedFDeriv ℝ (j+1) F) 2 ν ≤ size ∧ lpNorm (iteratedFDeriv ℝ (j+1) diff) 2 ν ≤ W := by
    have jr : j < r := by dsimp only [m] at hj; omega
    let zeroT : I := ⟨0,le_rfl,ht.le⟩
    have d := displ r ord ⟨j,jr⟩ zeroT t
    change MemLp (iteratedFDeriv ℝ (j+1) (fun x => Φ t ((Φ 0).symm x)-x)) 2 ν ∧
      lpNorm (iteratedFDeriv ℝ (j+1) (fun x => Φ t ((Φ 0).symm x)-x)) 2 ν ≤ W at d
    simp_rw [initialized] at d
    have y := data t (j+1)
    exact ⟨y.1,d.1,y.2.1.trans (mul_le_mul_of_nonneg_left (rising jr) hp.le),d.2⟩
  have factorialPos : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hW : 0 < W := by dsimp only [W]; positivity
  apply weightedComposition_iteratedFDeriv_tame sF sX ord rp j₁ firstWeight
    (le_add_of_nonneg_right (zero_le_one.trans oneK) : 1 ≤ U) hsize hW dF
    (fun x => (dX x).trans (le_add_of_nonneg_left zero_le_one)) dW map
    (fun j hj => ⟨(high j hj).1,(high j hj).2.1⟩) (fun j hj => (high j hj).2.2)

end ChaplyginBlowup.Seed
