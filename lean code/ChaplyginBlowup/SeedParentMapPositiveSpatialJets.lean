import ChaplyginBlowup.SeedParentSpatialDisplacementJets
import ChaplyginBlowup.CompleteParticleFlowVariation

/-! Positive spatial derivatives of the very same initialized particle
map and its inverse. The inverse is the two-time evolution back to zero.
The two extra spatial orders from the weighted embedding are paid once. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

/-- Adding the identity to a displacement costs at most one at positive spatial orders. -/
theorem norm_spatial_derivative_of_displacement (g : Space → Space)
    (reg : ContDiff ℝ ∞ g) {j : ℕ} (pos : 0 < j) (x : Space) :
    ‖iteratedFDeriv ℝ j g x‖ ≤ ‖iteratedFDeriv ℝ j (fun y => g y-y) x‖ + 1 := by
  let I := iteratedFDeriv ℝ j (id : Space → Space) x
  have unit : ‖I‖ ≤ 1 := by
    rcases (show 1 ≤ j from pos).eq_or_lt with hz | hz
    · subst j
      dsimp only [I]
      rw [norm_iteratedFDeriv_one,fderiv_id]
      exact ContinuousLinearMap.norm_id_le
    · change ‖iteratedFDeriv ℝ j (id : Space → Space) x‖ ≤ 1
      rw [iteratedFDeriv_spaceId_eq_zero (by omega) x,norm_zero]
      exact zero_le_one
  let A := iteratedFDeriv ℝ j g x
  have tri : ‖A‖ ≤ ‖A-I‖ + ‖I‖ := by simpa only [sub_add_cancel] using norm_add_le (A-I) I
  change ‖A‖ ≤ ‖iteratedFDeriv ℝ j (g-id) x‖ + 1
  rw [iteratedFDeriv_sub (contDiff_infty.mp reg j) (contDiff_id : ContDiff ℝ j (id : Space → Space)),Pi.sub_apply]
  exact tri.trans (add_le_add_right unit _)

set_option maxHeartbeats 6100000 in
theorem exists_parent_map_spatial_class :
    ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∀ {T U a R B Bflow speed : ℝ} {f : Flow},
    0 < T → T ≤ U → 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ speed →
    WeightedSeedStateClass f U a R B → HasSeedFlowDistortion f U Bflow →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) (Icc 0 T) (t:ℝ)) →
    let I := Icc (0:ℝ) T
    let radius := (1+speed*T/R)^a
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ∃ K H : ℝ, 1 ≤ K ∧ Real.log K ≤ Bflow ∧ 1 ≤ H ∧ Real.log H ≤ B ∧
      let J := ((1+speed*T/R)^(2*a)*(6*K^6))^(1/2:ℝ)
      let shift := Real.exp (e*(1+40*C)*(3:ℝ)^16)
      let amplitude := 1+c*max (T*(J*H)) shift
      ∀ j : ℕ, 0 < j → ∀ (t : I) (x : Space),
        ‖iteratedFDeriv ℝ j (Φ t : Space → Space) x‖ ≤ amplitude*weight j (40*C+(1+40*C)) 1 ∧
        ‖iteratedFDeriv ℝ j ((Φ t).symm : Space → Space) x‖ ≤ amplitude*weight j (40*C+(1+40*C)) 1 := by
  obtain ⟨c,hc,spatial⟩ := exists_parent_spatial_displacement_jets
  obtain ⟨e,he,shiftOrder⟩ := lemma_3_4
  refine ⟨c,e,hc,he,?_⟩
  intro T U a R B Bflow speed f ht time ha hu hR v₀ state flow smooth cap Φ start ode I radius D C
  obtain ⟨K,H,oneK,logK,oneH,logH,jets⟩ := spatial ht time ha hu hR v₀ state flow smooth cap Φ start ode
  obtain ⟨Ψ,sx,sy,_,_,_,_,unique⟩ := exists_smooth_particles_on_corrected_state ht ha v₀
    (restrict_parent_state_and_flow state flow time).1 smooth.fst cap
  have same (t : I) : Φ t = Ψ t := unique Φ start ode t.property
  have base : 1 ≤ 1+speed*T/R :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg v₀ ht.le) (zero_le_one.trans hR))
  have oneRad : 1 ≤ radius := Real.one_le_rpow base ha
  have oneD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have c₀ : 0 ≤ C := by
    dsimp only [C]
    linarith only [Real.log_nonneg oneD,le_max_left 0 B,le_max_left 0 Bflow,
      Real.log_nonneg (le_add_of_nonneg_right ht.le : 1 ≤ 1+T),Real.log_nonneg oneRad]
  have u₀ : 0 ≤ 40*C := mul_nonneg (by norm_num) c₀
  refine ⟨K,H,oneK,logK,oneH,logH,?_⟩
  intro J shift amplitude j positive
  let W := weight j (40*C+(1+40*C)) 1
  have fac : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have w₁ : 1 ≤ W := by
    dsimp only [W,weight]
    rw [one_pow,one_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ fac) (Real.one_le_exp (by positivity))
  have w₀ := zero_le_one.trans w₁
  have high : weight (j+2) (40*C) 1 ≤ shift*W := by
    simpa only [shift,W,zero_mul,Real.exp_zero,one_mul,one_pow,inv_one,add_zero,
      Nat.cast_ofNat,mul_one,show (1:ℝ)+2=3 by norm_num] using
      (shiftOrder j 2 (40*C) 0 1 1 u₀ le_rfl le_rfl zero_lt_one le_rfl).1
  have j₀ : 0 ≤ J := Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans base) _)
    (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans oneK) 6))) _
  let mass := T*(J*H)
  have mass₀ : 0 ≤ mass := mul_nonneg ht.le (mul_nonneg j₀ (zero_le_one.trans oneH))
  have pairBound (s t : I) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y => Φ t ((Φ s).symm y)) x‖ ≤ amplitude*W := by
    let g (y : Space) := Φ t ((Φ s).symm y)
    have smoothG : ContDiff ℝ ∞ g := by
      dsimp only [g]
      rw [same t,same s]
      have fw : ContDiff ℝ ∞ (Ψ t : Space → Space) :=
        sx.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y : Space => ⟨t.property,mem_univ y⟩)
      have bw : ContDiff ℝ ∞ ((Ψ s).symm : Space → Space) :=
        sy.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y : Space => ⟨s.property,mem_univ y⟩)
      exact fw.comp bw
    have tcap : |(t:ℝ)-(s:ℝ)| ≤ T := abs_le.mpr
      ⟨by linarith only [t.property.1,s.property.2], by linarith only [t.property.2,s.property.1]⟩
    have cost : |(t:ℝ)-(s:ℝ)| * (J*H) ≤ max mass shift*W :=
      (mul_le_mul_of_nonneg_right tcap (mul_nonneg j₀ (zero_le_one.trans oneH))).trans
        ((le_mul_of_one_le_right mass₀ w₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) w₀))
    have mag : 1 ≤ conjugatingWeight a R x :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    have read : conjugatingWeight a R x*‖iteratedFDeriv ℝ j (fun y => g y-y) x‖ ≤
        c*max (|(t:ℝ)-(s:ℝ)| * (J*H)) (weight (j+2) (40*C) 1) := by
      simpa only [g,weight,one_pow,one_mul] using (jets s t j).2.2 x
    have low := (le_mul_of_one_le_left (norm_nonneg _) mag).trans read
    have bound := low.trans (mul_le_mul_of_nonneg_left (max_le cost
      (high.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) w₀))) hc.le)
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (fun y => g y-y) x‖+1 := norm_spatial_derivative_of_displacement g smoothG positive x
      _ ≤ c*(max mass shift*W)+W := add_le_add bound w₁
      _ = _ := by dsimp only [mass,amplitude]; ring
  let zeroT : I := ⟨0,le_rfl,ht.le⟩
  have inverse0 (y : Space) : (Φ 0).symm y = y :=
    (start ((Φ 0).symm y)).symm.trans ((Φ 0).apply_symm_apply y)
  intro t x
  exact ⟨by simpa only [zeroT,inverse0] using pairBound zeroT t x,
    by simpa only [zeroT,start] using pairBound t zeroT x⟩

end ChaplyginBlowup.Seed
