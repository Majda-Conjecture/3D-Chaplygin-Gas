import ChaplyginBlowup.FirstPacketAmplitudeFromCylinder
import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix
import ChaplyginBlowup.SoundProfileClosedStateCost

/-! Read the full derivative of the original slow amplitude from the
closed low-order arrays of the first profile. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight Seed

set_option maxRecDepth 14000 in
set_option maxHeartbeats 24500000 in
theorem ClosedSoundProfilePrefix.closed_leading_amplitude_derivative_le
    {T w R ℓ Peak : ℝ} {N : ℕ} {X normal a : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp
      (fun z => (Angle.profile ℓ z.2 • a z.1,0)))
    (hT : 0 < T) (hN : 1 ≤ N) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let C (j : ℕ) := P.meanCap 1 j+Peak*P.oscillationCap 1 j
    ContDiffOn ℝ ∞ a S → ∀ (t : I) x,
      ‖fderivWithin ℝ a S (t,x)‖ ≤
        ℓ*‖soundFibreEquiv.symm.toContinuousLinearMap‖*(C 1+3*C 0)*weight 2 P.A P.r := by
  intro I S C ha t x
  let L := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let W (z : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ z.2 • a z.1,0)
  have completed := P.completedStateWords hT hAmp 1 (Finset.mem_Icc.mpr ⟨le_rfl,hN⟩)
  simp only [P.mean_first_zero,Pi.zero_apply,zero_add,P.first_eq] at completed
  have smoothW : ContDiffOn ℝ ∞ W (S ×ˢ (univ : Set ℝ)) := completed.1
  have word (k : ℕ) (hk : k ≤ 1) (l : List (Fin 3)) :
      ‖orderedDerivative (l.map axis) (fun y => orderedDerivativeWithin S
        (List.replicate k ((1,0):SpaceTime)) a (t,y)) x‖ ≤
        ℓ*L*(C k*weight (l.length+1+k) P.A P.r) := by
    let directions := (l.map fun i => ((0:ℝ),axis i))++List.replicate k ((1,0):SpaceTime)
    have cap := closedProfileAngleWord_norm_le_cylinderArray hT W smoothW t k 1 l 1 (x,0)
    simp only [one_smul,profileSlabTimeWordJet] at cap
    have mapped := congrFun (closedProfileAngleWord_map hT (fst ℝ Space ℝ) smoothW t directions 1) (x,0)
    have read := closedProfileAngleWord_eq_profileMixedJet hT smoothW.fst t k 1 l (x,0)
    have low : ‖profileMixedJet T (fun e => (W e).fst) t k 1 l (x,0)‖ ≤ L*(C k*weight (l.length+1+k) P.A P.r) := by
      rw [← read]
      change ‖closedProfileAngleWord t directions 1 ((fst ℝ Space ℝ) ∘ W) (x,0)‖ ≤ _
      rw [mapped]
      exact (_root_.norm_fst_le _).trans (cap.trans (mul_le_mul_of_nonneg_left
        (completed.2.2.2 t k (hk.trans (by decide)) (l.length+1) (x,0)) (norm_nonneg _)))
    change ‖profileMixedJet T (fun e => Angle.profile ℓ e.2 • a e.1) t k 1 l (x,0)‖ ≤ _ at low
    rw [profileMixedJet_separated_smul hT hℓ hℓ₁ ha t k 1 l x 0,
      iteratedDeriv_one,Angle.profile_slope_zero hℓ hℓ₁,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)] at low
    have scaled := mul_le_mul_of_nonneg_left low hℓ.le
    rw [← mul_assoc ℓ ℓ⁻¹,mul_inv_cancel₀ hℓ.ne',one_mul] at scaled
    simpa only [mul_assoc] using scaled
  have time : ‖derivWithin (fun s => a (s,x)) (Icc 0 T) t‖ ≤ ℓ*L*(C 1*weight 2 P.A P.r) := by
    have path : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I t :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const (t:ℝ) I x)
    have diff := (ha.differentiableOn (by simp) (t,x) ⟨t.property,mem_univ x⟩).hasFDerivWithinAt
    have maps : MapsTo (fun s : ℝ => (s,x)) I S := fun _ hs => ⟨hs,mem_univ x⟩
    have deriv := (diff.comp_hasDerivWithinAt (t:ℝ) path maps).derivWithin
      (uniqueDiffOn_Icc hT t t.property)
    change ‖derivWithin (a ∘ (fun s : ℝ => (s,x))) I t‖ ≤ _
    rw [deriv]
    simpa only [List.map_nil,orderedDerivative,List.replicate_one,orderedDerivativeWithin,
      List.length_nil,zero_add] using word 1 le_rfl []
  have axes (i : Fin 3) : ‖fderiv ℝ (fun y => a (t,y)) x (axis i)‖ ≤ ℓ*L*(C 0*weight 2 P.A P.r) := by
    simpa only [List.map_cons,List.map_nil,orderedDerivative,directional,List.replicate_zero,
      orderedDerivativeWithin,List.length_cons,List.length_nil,zero_add,Nat.add_zero] using word 0 (by decide) [i]
  have space : ‖fderiv ℝ (fun y => a (t,y)) x‖ ≤ 3*(ℓ*L*(C 0*weight 2 P.A P.r)) :=
    (opNorm_le_sum_axis _).trans ((Finset.sum_le_sum (fun i _ => axes i)).trans_eq (by simp))
  exact ((norm_fderivWithin_closedSlab_le_time_add_space hT isOpen_univ
    (ha.differentiableOn (by simp)) t x (mem_univ _)).trans (add_le_add time space)).trans_eq (by unfold L; ring)

set_option maxHeartbeats 15000000 in
theorem ClosedSoundProfilePrefix.closed_leading_amplitude_derivative_le_exp_of_commonCost
    {T w R ℓ Peak U UA : ℝ} {N : ℕ} {X normal a : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp
      (fun z => (Angle.profile ℓ z.2 • a z.1,0)))
    (hT : 0 < T) (hN : 1 ≤ N) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (hU : 1 ≤ U) (hUA : UA ≤ U) (hPeakU : Peak ≤ Real.exp U)
    (common : P.CommonCostBound U UA) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ a S → ∀ (t : I) x,
      ‖fderivWithin ℝ a S (t,x)‖ ≤
        Real.exp ((65549+‖soundFibreEquiv.symm.toContinuousLinearMap‖)*U) := by
  intro I S ha t x
  let L := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let C (j : ℕ) := P.meanCap 1 j+Peak*P.oscillationCap 1 j
  have cap₀ := zero_le_one.trans hU
  have hPeak : 0 ≤ Peak := (hAmp ⟨0,le_rfl,hT.le⟩).1.le.trans (hAmp _).2
  have oneExp := Real.one_le_exp cap₀
  have twoExp := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have constant {c : ℝ} (hc : 0 ≤ c) : c ≤ Real.exp (c*U) :=
    (le_mul_of_one_le_right hc hU).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have cNonneg (j : ℕ) : 0 ≤ C j :=
    add_nonneg (P.caps_nonneg 1 j).1 (mul_nonneg hPeak (P.caps_nonneg 1 j).2)
  have coefficient (j : ℕ) : C j ≤ Real.exp (3*U) := calc
    _ ≤ Real.exp U+Real.exp U*Real.exp U :=
      add_le_add (common.2.2 1 hN j).1
        (mul_le_mul hPeakU (common.2.2 1 hN j).2 (P.caps_nonneg 1 j).2 (Real.exp_nonneg _))
    _ ≤ 2*(Real.exp U*Real.exp U) := by
      rw [two_mul]
      exact add_le_add (le_mul_of_one_le_right (Real.exp_nonneg _) oneExp) le_rfl
    _ ≤ Real.exp U*(Real.exp U*Real.exp U) :=
      mul_le_mul_of_nonneg_right twoExp (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have coeffs : C 1+3*C 0 ≤ Real.exp (7*U) := calc
    _ ≤ 4*Real.exp (3*U) := by linarith only [coefficient 0,coefficient 1]
    _ ≤ Real.exp (4*U)*Real.exp (3*U) := mul_le_mul_of_nonneg_right
      (constant (by norm_num : (0:ℝ) ≤ 4)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hA : P.A ≤ U := (le_add_of_nonneg_left zero_le_one).trans (common.1.trans hUA)
  have wt : weight 2 P.A P.r ≤ Real.exp (65542*U) := by
    convert weight_le_exp_of_parameter_bounds hU hA (zero_le_one.trans P.radius_one_le) common.2.1 2 using 1
    norm_num
  have w₀ : 0 ≤ weight 2 P.A P.r := by
    have hr := zero_le_one.trans P.radius_one_le
    unfold weight
    positivity
  calc
    _ ≤ ℓ*L*(C 1+3*C 0)*weight 2 P.A P.r :=
      P.closed_leading_amplitude_derivative_le hT hN hℓ hℓ₁ hAmp ha t x
    _ ≤ L*(C 1+3*C 0)*weight 2 P.A P.r := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hℓ₁)
        (by positivity [cNonneg 0,cNonneg 1])) w₀
    _ ≤ Real.exp (L*U)*Real.exp (7*U)*Real.exp (65542*U) := mul_le_mul
      (mul_le_mul (constant (norm_nonneg _)) coeffs (by positivity [cNonneg 0,cNonneg 1]) (Real.exp_nonneg _))
      wt w₀ (by positivity)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; unfold L; ring

end ChaplyginBlowup.Acoustic
