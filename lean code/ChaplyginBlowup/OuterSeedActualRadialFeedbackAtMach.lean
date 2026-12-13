import ChaplyginBlowup.OuterSeedParentRadialFeedback
import ChaplyginBlowup.OuterSeedLeadingProfileRadialFeedback
import ChaplyginBlowup.OuterSeedHigherProfileRadialFeedback
import ChaplyginBlowup.OuterSeedFirstOrderPhysicalFeedback
import ChaplyginBlowup.OuterSeedTwoScaleRadialFeedback
import ChaplyginBlowup.OuterSeedPositiveFromProfileJets

/-! The six physical coefficients on the original finite seed graph have
the two-scale envelope, with arbitrarily small radial feedback at Mach. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem step_increase {a b R S : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hrs : R ≤ S) (x : ℝ) :
    seedRadialStep a R x ≤ seedRadialStep b S x := by
  by_cases h : x ≤ R
  · simpa [seedRadialStep,h,h.trans hrs] using hab
  · simp only [seedRadialStep,indicator_of_notMem (show x ∉ Iic R from h)]
    exact indicator_nonneg (fun _ _ => ha.trans hab) x

private theorem step_sum (a b R x : ℝ) :
    seedRadialStep a R x+seedRadialStep b R x = seedRadialStep (a+b) R x := by
  by_cases h : x ≤ R <;> simp [seedRadialStep,h]

private theorem step_scale (k a R x : ℝ) :
    k*seedRadialStep a R x = seedRadialStep (k*a) R x := by
  by_cases h : x ≤ R <;> simp [seedRadialStep,h]

theorem PreparedFiniteSeedHistory.actual_radial_feedback_envelope
    {speed A Q At Qt B R P r M Mt : ℝ} (hs : 2 ≤ speed) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt)
    (N b q : ℕ) (hN : 2 ≤ N) (hb : 1 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ 1 → 0 < μ → μ ≤ 1 →
    X^(q*2+3) ≤ freq → 6*((Finset.Icc 1 N).card:ℝ)*X^(q*2+3) ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let T := τ/μ
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let Env := seedTwoScaleRadialEnvelope (C*μ) (C*(1+T)) (C*μ*X^1000) (C*(X^1000)⁻¹)
    ∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients (fun z => (U z).snd)
      (fun z => (U z).fst) (t,x) i ≤ Env ‖x‖ := by
  obtain ⟨Cv,v1,base⟩ := PreparedFiniteSeedHistory.parent_radial_derivative
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨Cf,f1,first⟩ := PreparedFiniteSeedHistory.first_phase_radial_derivative
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt b q hb
  obtain ⟨Ch,h1,high⟩ := PreparedFiniteSeedHistory.higher_phase_sum_radial_derivative
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt N b q hb
  let n := ((Finset.Icc 2 N).card:ℝ)
  let k := 5+(1+(Cv+1))/(1/2:ℝ)
  let C := max speed (max Cf (max (k*(Cv+n*Ch)) (k*Cf)))
  have cf : Cf ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cs : speed ≤ C := le_max_left ..
  have cb : k*(Cv+n*Ch) ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have cn : k*Cf ≤ C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have cv0 := zero_le_one.trans v1
  have cf0 := zero_le_one.trans f1
  have ch0 := zero_le_one.trans h1
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have kp : 0 ≤ k := by dsimp only [k]; positivity
  refine ⟨C,f1.trans cf,?_⟩
  intro X τ μ freq hx hτ τ1 hm hu gate enough w φ m a P₂ V K data grades T W U Env t ht x i
  let z : SpaceTime := (t,x)
  let F (y : SpaceTime) := freq⁻¹ • V 1 (phaseGraph freq φ y)
  let Y (y : SpaceTime) := ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • V j (phaseGraph freq φ y)
  let broad := C*(1+T)
  have xp := zero_lt_two.trans_le hx
  have tp : 0 < T := div_pos hτ hm
  have a := base hτ hm hu data t ht x
  have f := first hx hτ τ1 hm hu gate hN data (grades 1 le_rfl (by omega)) t ht x
  have h := high hx hτ hm hu gate data grades t ht x
  have ds : U = W+F+Y := by
    funext y
    have hs' : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := (Finset.insert_Icc_succ_left_eq_Icc (by omega)).symm
    simp only [U,W,F,Y,hs',Finset.sum_insert (by simp : (1:ℕ) ∉ Finset.Icc 2 N),pow_one,Pi.add_apply,add_assoc]
  have raw : DifferentiableAt ℝ U z := ds ▸ ((a.1.add f.1).add h.1)
  have dU : fderiv ℝ U z = fderiv ℝ W z+fderiv ℝ F z+fderiv ℝ Y z := by
    rw [ds]
    exact ((a.1.hasFDerivAt.add f.1.hasFDerivAt).add h.1.hasFDerivAt).fderiv
  have X1 := one_le_two.trans hx
  have ff := (one_le_pow₀ X1).trans gate
  have reg := data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,smooth,_⟩ := reg
  have state := data.phase_sum_at_positive_sound hm.le hu ff enough z (Ioo_subset_Icc_self ht) (by
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    exact ((grades j lo hi).closed_first_jet tp hx hm.le hu hb (smooth j hj).1
      (phaseGraph freq φ z) ⟨⟨Ioo_subset_Icc_self ht,mem_univ _⟩,mem_univ _⟩).1.1)
  have vcap : ‖(U z).fst‖ ≤ Cv+1 := calc
    _ ≤ ‖(U z).fst-(W z).fst‖+‖(W z).fst‖ := by
      simpa only [sub_add_cancel] using (norm_add_le ((U z).fst-(W z).fst) (W z).fst)
    _ ≤ μ/6+Cv*μ := add_le_add ((show ‖(U z-W z).fst‖ ≤ ‖U z-W z‖ from le_max_left _ _).trans state.1) a.2.1
    _ ≤ _ := by linarith only [hu,mul_le_of_le_one_right cv0 hu]
  have b1 : 2+T ≤ broad := by
    dsimp only [broad]
    have two : (2:ℝ) ≤ C := hs.trans cs
    have tC := le_mul_of_one_le_left tp.le ((by norm_num : (1:ℝ) ≤ 2).trans two)
    linarith only [two,tC]
  have b2 : 2+speed*T ≤ broad := by
    dsimp only [broad]
    linarith only [hs.trans cs,mul_le_mul_of_nonneg_right cs tp.le]
  have vwide := a.2.2.trans (step_increase (a := Cv*μ) (by positivity) le_rfl b1 ‖x‖)
  have hwide := h.2.trans (step_increase (a := n*Ch*μ) (by positivity) le_rfl b2 ‖x‖)
  have bound : ‖fderiv ℝ U z‖ ≤ seedRadialStep ((Cv+n*Ch)*μ) broad ‖x‖+
      seedRadialStep (Cf*μ*X^1000) (Cf*(X^1000)⁻¹) ‖x‖ := by
    rw [dU]
    calc
      _ ≤ (‖fderiv ℝ W z‖+‖fderiv ℝ F z‖)+‖fderiv ℝ Y z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (seedRadialStep (Cv*μ) broad ‖x‖+seedRadialStep (Cf*μ*X^1000) (Cf*(X^1000)⁻¹) ‖x‖)+
          seedRadialStep (n*Ch*μ) broad ‖x‖ := add_le_add (add_le_add vwide f.2) hwide
      _ = _ := by rw [add_right_comm,step_sum,add_mul]
  have coeff := newtonFirstOrderCoefficients_le_of_state_derivative raw
    (by norm_num : (0:ℝ) < 1/2) state.2.1 vcap bound i
  apply coeff.trans
  change k*(_+_) ≤ seedRadialStep (C*μ) broad ‖x‖+seedRadialStep (C*μ*X^1000) (C*(X^1000)⁻¹) ‖x‖
  rw [mul_add,step_scale,step_scale]
  apply add_le_add
  · apply step_increase (by positivity) _ le_rfl
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right cb hm.le
  · apply step_increase (by positivity) _ (mul_le_mul_of_nonneg_right cf (by positivity))
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cn hm.le)
      (pow_nonneg xp.le 1000)

/-- All constants precede the Mach parameter and the finite history.
The same explicit envelope pays the full reserve for every eligible history. -/
theorem PreparedFiniteSeedHistory.eventually_actual_radial_feedback_at_mach
    {speed A Q At Qt B R P r M Mt : ℝ} (hs : 2 ≤ speed) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt)
    (N b q : ℕ) (hN : 2 ≤ N) (hb : 1 ≤ b) {L Rm δ : ℝ}
    (room : (q*2+3:ℕ) < L) (hD : 1506 < Rm*L) (hδ : 0 < δ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let freq := X^L
      let τ := 6*X^(-(498:ℝ))
      let T := τ/μ
      ∃ Env : ℝ → ℝ, Measurable Env ∧ AntitoneOn Env (Ioi 0) ∧ (∀ s, 0 ≤ Env s) ∧
      (let ν := (volume : Measure ℝ).restrict (Ioi 0)
       eLpNorm Env 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm Env 4 ν ≤ ENNReal.ofReal δ) ∧
      ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
        {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades T X μ b q (V j)) →
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
      ∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients (fun z => (U z).snd)
        (fun z => (U z).fst) (t,x) i ≤ Env ‖x‖ := by
  obtain ⟨C,c1,fields⟩ := PreparedFiniteSeedHistory.actual_radial_feedback_envelope
    (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P)
    hs hr hM hMt N b q hN hb
  have cp := zero_lt_one.trans_le c1
  let n := ((Finset.Icc 1 N).card:ℝ)
  let k := q*2+3
  have dp : 0 < Rm*L := (by norm_num : (0:ℝ) < 1506).trans hD
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) dp)
  have cover := ((tendsto_rpow_atTop (sub_pos.mpr room)).comp grow).eventually (eventually_ge_atTop (max 1 (6*n)))
  have slow := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<498)).comp grow).const_mul (6:ℝ)
  simp only [mul_zero] at slow
  have unit : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ < 1 := (show Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) from
    nhdsWithin_le_nhds).eventually_lt_const zero_lt_one
  filter_upwards [self_mem_nhdsWithin,unit,grow.eventually (eventually_ge_atTop 2),cover,
    slow.eventually_lt_const zero_lt_one,eventually_seedTwoScaleRadialEnvelope_at_mach hD c1 hδ] with μ pos hu hx cost τ1 paid
  intro X freq τ T
  have hm : 0 < μ := pos
  have hx' : 2 ≤ X := hx
  have xp := zero_lt_two.trans_le hx'
  have hτ : 0 < τ := mul_pos (by norm_num) (Real.rpow_pos_of_pos xp _)
  have split : freq = X^(L-(k:ℝ))*X^k := by
    rw [← Real.rpow_natCast X k,← Real.rpow_add xp,sub_add_cancel]
  have expBound : max 1 (6*n) ≤ X^(L-(k:ℝ)) := cost
  have gate : X^k ≤ freq := split ▸ le_mul_of_one_le_left (pow_nonneg xp.le _) ((le_max_left _ _).trans expBound)
  have enough : 6*n*X^k ≤ freq := split ▸ mul_le_mul_of_nonneg_right ((le_max_right _ _).trans expBound) (pow_nonneg xp.le _)
  let Env := seedTwoScaleRadialEnvelope (C*μ) (C*(1+T)) (C*μ*X^1000) (C*(X^1000)⁻¹)
  obtain ⟨meas,mono,positive⟩ := seedTwoScaleRadialEnvelope_properties (a := C*μ) (R := C*(1+T))
    (b := C*μ*X^1000) (r := C*(X^1000)⁻¹) (by positivity) (by positivity)
  refine ⟨Env,meas,mono,positive,?_,?_⟩
  · let Br := seedTwoScaleRadialEnvelope (C*μ) (C*(1+T)) (C*μ*X^(1000:ℝ)) (C*X^(-(1000:ℝ)))
    change eLpNorm Br 1 _+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm Br 4 _ ≤ _ at paid
    have eq : Br = Env := by
      simp only [Br,Env,Real.rpow_neg xp.le,show X^(1000:ℝ) = X^(1000:ℕ) from Real.rpow_natCast X 1000]
    exact eq ▸ paid
  · intro w φ m a P₂ V K history grades
    exact fields hx' hτ τ1.le hm hu.le gate enough history grades

end ChaplyginBlowup.Seed
