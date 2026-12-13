import ChaplyginBlowup.SeedLongitudinalSoundWithPeriodicForce
import ChaplyginBlowup.SeedLongitudinalScalarMixedWithSources
import ChaplyginBlowup.SeedMeanSoundSourceFixedAngle
import ChaplyginBlowup.SeedPeriodicForceOnPhysicalScale
import ChaplyginBlowup.SeedLongitudinalScalarSourceScale
import ChaplyginBlowup.SeedPreparedNormalAllTime

/-! The actual scalar remainder, including its mean and oscillatory
sources at a nonterminal step. The slow divergence uses one Mach power
at time order zero and two at positive orders. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 1900000 in
theorem PreparedFiniteSeedHistory.longitudinal_sound_from_physical_step (b n q qκ d : ℕ) (hn : 2 ≤ n)
    {C speed A Q At Qt B R P r M Mt : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ s : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let O := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let c (z : SpaceTime) := (W z).snd
    let Y := C*X^d
    let D := X^s
    ∀ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
      (Rt Rl : SoundProfile),
    ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ κ Ω →
    ContDiffOn ℝ ∞ Rt Ω → ContDiffOn ℝ ∞ Rl Ω →
    (∀ k ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (before k) Ω) →
    EqOn (soundJetLinearizationWithin S W L) F S →
    EqOn Rt (fun e => let h (y : SpaceTime × ℝ) := L y.1+before n y
      profileLinearized W h e+profileKnownForce n (m e.1) before e+
        (⟪m e.1,(h e).fst⟫_ℝ • (profileAngleDerivative (before 1) e).fst,0)) O →
    (∀ e ∈ Ω, (Rl e).snd = (Rt e).snd+(fderiv ℝ (fun x => c (e.1.1,x)) e.1.2 (κ e)-
      c e.1*∑ k : Fin 3, (velocityJacobian (fun z => κ (z,e.2)) e.1 (axis k)) k)) →
    (∀ k ∈ Finset.Icc 1 (n-1), CompletedProfileMixedGrades T X μ b q (before k)) →
    IncomingProfileMixedGrades T X μ (b+1) q (before n) →
    (∀ (t : I) i, i ≤ b → ∀ j (l : List (Fin 3)), ProfileMixedBounds (profileMixedJet T κ t i j l)
      (μ^(if i=0 then 1 else 2 : ℕ)*(X^(qκ*(l.length+j+1))*((l.length+j).factorial:ℝ)^2))) →
    (∀ t : I, SpatialGevreyL2 (fun x => (F (t,x)).snd) (Y*μ^3) Y ∧
      ∀ i, 0 < i → i ≤ b → SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) i (t,x)) (Y*μ^3) Y) →
    ∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (profileTimeAngleSlice T (fun e => (Rl e).snd) t i j θ)
      ((D*(D^j*(j.factorial:ℝ)^2))*μ^(if i=0 then 1 else 2 : ℕ)) D := by
  obtain ⟨H,Rb,hH,hRb,coeff⟩ := scalar_remainder_coefficients b (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨Mn,Rn,hm,rn,normal⟩ := normal_time_grades b (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨p,known⟩ := known_force_quadratic_on_physical_scale b q n hm.le rn.le
  let k := max q (max qκ p)
  obtain ⟨s,budget⟩ := longitudinal_scalar_source_scale b k d p C H Rb
  refine ⟨s,?_⟩
  intro X hX τ μ hτ hμ hu N w φ m a P₂ V K hist T I S Ω O W c Y D before F L κ Rt Rl sf sl sk st sr
    reg mean raw corrected lower incoming trans meanTime
  let Z := X^k
  let A' := 4*Z
  let r' := max Rb (max A' Y)
  let π := WithLp.fstL 2 ℝ ℝ Space
  let op := snd ℝ Space ℝ
  let pm := (1+‖π‖)*Y
  let pf := ‖op‖*X^p
  let kp (e : SpaceTime × ℝ) := (profileKnownForceWithin S n m before e).snd
  let fm (e : SpaceTime × ℝ) := (F e.1).snd
  let e (i : ℕ) : ℕ := if i=0 then 0 else 1
  have hp : p ≤ k := (le_max_right qκ p).trans (le_max_right q _)
  have hk : qκ ≤ k := (le_max_left qκ p).trans (le_max_right q _)
  have x₁ := one_le_two.trans hX
  have x₀ := zero_le_one.trans x₁
  have t₀ := div_pos hτ hμ
  have z₁ : 1 ≤ Z := one_le_pow₀ x₁
  have z₀ := zero_le_one.trans z₁
  have upper : Z ≤ A' := le_mul_of_one_le_left z₀ (by norm_num)
  have a₁ := z₁.trans upper
  have a₀ := zero_le_one.trans a₁
  have am : A' ≤ r' := (le_max_left _ _).trans (le_max_right _ _)
  have y₀ : 0 ≤ Y := mul_nonneg hC (pow_nonneg x₀ _)
  have rr : 0 ≤ r' := hRb.le.trans (le_max_left _ _)
  have large : r' ≤ 8*r' := le_mul_of_one_le_left rr (by norm_num)
  have pr : X^p ≤ A' := (pow_le_pow_right₀ x₁ hp).trans upper
  have pm₀ : 0 ≤ pm := mul_nonneg (by positivity) y₀
  have pf₀ : 0 ≤ pf := mul_nonneg (norm_nonneg _) (pow_nonneg x₀ _)
  have sw : ContDiffOn ℝ ∞ W S := hist.2.2.2.2.2.2.1
  have sm : ContDiffOn ℝ ∞ m S := hist.2.2.2.2.2.2.2.2.1
  have source := normal hτ hμ hu hist
  have original := known X hX t₀ hμ.le hu before m sm (fun l hl => reg l (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hl).1,((Finset.mem_Icc.mp hl).2).trans (Nat.sub_le ..)⟩)) lower (fun t i hi => by
      have small : Mn*μ^(if i=0 then 0 else 1 : ℕ) ≤ Mn := mul_le_of_le_one_right hm.le (pow_le_one₀ hμ.le hu)
      exact spatialGevreySup_mono (mul_nonneg hm.le (pow_nonneg hμ.le _)) rn.le small le_rfl (source t i hi))
  have sknown := profileKnownForceWithin_contDiffOn ((uniqueDiffOn_Icc t₀).prod uniqueDiffOn_univ)
    (one_le_two.trans hn) sm reg
  have sfm : ContDiffOn ℝ ∞ fm Ω := sf.snd.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  have sn := reg n (Finset.mem_Icc.mpr ⟨one_le_two.trans hn,le_rfl⟩)
  have geom := (coeff hτ hμ hu hist).2.2
  have law := longitudinal_sound_without_source t₀ (one_le_two.trans hn) sw sl sf.continuousOn sm reg
    st.continuousOn mean raw corrected
  obtain ⟨cap,angCap,radCap⟩ := budget X hX
  have power (i : ℕ) : (if i=0 then 1 else 2 : ℕ) = 1+e i := by dsimp only [e]; split <;> rfl
  intro t i hi j θ
  let wt := A'^j*(j.factorial:ℝ)^2
  let B' := Z*wt
  let gain := μ^(1+e i)
  have g₀ : 0 ≤ gain := pow_nonneg hμ.le _
  have small₂ : μ^2 ≤ gain := pow_le_pow_of_le_one hμ.le hu (by dsimp only [e]; split <;> decide)
  have small₃ : μ^3 ≤ gain := pow_le_pow_of_le_one hμ.le hu (by dsimp only [e]; split <;> decide)
  have jf : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have w₁ : 1 ≤ wt := one_le_mul_of_one_le_of_one_le (one_le_pow₀ a₁) (one_le_pow₀ jf)
  have w₀ := zero_le_one.trans w₁
  have b₀ := mul_nonneg z₀ w₀
  have ga := mean_sound_source_fixed_angle t₀ y₀ hμ.le t i j θ F sf (meanTime t).1
    (fun pos => (meanTime t).2 i pos hi)
  have gm : SpatialGevreyL2 (profileTimeAngleSlice T fm t i j θ) ((pm*wt)*gain) (8*r') := by
    have weak : (if j=0 then pm*μ^3 else 0) ≤ pm*μ^3 := by
      split <;> first | exact le_rfl | exact mul_nonneg pm₀ (pow_nonneg hμ.le _)
    have lhs : 0 ≤ (if j=0 then pm*μ^3 else 0) := by split <;> positivity
    exact spatialGevreyL2_mono lhs y₀
      (weak.trans (mul_le_mul (le_mul_of_one_le_right pm₀ w₁) small₃ (pow_nonneg hμ.le _) (mul_nonneg pm₀ w₀)))
      (((le_max_right A' Y).trans (le_max_right _ _)).trans large) ga
  have mapped := profileTimeAngleSlice_map t₀ t i j θ (profileKnownForceWithin S n m before) op sknown
  have gf : SpatialGevreyL2 (profileTimeAngleSlice T kp t i j θ) ((pf*wt)*gain) (8*r') := by
    change SpatialGevreyL2 (profileTimeAngleSlice T (op ∘ profileKnownForceWithin S n m before) t i j θ) _ _
    rw [mapped.2]
    have field := (original t i hi j θ).postcomp mapped.1 op
    have wb : (X^p)^j*(j.factorial:ℝ)^2 ≤ wt :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg x₀ _) pr j) (sq_nonneg _)
    apply spatialGevreyL2_mono (by positivity) (pow_nonneg x₀ _) _ ((pr.trans am).trans large) field
    calc
      _ = (pf*((X^p)^j*(j.factorial:ℝ)^2))*μ^2 := by dsimp only [pf]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left wb pf₀) small₂ (sq_nonneg _) (mul_nonneg pf₀ w₀)
  have estimate := longitudinal_scalar_mixed_with_sources t₀ rr hH.le b₀ hμ.le hu t i j θ
    (fun z => (W z).fst) c (fun y => (before n y).fst) κ (fun y => (before n y).snd)
    (fun y => (Rl y).snd) fm kp sw.fst sw.snd sn.fst sk sn.snd sr.snd sfm sknown.snd law
    (fun l hl => by
      obtain ⟨v₁,c₁,j₁,d₁⟩ := geom t l (hl.trans hi)
      exact ⟨spatialGevreySup_mono (by positivity) hRb.le le_rfl (le_max_left _ _) v₁,
        spatialGevreySup_mono (by positivity) hRb.le le_rfl (le_max_left _ _) c₁,
        spatialGevreySup_mono (by positivity) hRb.le le_rfl (le_max_left _ _) j₁,
        spatialGevreySup_mono (by positivity) hRb.le le_rfl (le_max_left _ _) d₁⟩)
    (fun l hl => by
      rw [← power l]
      exact ⟨fixed_angle_compatible_radius t₀ x₁ (pow_nonneg hμ.le _) (le_max_left q _) am t l j θ sn.fst
        (fun w => (incoming t l (by omega) j w).1),
        fixed_angle_compatible_radius t₀ x₁ (pow_nonneg hμ.le _) hk am t l j θ sk (trans t l (hl.trans hi) j)⟩)
    (fun l hl => fixed_angle_compatible_radius t₀ x₁ (sq_nonneg μ) (le_max_left q _) am t l j θ sn.snd
      (fun w => (incoming t l (by omega) j w).2)) gm gf
  have pay : longitudinalScalarCost i r' H*B'+(pm*wt+pf*wt) ≤ D*(D^j*(j.factorial:ℝ)^2) := calc
    _ ≤ longitudinalScalarCost b r' H*B'+(pm*wt+pf*wt) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (longitudinalScalarCost_mono rr hH.le hi) b₀) le_rfl
    _ = (longitudinalScalarCost b r' H*Z+(pm+pf))*wt := by dsimp only [B']; ring
    _ ≤ _ := mul_le_mul cap (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a₀ angCap _) (sq_nonneg _))
      w₀ (pow_nonneg x₀ _)
  rw [power i]
  have cost₀ := longitudinalScalarCost_nonneg rr hH.le i
  exact spatialGevreyL2_mono (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right pay g₀) radCap estimate

end ChaplyginBlowup.Seed
