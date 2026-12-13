import ChaplyginBlowup.SeedPeriodicForceOnPhysicalScale
import ChaplyginBlowup.SeedIncomingFastFromPhysicalProfiles
import ChaplyginBlowup.SeedCancelledForceScale
import ChaplyginBlowup.SeedCancelledTransverseMixedSum
import ChaplyginBlowup.SeedPreparedIncomingGeometryMixedRates
import ChaplyginBlowup.SeedPreparedNormalAllTime
import ChaplyginBlowup.SeedMeanTransportInputs

/-! The physical transverse force at an arbitrary layer, after cancellation
of the parallel velocity. Every differentiated oscillatory factor is taken
from the actual lower profiles or the incoming field of the current step. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 1800000 in
theorem PreparedFiniteSeedHistory.cancelled_force_from_profiles (b n q d : ℕ) (hn : 2 ≤ n)
    {C speed A Q At Qt B R P r M Mt : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ e : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let H := C*X^d
    let D := X^e
    ∀ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState),
    ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ L S → (∀ k ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (before k) Ω) →
    (∀ k ∈ Finset.Icc 1 (n-1), CompletedProfileMixedGrades T X μ b q (before k)) →
    IncomingProfileMixedGrades T X μ b q (before n) →
    (∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (H*μ) H ∧
      SpatialGevreyL2 (fun x => (F (t,x)).fst) (H*μ^2) H ∧
      (∀ i, 0 < i → i ≤ b → SpatialGevreyL2
        (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) i (t,x)) (H*μ^3) H) ∧
      ∀ i, 0 < i → i ≤ b → SpatialGevreyL2
        (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (H*μ^2) H) →
    ∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2
      (profileTimeAngleSlice T (cancelledTransverseInput S n W F L m before) t i j θ)
      ((D*(D^j*(j.factorial:ℝ)^2))*μ^2) D := by
  obtain ⟨Mn,Rn,hm,rn,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades b (speed := speed)
    (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨G,Dg,hG,hDg,geom⟩ := PreparedFiniteSeedHistory.incoming_geometry_from_profile_rates b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨p,known⟩ := known_force_quadratic_on_physical_scale b q n hm.le rn.le
  obtain ⟨e,budget⟩ := cancelled_force_scale b d q p C G Dg Mn Rn
  refine ⟨e,?_⟩
  intro X hX τ μ hτ hμ hu N w φ m a P₂ V K hist T I S Ω W H D before F L sf sl reg lower incoming mean
  let Z := X^q
  let Y := secondTransverseDataScale Dg Rn H Z
  let price := secondTransverseForceAmplitude b G H Mn Y Z
  let rawScale := X^p
  let proj := fst ℝ Space ℝ
  let π := WithLp.sndL 2 ℝ ℝ Space
  let vel (e : SpaceTime × ℝ) := (before n e).fst
  let dₜ (i : ℕ) := List.replicate i ((1,0):SpaceTime)
  have hT : 0 < T := div_pos hτ hμ
  have hx := zero_le_one.trans (one_le_two.trans hX)
  have hH : 0 ≤ H := mul_nonneg hC (pow_nonneg hx _)
  have z₀ : 0 ≤ Z := pow_nonneg hx _
  have x₀ : 0 ≤ rawScale := pow_nonneg hx _
  have d₀ : 0 ≤ D := pow_nonneg hx _
  have gp := geom hX hτ hμ hu hist (before n) q (reg n (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)) incoming
  have nm := normal hτ hμ hu hist
  have sm : ContDiffOn ℝ ∞ m S := hist.2.2.2.2.2.2.2.2.1
  have sw : ContDiffOn ℝ ∞ W S := hist.2.2.2.2.2.2.1
  have reglow (k : ℕ) (hk : k ∈ Finset.Icc 1 (n-1)) := reg k
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,((Finset.mem_Icc.mp hk).2).trans (Nat.sub_le ..)⟩)
  have s1 := reg 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have sn := reg n (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have g1 := lower 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have normalWeak (t : I) (k : ℕ) (hi : k ≤ b) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (dₜ k) m (t,x)) Mn Rn := by
    have weak : Mn*μ^(if k=0 then 0 else 1 : ℕ) ≤ Mn := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hμ.le hu (n := if k=0 then 0 else 1)) hm.le
    exact spatialGevreySup_mono (mul_nonneg hm.le (pow_nonneg hμ.le _)) rn.le weak le_rfl (nm t k hi)
  have raw := known X hX hT hμ.le hu before m sm reglow lower normalWeak
  have sr := profileKnownForceWithin_contDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
    (one_le_two.trans hn) sm reg
  have grad := second_transverse_force_radii hDg.le rn.le hH z₀
  obtain ⟨acap,angCap,radCap⟩ := budget X hX
  have rbig : 8*Y ≤ D := (le_max_left _ _).trans radCap
  have rraw : rawScale ≤ D := (le_max_right _ _).trans radCap
  have y₀ : 0 ≤ Y := zero_le_one.trans grad.1
  have apos : 0 ≤ price := by dsimp only [price,secondTransverseForceAmplitude]; positivity
  intro t i hi j θ
  let weight := (16*Z)^j*(j.factorial:ℝ)^2
  let weightRaw := rawScale^j*(j.factorial:ℝ)^2
  let weightBig := D^j*(j.factorial:ℝ)^2
  let cost (k : ℕ) := Z*(4*Z)^k*(k.factorial:ℝ)^2
  let t₂ := (2:ℝ)^i
  let Rg := max Dg (4*Z)
  let Rv := max Rn (4*Z)
  let Rf := max (max Rn H) (4*Z)
  let A' := (1+16*Z)*Z
  let op := (lsmul ℝ ℝ (E := Space)).flip
  let innerOp := innerSL ℝ (E := Space)
  let IdOp := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)
  let cg := G*(1+Rg)*cost j
  let cs := 3*(t₂*‖IdOp‖*(12*Rv*A')*Z)*weight
  let ci := 3*(t₂*‖op‖*A'*(t₂*(‖innerOp‖*Mn*Z)))*weight
  let cf := if j=0 then (1+‖π‖)*H else 0
  let cm := t₂*(‖op‖*cost (j+1)*(t₂*(‖innerOp‖*Mn*(‖π‖*H))))
  have ht₂ : 0 ≤ t₂ := pow_nonneg (by norm_num) _
  have rv₀ : 0 ≤ Rv := rn.le.trans (le_max_left _ _)
  have rg₀ : 0 ≤ Rg := hDg.le.trans (le_max_left _ _)
  have rf₀ : 0 ≤ max Rn H := rn.le.trans (le_max_left _ _)
  have a₀ : 0 ≤ A' := by dsimp only [A']; positivity
  have w₀ : 0 ≤ weight := by dsimp only [weight]; positivity
  have wr : 0 ≤ weightRaw := mul_nonneg (pow_nonneg x₀ _) (sq_nonneg _)
  have cb (k : ℕ) : 0 ≤ cost k := by dsimp only [cost]; positivity
  have cg₀ : 0 ≤ cg := by dsimp only [cg]; positivity
  have cs₀ : 0 ≤ cs := by dsimp only [cs]; positivity
  have ci₀ : 0 ≤ ci := by dsimp only [ci]; positivity
  have cf₀ : 0 ≤ cf := by dsimp only [cf]; split <;> positivity
  have cm₀ : 0 ≤ cm := by dsimp only [cm]; positivity
  have hμ₂ := sq_nonneg μ
  have weak (k : ℕ) : μ^(if k=0 then 1 else 2 : ℕ) ≤ μ := by
    split
    · simp
    · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
  have meanTime := mean_transport_time_inputs hT hμ.le hu hH b t F L sf (mean t).1
    (mean t).2.1 (mean t).2.2.1 (mean t).2.2.2
  have extern := mean_force_constant_angle_grade hT t i j θ (fun z => (F z).fst) sf.fst (meanTime i hi).2
  have cfpay : (if j=0 then ((1+‖π‖)*H)*μ^2 else 0) = cf*μ^2 := by by_cases eq : j=0 <;> simp [cf,eq]
  rw [cfpay] at extern
  have meanFast := mean_fast_from_physical_profiles hT hx hμ.le hu hH hm.le rf₀ t i j q θ m L (before 1) sm sl s1
    (fun k hk => ⟨spatialGevreySup_mono hm.le rn.le le_rfl (le_max_left _ _) (normalWeak t k (hk.trans hi)),
      spatialGevreyL2_mono (mul_nonneg hH hμ.le) hH le_rfl (le_max_right _ _) (meanTime k (hk.trans hi)).1,
      fun l => (g1 t k (hk.trans hi) (j+1) l).1⟩)
  have inc := incoming_fast_from_physical_profiles hT hx hμ.le hm.le rn.le i j q t θ m vel (before 1) sm sn.fst s1
    (fun k hk => normalWeak t k (hk.trans hi)) (fun k hk n' l => by
      have pay := mul_le_mul_of_nonneg_right (weak k)
        (mul_nonneg (pow_nonneg hx (q*(l.length+n'+1))) (sq_nonneg ((l.length+n').factorial:ℝ)))
      exact ⟨((incoming t k (hk.trans hi) n' l).1).mono pay,((g1 t k (hk.trans hi) n' l).1).mono pay⟩)
  have ar : 4*(4*Z) = 16*Z := by ring
  change SpatialGevreyL2 _ ((3*(t₂*‖op‖*((4*(4*Z))*Z)*(t₂*(‖innerOp‖*Mn*Z)))*
    ((4*(4*Z))^j*(j.factorial:ℝ)^2))*μ^2) (2*(2*Rv)) at inc
  rw [ar] at inc
  have pinc : (16*Z)*Z ≤ A' := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) z₀
  have incBound := spatialGevreyL2_mono (by positivity) (by positivity : 0 ≤ 2*(2*Rv))
    (show (3*(t₂*‖op‖*((16*Z)*Z)*(t₂*(‖innerOp‖*Mn*Z)))*weight)*μ^2 ≤ ci*μ^2 by
       dsimp only [ci]; gcongr) (show 2*(2*Rv) ≤ D by
       apply le_trans _ (grad.2.2.2.2.trans rbig); linarith only [rv₀]) inc
  have mapped := profileTimeAngleSlice_map hT t i j θ (profileKnownForceWithin S n m before) proj sr
  have graw : SpatialGevreyL2 (profileTimeAngleSlice T (proj ∘ profileKnownForceWithin S n m before) t i j θ)
      ((‖proj‖*rawScale*weightRaw)*μ^2) D := by
    rw [mapped.2]
    have projected := (raw t i hi j θ).postcomp mapped.1 proj
    apply spatialGevreyL2_mono (by positivity) x₀ _ rraw projected
    exact le_of_eq (by ring)
  have total := cancelled_transverse_input_mixed_sum hT (one_le_two.trans hn) t i j θ W L F m before
    sw sl sf sm reg
    (spatialGevreyL2_mono (mul_nonneg cg₀ hμ₂) (by positivity) le_rfl (grad.2.1.trans rbig) (gp t i hi j θ))
    graw incBound
    (spatialGevreyL2_mono (mul_nonneg cf₀ hμ₂) hH le_rfl (grad.2.2.1.trans rbig) extern)
    (spatialGevreyL2_mono (mul_nonneg cm₀ hμ₂) (by positivity) le_rfl (grad.2.2.2.1.trans rbig) meanFast)
  have old := second_transverse_force_budget hDg.le rn.le hH hG.le hm.le z₀ b i j hi
  change cg+((cs+ci)+cf+cm) ≤ price*weight at old
  have wle : weight ≤ weightBig := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 16*Z) ((le_max_left _ _).trans angCap) _) (sq_nonneg _)
  have wrle : weightRaw ≤ weightBig := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ x₀ ((le_max_right _ _).trans angCap) _) (sq_nonneg _)
  have pay : cg+(((‖proj‖*rawScale*weightRaw+ci)+cf)+cm) ≤ D*weightBig := calc
    _ ≤ price*weight+‖proj‖*rawScale*weightRaw := by linarith only [old,cs₀]
    _ ≤ price*weightBig+‖proj‖*rawScale*weightBig :=
      add_le_add (mul_le_mul_of_nonneg_left wle apos) (mul_le_mul_of_nonneg_left wrle (mul_nonneg (norm_nonneg _) x₀))
    _ = (price+‖proj‖*rawScale)*weightBig := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right acap (mul_nonneg (pow_nonneg d₀ _) (sq_nonneg _))
  have last := mul_le_mul_of_nonneg_right pay hμ₂
  simp only [add_mul] at last
  exact spatialGevreyL2_mono (by positivity) d₀ last le_rfl total

end ChaplyginBlowup.Seed
