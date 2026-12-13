import ChaplyginBlowup.OuterSeedTrialNeighborhoodOnFiniteHistory
import ChaplyginBlowup.OuterSeedTrialMachSchedule
import ChaplyginBlowup.OuterSeedActualRadialFeedbackAtMach
import ChaplyginBlowup.OuterSeedNewtonSourceBound
import ChaplyginBlowup.ManuscriptNewtonTrialNeighborhoodMonotone

/-! At the manuscript Mach scale, one finite seed with its two original
cylinder bounds supplies both inputs of the exact Newton correction. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
theorem exists_seed_trial_neighborhood_at_mach
    {Cinv κ₀ Qmax Rm aw : ℝ}
    (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀) (hk : κ₀ ≤ 1/2)
    (hRm : 0 < Rm) (ha : 1 < aw) (ha' : aw ≤ (3:ℝ)/2)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {speed A Q At Qt B Rn P r M Mt : ℝ},
    2 ≤ speed → 0 < A → 0 < Q → 0 < At → 0 < Qt →
    0 ≤ B → 0 < Rn → 0 < r → 0 < M → 0 < Mt →
    ∀ {ε C εsolver : ℝ}, 0 < ε → ε^(4/3:ℝ) ≤ Qmax → 0 ≤ C → ε ≤ εsolver →
    ∀ N q kCyl : ℕ, 2 ≤ N → ∃ k j : ℕ, ∀ {L : ℝ},
      1 ≤ L → 1506 < Rm*L → (q*2+3:ℕ) < L → (k:ℝ) ≤ L →
      (j:ℝ) ≤ ((N:ℝ)-1-Rm)*L →
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let freq := X^L
      let τ := 6*X^(-(498:ℝ))
      let T := τ/μ
      let R := μ⁻¹*X^(9034:ℕ)
      let G := 1+(1+Rm)*Real.log freq
    ∃ (hτ : 0 < τ) (hμ : 0 < μ) (hf : 1 ≤ freq) (hR : 0 < R),
    let hT := div_pos hτ hμ
    let p := zero_lt_one.trans_le hf
    1 ≤ R ∧ T ≤ R ∧ 1 ≤ G ∧ Real.log freq ≤ G ∧ G ≤ 2*(1+Rm)*Real.log freq ∧
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K) →
    (∀ n, 1 ≤ n → n ≤ N → CompletedProfileMixedGrades T X μ b q (V n)) →
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    FiniteSeedWeightedCylinders T freq X kCyl N aw R W φ V →
    let base := (data.existsUnique_weighted_base_graph hτ hμ p aw R b).exists.choose
    SeedNewtonSourceBound hT.le p (zero_le_one.trans ha.le) hR b N (by omega) G base ∧
    ManuscriptNewtonTrialNeighborhood hT.le p (1/2) 2 (1/2) Cinv κ₀ Qmax εsolver C dLow Bphys G aw R γ bLin b base := by
  intro d₀ k₀ dLow
  let controls := exists_seed_trial_neighborhood_of_closed_base (Qmax := Qmax) hi hk₀ hk hRm.le ha ha' bLin b hLin hb
  let Bphys := controls.choose
  let γ := controls.choose_spec.choose
  have fixed := controls.choose_spec.choose_spec
  refine ⟨Bphys,γ,fixed.1,fixed.2.1,?_⟩
  intro speed A Q At Qt B Rn P r M Mt hspeed hA hQ hAt hQt hB hRn hr hM hMt
  let core := @exists_seed_trial_neighborhood_on_finite_history
    speed A Q At Qt B Rn P r M Mt Cinv κ₀ Qmax Rm aw
    hA hQ hAt hQt hB hRn hr hM hMt hi hk₀ hk hRm.le ha ha' bLin b hLin hb
  let μ₀ := core.choose
  let τ₀ := core.choose_spec.choose
  let Cflow := core.choose_spec.choose_spec.choose
  let D := core.choose_spec.choose_spec.choose_spec.choose
  have spec := core.choose_spec.choose_spec.choose_spec.choose_spec
  intro ε C εsolver hε hQmax hC εle N q kCyl hN
  let stages := @spec.2.2.2 ε C hε hQmax hC
  let Xmin := stages.choose
  have stageSpec := stages.choose_spec
  let estimate := stageSpec.2 N q hN
  let k₁ := estimate.choose
  let j := estimate.choose_spec.choose
  let carl := separated_seed_carleman_from_selected_cylinders b kCyl (by omega) hB hRn.le
  let k₂ := carl.choose
  refine ⟨max k₁ k₂,j,?_⟩
  intro L hL htime room kCost residualCost
  have schedule := eventually_seed_trial_mach_schedule (ε := ε) (freqFloor := Cflow) stageSpec.1 spec.2.1 spec.1
    hL hRm D.coe_nonneg htime N q (max k₁ k₂) j room kCost residualCost
  have radial := @PreparedFiniteSeedHistory.eventually_actual_radial_feedback_at_mach
    speed A Q At Qt B Rn P r M Mt hspeed hr hM hMt N b q hN (by omega) L Rm (ε/2) room htime (half_pos hε)
  filter_upwards [schedule,radial] with μ selected envelope
  intro X freq τ T R G
  rcases selected with ⟨hμ,μle,hτ,tau,hX,xf,hFloor,mach,oneT,g1,glog,largeG,gupper,kFreq,jFreq,tail,head⟩
  have hx : 2 ≤ X := stageSpec.1.trans hX
  have x1 := one_le_two.trans hx
  have hf : 48 ≤ freq := (le_max_left _ _).trans hFloor
  have f1 := (by norm_num : (1:ℝ) ≤ 48).trans hf
  have μ1 := μle.trans (min_le_left _ _)
  have ri : 1 ≤ μ⁻¹ := by rwa [← one_div,le_div_iff₀ hμ,one_mul]
  have R1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le ri (one_le_pow₀ x1)
  have Rpos := zero_lt_one.trans_le R1
  have Tsmall : T ≤ R := calc
    T ≤ 6/μ := div_le_div_of_nonneg_right (by
      change 6*X^(-(498:ℝ)) ≤ 6
      exact mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos x1 (by norm_num))) hμ.le
    _ ≤ R := by
      have pow : (6:ℝ) ≤ X^(9034:ℕ) :=
        ((by norm_num : (6:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hx _)).trans
          (pow_le_pow_right₀ x1 (by decide : (3:ℕ) ≤ 9034))
      rw [div_eq_mul_inv,mul_comm 6]
      exact mul_le_mul_of_nonneg_left pow (inv_nonneg.mpr hμ.le)
  refine ⟨hτ,hμ,f1,Rpos,R1,Tsmall,g1,glog,gupper,?_⟩
  intro w φ m a P₂ V K data grades W cylinders base
  have gate (n : ℕ) (hn : n ≤ max k₁ k₂) : X^n ≤ freq :=
    (pow_le_pow_right₀ x1 hn).trans kFreq
  have both := carl.choose_spec (X := X) (freq := freq) (R := R) (aw := aw) data hτ hμ f1
    (zero_le_one.trans ha.le) Rpos hx cylinders g1 glog (gate k₂ (le_max_right _ _))
  obtain ⟨E,hE,hEmono,hEnon,hEbudget,hEcoeff⟩ := envelope
  have copy := data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := copy
  have hHead (i : ℕ) (hi : i ∈ Finset.Icc 1 2) (z : SpaceTime × ℝ)
      (hz : z ∈ (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) :
      ‖V i z‖ ≤ μ*X^(q*2+3) ∧
      ‖fderivWithin ℝ (V i) ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) z‖ ≤ μ*X^(q*2+3) := by
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
    have hi' := Finset.mem_Icc.mpr ⟨lo,up.trans hN⟩
    exact ((grades i lo (up.trans hN)).closed_first_jet (div_pos hτ hμ) hx hμ.le μ1
      (by omega) (regular i hi').1 z hz).1
  have neigh := estimate.choose_spec.choose_spec (X := X) (freq := freq) (G := G) hτ hμ hf μle tau hX xf
    ((le_max_right _ _).trans hFloor) mach
    oneT g1 glog largeG (gate k₁ (le_max_left _ _)) jFreq tail (qHead := q*2+3) head
    data grades hHead both.2 E hE hEmono hEnon (hEcoeff data grades) hEbudget
  refine ⟨?_,neigh.mono_radial_budget εle⟩
  unfold SeedNewtonSourceBound
  intro low read Aop Bq
  let hT := (div_pos hτ hμ).le
  let p := zero_lt_one.trans_le f1
  have forceEq : angularFourierFactor •
      (weightedSoundRestLinear hT p b aw Rpos base+
        weightedSoundBilinear hT p (zero_le_one.trans ha.le) Rpos b (by omega) base base) =
      Aop base+Bq base base := smul_add _ _ _
  rw [← forceEq]
  exact both.1

end ChaplyginBlowup.Seed
