import ChaplyginBlowup.OuterSeedTrialNeighborhoodFromActualBase
import ChaplyginBlowup.OuterSeedNewtonFlowFromActualBase
import ChaplyginBlowup.OuterSeedResidualCoercivityBudget
import ChaplyginBlowup.OuterSeedSmallBaseState
import ChaplyginBlowup.OuterSeedFirstOrderPhysicalFeedback

/-! Construct the trial neighborhood on one selected finite seed history.
The weighted graph, exact phase sum and all physical readouts are fixed
by that history. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal NNReal
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 25000000 in
theorem exists_seed_trial_neighborhood_on_finite_history
    {speed A Q At Qt B Rn P r M Mt Cinv κ₀ Qmax Rm aw : ℝ}
    (hA : 0 < A) (hQ : 0 < Q) (hAt : 0 < At) (hQt : 0 < Qt)
    (hB : 0 ≤ B) (hRn : 0 < Rn) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt)
    (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀) (hk : κ₀ ≤ 1/2)
    (hRm : 0 ≤ Rm) (ha : 1 < aw) (ha' : aw ≤ (3:ℝ)/2)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    let controls := exists_seed_trial_neighborhood_of_closed_base (Qmax := Qmax) hi hk₀ hk hRm ha ha' bLin b hLin hb
    let Bphys := controls.choose
    let γ := controls.choose_spec.choose
    ∃ μ₀ τ₀ Cflow : ℝ, ∃ D : ℝ≥0,
      0 < μ₀ ∧ 0 < τ₀ ∧ 1 ≤ D ∧
    ∀ {ε C : ℝ}, 0 < ε → ε^(4/3:ℝ) ≤ Qmax → 0 ≤ C →
    ∃ Xmin : ℝ, 2 ≤ Xmin ∧
    ∀ N q : ℕ, 2 ≤ N → ∃ k j : ℕ,
    ∀ {X τ μ freq G : ℝ} (ht : 0 < τ) (hm : 0 < μ) (hf : 48 ≤ freq),
    μ ≤ min 1 μ₀ → τ ≤ τ₀ → Xmin ≤ X → X ≤ freq → Cflow ≤ freq → μ = freq^(-Rm) →
    1 ≤ τ/μ → 1 ≤ G → Real.log freq ≤ G → 4/ε ≤ Real.exp G →
    X^k ≤ freq → X^j*((freq⁻¹)^N*freq) ≤ μ →
    ((Finset.Icc 3 N).card:ℝ)*X^(q*2+3) ≤ freq →
    ∀ {qHead : ℕ}, 6*(D:ℝ)*(2*X^qHead+1) ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K) →
    (∀ n, 1 ≤ n → n ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V n)) →
    let T := τ/μ
    let hT := div_pos ht hm
    let p := zero_lt_one.trans_le ((by norm_num : (1:ℝ) ≤ 48).trans hf)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ n ∈ Finset.Icc 1 N, (freq⁻¹)^n • V n (phaseGraph freq φ z)
    let R := μ⁻¹*X^(9034:ℕ)
    let base := (data.existsUnique_weighted_base_graph ht hm p aw R b).exists.choose
    (∀ n ∈ Finset.Icc 1 2, ∀ z ∈ Ω, ‖V n z‖ ≤ μ*X^qHead ∧
      ‖fderivWithin ℝ (V n) Ω z‖ ≤ μ*X^qHead) →
    ‖base‖ ≤ Real.exp (2*G) →
    ∀ (Env : ℝ → ℝ), Measurable Env → AntitoneOn Env (Ioi 0) → (∀ s, 0 ≤ Env s) →
    (∀ t ∈ Ioo 0 T, ∀ x i,
      newtonFirstOrderCoefficients (fun z => (U z).snd) (fun z => (U z).fst) (t,x) i ≤ Env ‖x‖) →
    (let σ := (volume : Measure ℝ).restrict (Ioi 0)
     eLpNorm Env 1 σ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm Env 4 σ ≤ ENNReal.ofReal (ε/2)) →
    ManuscriptNewtonTrialNeighborhood hT.le p (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G aw R γ bLin b base := by
  intro d₀ k₀ dLow controls Bphys γ
  let flowData := @PreparedFiniteSeedHistory.newton_flow_geometry_of_actual_graph speed A Q At Qt B Rn P r M Mt hr hM hMt
  let J := flowData.choose
  let D := flowData.choose_spec.choose
  have flowSpec := flowData.choose_spec.choose_spec
  let Cflow := (J:ℝ)*(1+Real.exp 1)
  have vdata := @PreparedFiniteSeedHistory.finite_weight_radius_from_completed_profiles
    (1/2) 2 0 0 (1/2) speed A Q At Qt B Rn P r M Mt
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) hA hQ hAt hQt hr hM hMt
  let Vmin := vdata.choose
  let Av := vdata.choose_spec.choose
  have vSpec := vdata.choose_spec.choose_spec
  have fixed := controls.choose_spec.choose_spec
  let coercivity := @PreparedFiniteSeedHistory.newton_coercivity_budget
    speed A Q At Qt B Rn P r M Mt hB hRn hr hM hMt
  let τc := coercivity.choose
  let Cq := coercivity.choose_spec.choose
  have coerce := coercivity.choose_spec.choose_spec
  let smallState := @PreparedFiniteSeedHistory.small_closed_newton_state
    speed A Q At Qt B Rn P r M Mt hr hM hMt
  let μ₀ := smallState.choose
  have stateSpec := smallState.choose_spec
  refine ⟨μ₀,min 6 τc,Cflow,D,stateSpec.1,lt_min (by norm_num) coerce.1,flowSpec.2.1,?_⟩
  intro ε C hε hQmax hC
  let core := @fixed.2.2 ε C Av hε hQmax hC (zero_le_one.trans vSpec.2.1)
  let Xcore := core.choose
  have coreSpec := core.choose_spec
  let Xmin := max Xcore Vmin
  refine ⟨Xmin,coreSpec.1.trans (le_max_left _ _),?_⟩
  intro N q hN
  have hb₁ : 1 ≤ b := by omega
  let velocity := vSpec.2.2 N b q hN hb₁
  let curve := coerce.2.2 N q hN
  let range := stateSpec.2 N b q hN hb₁
  let kV := velocity.choose
  let kC := curve.choose
  let j := curve.choose_spec.choose
  let kS := range.choose
  refine ⟨max kV (max kC kS),j,?_⟩
  intro X τ μ freq G ht hm hf mμ tτ hx xf cflow mach time g1 gLog largeG freqGate tailResidual hfTail
    qHead hfHead w φ m a P₂ V K info grades T hT p I S Ω W U R base hHead graphNorm Env hEnv hMono hZero hRad hBudget
  have xcore : Xcore ≤ X := (le_max_left _ _).trans hx
  have xv : Vmin ≤ X := (le_max_right _ _).trans hx
  have x2 : 2 ≤ X := coreSpec.1.trans xcore
  have x1 := one_le_two.trans x2
  have f1 : 1 ≤ freq := (by norm_num : (1:ℝ) ≤ 48).trans hf
  have ts : τ ≤ 6 := tτ.trans (min_le_left _ _)
  have μ1 : μ ≤ 1 := mμ.trans (min_le_left _ _)
  have μinv : 1 ≤ μ⁻¹ := by rwa [← one_div,le_div_iff₀ hm,one_mul]
  have r1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le μinv (one_le_pow₀ x1)
  have cover (n : ℕ) (hn : n ≤ max kV (max kC kS)) : X^n ≤ freq :=
    (pow_le_pow_right₀ x1 hn).trans freqGate
  obtain ⟨G₀,sG,agree,spatial,⟨Pc⟩,⟨Pv⟩⟩ := info.closed_approximate_representatives ht hm (freq := freq)
  let c (z : SpaceTime) := (G₀ z).snd
  let v (z : SpaceTime) := (G₀ z).fst
  have aC : EqOn c (fun z => (U z).snd) S := fun z hz => congrArg Prod.snd (agree hz)
  have aV : EqOn v (fun z => (U z).fst) S := fun z hz => congrArg Prod.fst (agree hz)
  have original := (info.existsUnique_weighted_base_graph ht hm p aw R b).exists.choose_spec
  have read := weighted_newton_trace_of_closed_sound_agreement U G₀ agree
    (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b base) original.1
  have state := range.choose_spec (X := X) (freq := freq) x2 ht ts hm mμ
    (cover kS ((le_max_right _ _).trans (le_max_right _ _))) info grades
  have vel := velocity.choose_spec (X := X) (freq := freq) (aw := aw) xv ht ts hm μ1 (cover kV (le_max_left _ _))
    (by rwa [abs_of_nonneg (zero_le_one.trans ha.le)]) info grades
  obtain ⟨_,_,jac,_,_⟩ := physical_coefficients_eqOn_of_closed_background aC aV
  have sharp (z : SpaceTime) (hz : z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space)) :
      ‖v z‖ ≤ Av*μ ∧ ‖velocityJacobian v z‖ ≤ (Av*μ)*X^(3011:ℕ) := by
    rw [aV (show z ∈ S from ⟨Ioo_subset_Icc_self hz.1,hz.2⟩),jac hz]
    exact vel.1 z hz
  have curveData := curve.choose_spec.choose_spec (X := X) (freq := freq) x2 ht (tτ.trans (min_le_right _ _)) hm μ1 hf
    (cover kC ((le_max_left _ _).trans (le_max_right _ _))) tailResidual info hb₁ grades G₀ sG agree
  obtain ⟨onSlab,hMass,hMassSmall,m0,m1,hCurve⟩ := curveData
  have hRad' (t : ℝ) (tt : t ∈ Ioo 0 T) (x : Space) (i : Fin 6) : newtonFirstOrderCoefficients c v (t,x) i ≤ Env ‖x‖ := by
    rw [newtonFirstOrderCoefficients_eqOn_of_closed_agreement aC aV (show (t,x) ∈ Ioo 0 T ×ˢ (univ : Set Space) from ⟨tt,mem_univ _⟩)]
    exact hRad t tt x i
  have fdata := @flowSpec.2.2 X τ μ freq aw R x2 ht ts hm μ1 f1 (zero_le_one.trans ha.le) ha' r1
    N b q qHead b hN hb₁ (by omega) hfTail hfHead w φ m a P₂ V K info grades hHead base original.2 original.1 G₀ sG agree
  obtain ⟨Φ,hFlow,init,fwd,inv,hF,hInv,jets,disp,second,flowCap⟩ := fdata
  let F := J*Real.toNNReal (1+6*(D:ℝ)*(2*X^qHead+1)*Real.exp 1)
  let H := exists_scaledSoundTrial_commonPhysicalCaps.choose*(freq^6*‖base‖)
  have H0 : 0 ≤ H := mul_nonneg exists_scaledSoundTrial_commonPhysicalCaps.choose_spec.1.le
    (mul_nonneg (pow_nonneg (zero_le_one.trans f1) 6) (norm_nonneg _))
  let BF := T*H*(F:ℝ)^4
  have BF0 : 0 ≤ BF := mul_nonneg (mul_nonneg hT.le H0) (pow_nonneg F.coe_nonneg 4)
  have F1 : 1 ≤ (F:ℝ) := by
    have non : 0 ≤ 6*(D:ℝ)*(2*X^qHead+1)*Real.exp 1 := by positivity
    change 1 ≤ (J:ℝ)*(↑(Real.toNNReal (1+6*(D:ℝ)*(2*X^qHead+1)*Real.exp 1)):ℝ)
    rw [Real.coe_toNNReal _ (add_nonneg zero_le_one non)]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast flowSpec.1) (le_add_of_nonneg_right non)
  have flowBudget : (F:ℝ) ≤ freq^2 :=
    flowCap.trans ((mul_le_mul_of_nonneg_right cflow (zero_le_one.trans f1)).trans_eq (sq freq).symm)
  have strictState (t : I) (x : Space) : c (t,x) ∈ Icc (3/4:ℝ) (5/4) ∧ ‖v (t,x)‖ ≤ 1/4 := by
    have here : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    rw [aC here,aV here]
    exact state (t,x) here
  exact @coreSpec.2 X μ T freq G hT (by linarith only [hf]) xcore xf hm μ1 mach time
    (div_le_div_of_nonneg_right ts hm.le) g1 gLog largeG base original.2 graphNorm
    c v sG.snd sG.fst Pc Pv spatial read strictState
    sharp (μ^2/freq) (Cq*μ^2) m0 m1 (mul_nonneg coerce.2.1.le (sq_nonneg _))
    (fun t x => (onSlab t x).2.1) hMass hMassSmall (fun t x => (onSlab t x).2.2.2) hCurve
    Env hEnv hMono hZero hRad' hBudget Φ F BF hFlow init fwd inv hF hInv jets disp second F1 flowBudget BF0 le_rfl

end ChaplyginBlowup.Seed
