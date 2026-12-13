import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup
import ChaplyginBlowup.SeedPreparedQuadraticReadout
import ChaplyginBlowup.SoundSpeedClosedAgmon
import ChaplyginBlowup.OuterSeedFiniteState

/-! Uniform velocity and reciprocal-density bounds on the already chosen
seed base. No second solution is selected to recover the quadratic grade. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem PreparedFiniteSeedHistory.closed_base_state
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
        {V : ℕ → SoundProfile} {support : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support →
      ∀ (t : Icc (0:ℝ) (τ/μ)) (x : Space),
        ‖w.v t x‖ ≤ K*μ ∧ ‖(w.ρ t x)⁻¹-1‖ ≤ K*μ^2 := by
  obtain ⟨Kv,Dv,hKv,_,vel⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 0
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨Kc,hKc,quad⟩ := exists_preparedAcoustic_closedQuadratic 5 1 hr hM hMt
    (by norm_num : (0:ℝ) < 1/2) zero_lt_one
  let K := max Kv (6*Real.sqrt Sobolev.agmonSphereCost*Kc)
  refine ⟨K,hKv.trans_le (le_max_left _ _),?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V support data
  have vGrades := vel hτ hμ hu data
  obtain ⟨_,_,⟨Z,Y,D,read,space,rep,dt,density,time,jets⟩,sol,_,_,sw,_,_,_,_,outside,_⟩ := data
  let T := τ/μ
  let I := Icc (0:ℝ) T
  let c (s : ℝ) (x : Space) := (w.ρ s x)⁻¹
  have hT : 0 < T := div_pos hτ hμ
  have hEq : SoundEquations w.v c T :=
    (solves_iff_sound_equations sol.positiveTime sol.smoothV sol.smoothRho sol.positiveRho).mp sol
  have repr (t : I) (x : Space) :
      w.v t x = (Z [] t x).snd ∧ c t x = 1+(Z [] t x).fst ∧ 1/2 ≤ c t x := by
    have h := read t x
    have v := congrArg (fun e : AcousticFibre => e.snd) h
    change w.v t x = (0:Space)+(Z [] t x).snd at v
    have σ := congrArg (fun e : AcousticFibre => e.fst) h
    have range := density t x
    have hp : 0 < w.ρ t x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) range.1
    exact ⟨v.trans (zero_add _),σ,(by norm_num : (1/2:ℝ) ≤ (3/2:ℝ)⁻¹).trans
      ((inv_le_inv₀ (by norm_num) hp).2 range.2)⟩
  obtain ⟨G,J,hG,_,bound⟩ := quad hT hμ hu w.v c hEq Z Y D repr space rep dt (fun l => by
    obtain ⟨F,hF,dF⟩ := time l
    exact ⟨F,hF,fun t => dF t hT.le⟩) jets
  have smooth (t : I) : ContDiff ℝ ∞ (c t) := by
    have eqc : c t = fun x => 1+(Z [] t x).fst := funext fun x => (repr t x).2.1
    rw [eqc]
    exact contDiff_const.add ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp
      (soundSpatialJets_contDiff _ (fun k x => space k t x) []))
  have cont (x : Space) : Continuous (fun t : I => c t x) := by
    have eqc : (fun t : I => c t x) = fun t : I => 1+(Z [] t x).fst := funext fun t => (repr t x).2.1
    rw [eqc]
    exact continuous_const.add ((WithLp.fstL 2 ℝ ℝ Space).continuous.comp
      ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp (Z []).continuous))
  have compact (t : I) (_ : (t:ℝ) < T) : HasCompactSupport (fun x => c t x-1) := by
    apply (isCompact_closedBall (0:Space) (2+T)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    have hnorm : 2+T < ‖x‖ := lt_of_not_ge (fun h => hn (by
      simpa only [Metric.mem_closedBall,dist_zero_right] using h))
    have rest := congrArg Prod.snd (outside t t.property x hnorm)
    change c t x = 1 at rest
    exact hx (sub_eq_zero.mpr rest)
  have close := soundSpeed_closedSup_of_gradientTraces hT (mul_nonneg hKc.le (sq_nonneg μ))
    (fun t : I => c t) smooth cont compact G hG (fun l hl => (bound l hl).1)
  intro t x
  have v := vGrades t 0 le_rfl [] x
  have v₀ : ‖w.v t x‖ ≤ Kv*μ := by
    simpa only [List.replicate_zero,orderedDerivativeWithin,List.map_nil,orderedDerivative,
      if_true,pow_one,List.length_nil,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using v
  exact ⟨v₀.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le),
    (close t x).trans ((mul_assoc _ Kc (μ^2)).ge.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg μ)))⟩

/-- The same corrected state has velocity of order μ and reciprocal-density
perturbation of order μ² as soon as the two *finite profile sums* pay their
own Mach grades. The zero sound component of the first packet is used. -/
theorem PreparedFiniteSeedHistory.closed_corrected_state
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X τ μ freq err : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 → 1 ≤ freq →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
        {V : ℕ → SoundProfile} {support : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support →
      let I := Icc (0:ℝ) (τ/μ)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let F (z : SpaceTime) (j : ℕ) := V j (phaseGraph freq φ z)
      let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • F z j
      ∀ (flow : Flow) (Av Ac : ℝ), err ≤ μ^2*freq⁻¹ →
      (∀ (t : I) x, ‖soundFibreEquiv ((flow.v t x,(flow.ρ t x)⁻¹)-U (t,x))‖ ≤ err) →
      (∀ (t : I) x, (∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j*‖(F (t,x) j).fst‖) ≤ Av*μ) →
      (∀ (t : I) x, (∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j*‖(F (t,x) j).snd‖) ≤ Ac*μ^2) →
      ∀ (t : I) x, ‖flow.v t x‖ ≤ (K+max Av Ac+1)*μ ∧
        ‖(flow.ρ t x)⁻¹-1‖ ≤ (K+max Av Ac+1)*μ^2 := by
  obtain ⟨K,hK,base⟩ := PreparedFiniteSeedHistory.closed_base_state (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  refine ⟨K,hK,?_⟩
  intro X τ μ freq err ht hμ hμone hf N w φ m a P₂ V support data I W F U flow Av Ac he hCorr hv hc t x
  have old := base ht hμ hμone data t x
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,_⟩ := data
  have hFirst : (F (t,x) 1).snd = 0 := by dsimp only [F]; rw [first]
  have h := seed_state_of_finite_profile_correction (zero_le_one.trans hf) (W (t,x))
    (flow.v t x,(flow.ρ t x)⁻¹) (F (t,x)) hFirst (hCorr t x)
  have e₂ := he.trans (mul_le_of_le_one_right (sq_nonneg μ) (inv_le_one_of_one_le₀ hf))
  have e₁ := e₂.trans (show μ^2 ≤ μ by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hμone hμ.le)
  have v := (hv t x).trans (mul_le_mul_of_nonneg_right (le_max_left Av Ac) hμ.le)
  have c := (hc t x).trans (mul_le_mul_of_nonneg_right (le_max_right Av Ac) (sq_nonneg μ))
  refine ⟨h.1.trans ((add_le_add (add_le_add old.1 v) e₁).trans_eq (by ring)),
    h.2.trans ((add_le_add (add_le_add old.2 c) e₂).trans_eq (by ring))⟩

end ChaplyginBlowup.Seed
