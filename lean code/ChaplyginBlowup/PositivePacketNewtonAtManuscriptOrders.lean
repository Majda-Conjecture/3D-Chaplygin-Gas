import ChaplyginBlowup.ActualFiniteProfileFactorOnThePrescribedFrequency
import ChaplyginBlowup.FourthPacketNewtonOnCorrectedParent

/-! The positive Newton steps and their finite profile words at the
orders prescribed by a single Mach number in §6.5. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

/-- After paying this order's costs, the next parent again has unit
coefficients in the flow and logarithmic radius tests. The same radius
also fits in a quarter power of the current prescribed frequency. -/
theorem eventually_positive_packet_successor_costs (C R : ℝ) :
    ∀ᶠ v : ℝ in atTop,
      C*(1+Real.log (outerLayerFrequency v 1)) ≤ 1+(outerFastScale v 1)^2 ∧
      Real.exp (R*v^2) ≤ Real.exp ((outerFastScale v 1)^2) ∧
      Real.exp (R*v^2) ≤ Real.exp ((outerFastScale v 1)^(3/2:ℝ)/4) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*C),
    eventually_ge_atTop R,eventually_ge_atTop (4*R)] with v hv hC hR quarter
  have non := zero_le_one.trans hv
  have v2 : v ≤ v^2 := le_self_pow₀ hv (by decide : (2:ℕ) ≠ 0)
  have clock := log_second_packet_frequency_eq non
  have power : (outerFastScale v 1)^(3/2:ℝ) = v^3 := by
    simpa only [outerLayerFrequency,Real.log_exp] using clock
  rw [clock,power]
  change C*(1+v^3) ≤ 1+(v^2)^2 ∧ Real.exp (R*v^2) ≤ Real.exp ((v^2)^2) ∧ _
  refine ⟨?_,Real.exp_le_exp.mpr ?_,Real.exp_le_exp.mpr ?_⟩
  · calc
      _ ≤ (v/2)*(1+v^3) := mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)
      _ ≤ (v/2)*(2*v^3) := mul_le_mul_of_nonneg_left (by linarith only [one_le_pow₀ hv (n := 3)])
        (div_nonneg non zero_le_two)
      _ ≤ _ := by linarith only [show (v/2)*(2*v^3) = (v^2)^2 by ring]
  · simpa only [sq (v^2)] using mul_le_mul_of_nonneg_right (hR.trans v2) (sq_nonneg v)
  · calc
      _ ≤ (v/4)*v^2 := mul_le_mul_of_nonneg_right (by linarith only [quarter]) (sq_nonneg v)
      _ = _ := by ring

/-- Read the words kept by the finite profile at its own measured costs.
The time order here ranges from zero to three, as in the finite-state
and normalized-residual readout. -/
def PacketRetainedWordsAtFrequency (N k : ℕ) (bound freq δ : ℝ) : Prop :=
  ∀ {T a R : ℝ} {X normal : SpaceTime → Space} {support : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    {lead : SoundProfile} (P : ClosedSoundProfilePrefix T a R N N X normal support old φ amp lead)
    {U Ugrad : ℝ}, 1 ≤ Ugrad → Ugrad ≤ U → U ≤ bound → P.CommonCostBound U Ugrad →
    ∀ (t : Icc (0:ℝ) T) {i m : ℕ}, i ≤ 3 → m+i ≤ k → P.retainedWordNormSum t i m ≤ freq^δ

open InnerProductSpace Ray in
/-- Evaluate the scheduled word bounds on the finite means and oscillations
whose phase sum is the trial used by the exact Newton solution. -/
theorem IsOuterPacketFiniteTrial.retained_words
    {μ z R E δ : ℝ} {j N k : ℕ} {parent : ExactOuterLayer μ z (j+1)}
    {Φ : ℝ → Space ≃ₜ Space} {hT : 0 < parent.nextPacketStop} {trial : SpaceTime → SoundState}
    (literal : IsOuterPacketFiniteTrial parent Φ hT R E N trial)
    (words : PacketRetainedWordsAtFrequency N k (E*outerFastScale z (j+1)) (outerLayerFrequency z (j+1)) δ) :
    let u := outerFastScale z (j+1)
    let freq := outerLayerFrequency z (j+1)
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*parent.target,0)
      (EulerPacketCrossProduct.cross parent.normal parent.amplitudeDirection)
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
    let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    ∃ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
          (fun w : SpaceTime => (parent.flow.ρ w.1 w.2)⁻¹) (Function.uncurry parent.flow.v))
      (Ψ : ℝ → Space ≃ₜ Space) (Rmean : ℝ) (amp : Icc (0:ℝ) parent.nextPacketStop → ℝ)
      (lead : SoundProfile),
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∃ P : ClosedSoundProfilePrefix parent.nextPacketStop (5/4) Rmean N N (fun w => Ψ w.1 w.2)
          normal (Metric.closedBall 0 (Real.exp (-8*u)/2)) old φ amp lead,
        EqOn Ψ Φ (Icc (0:ℝ) parent.nextPacketStop) ∧ R ≤ Rmean ∧
        trial = (fun w => old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
          (P.mean i w+P.oscillation i (phaseGraph freq φ w))) ∧
        ∀ (t : Icc (0:ℝ) parent.nextPacketStop) {i m : ℕ}, i ≤ 3 → m+i ≤ k →
          P.retainedWordNormSum t i m ≤ freq^δ := by
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := literal
  obtain ⟨coeff,Ψ,g,Rmean,U,Ugrad,paths,oldR,_,one,grad,price,_,_,P,_,_,common,_,ident⟩ := data
  exact ⟨coeff,Ψ,Rmean,_,_,P,paths,oldR,ident.symm,words P one grad price common⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- Use one cutoff for both first and positive packets and the manuscript's
greatest eligible order at every layer. The positive steps are provided by
the physical Newton solver. The first-packet input may use the supplied
cutoff and the same Mach exponent. -/
theorem exists_positive_newton_at_manuscript_orders
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) (CH : ℝ)
    {D allowance spatialShift Cgraph δ : ℝ} (hD : 0 < D) (share : 0 < allowance)
    (hShift : 0 ≤ spatialShift) (hGraph : 1 ≤ Cgraph) (hδ : 0 < δ)
    (q₀ : ℕ) (hq₀ : 2 ≤ q₀)
    (firstCutoff firstBase : ℕ → ℕ) (firstCost firstMajor : ℕ → ℝ)
    (firstPacket firstProfile : ℕ → ℕ → ℝ)
    {First : ℕ → ℕ → ℝ → Prop}
    (start : ∀ p, q₀ ≤ p → ∀ n, firstCutoff p ≤ n → ∀ᶠ μ : ℝ in 𝓝[>] 0, First p n μ)
    (includeProfileCost : Bool := false) :
    ∃ (loss Cnew E Rexp : ℕ → ℝ) (N : ℕ → ℕ),
      (∀ p, 0 < loss p ∧ 1 ≤ Cnew p ∧ 0 < E p ∧ 1 ≤ Rexp p ∧
        firstCutoff p ≤ N p ∧ 6 ≤ N p ∧ loss p+(p:ℝ)+20 ≤ N p) ∧
      let base p := max (firstBase p) (max (p+6) (max (bStar+6) (bLin+10)))
      let r p := outerPacketProfileReadoutOrder (base p) p (N p) spatialShift
      let C p := max (firstCost p) (max (Cnew p) (loss p))
      let form p := outerProfileFormExponent (r p) (N p) spatialShift
        (finiteProfileTerminalLevel Cgraph (max 1 (firstMajor p)) (N p) 101) 1
      ∃ Lpkt : ℕ → ℝ, (∀ p, max 1 (firstPacket p (N p)) ≤ Lpkt p) ∧
        let L := outerManuscriptFiniteOrderCost q₀ C Lpkt form r
        (∀ p : ℕ, (p:ℝ) ≤ L p) ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
          let z := (μ^(-1/D))^(1/4:ℝ)
          let q := outerManuscriptDerivativeOrder z q₀ L
          2 ≤ z ∧ outerPacketWindowThreshold ≤ z ∧ Monotone q ∧ Tendsto q atTop atTop ∧
          First (q 0) (N (q 0)) μ ∧
          (∀ j, let p := q j
            (p:ℝ)+spatialShift*((N p:ℝ)+1) ≤ r p ∧
            firstPacket p (N p) ≤ L p ∧
            L p ≤ Real.sqrt (Real.sqrt (outerFastScale z j)) ∧
            PacketRetainedWordsAtFrequency (N p) (r p) ((if includeProfileCost then max (firstProfile p (N p)) (E p) else E p)*outerFastScale z j)
                (outerLayerFrequency z j) δ) ∧
          ∀ j, let p := q (j+1)
            let v := outerFastScale z j
            let u := outerFastScale z (j+1)
            q₀ ≤ p ∧ OuterPacketNewtonAtLayer basis bLin bStar hLin CH 1 1
              (loss p) (Cnew p) (E p) (Rexp p) allowance p (N p) z j ∧
              Cnew p*(1+Real.log (outerLayerFrequency z (j+1))) ≤ 1+u^2 ∧
              Real.exp (Rexp p*v^2) ≤ Real.exp (u^2) ∧
              Real.exp (Rexp p*v^2) ≤ Real.exp (u^(3/2:ℝ)/4) := by
  classical
  choose loss Cnew Nmin hLoss hCnew six minOrder allCutoffs using fun p : ℕ =>
    exists_corrected_outer_packet_at_local_scale basis bLin bStar hLin CH 1 1 zero_le_one zero_le_one
      (max 1 p) (le_max_left _ _) allowance share
  let N (p : ℕ) := max (Nmin p) (firstCutoff p)
  choose E Rexp hE hR ready using fun p : ℕ => allCutoffs p (N p) (le_max_left _ _)
  have cut (p : ℕ) : 6 ≤ N p := (six p).trans (le_max_left _ _)
  have order (p : ℕ) : loss p+(p:ℝ)+20 ≤ (N p:ℝ) := calc
    _ ≤ loss p+(max 1 p:ℕ)+20 := add_le_add (add_le_add le_rfl (Nat.cast_le.mpr (le_max_right _ _))) le_rfl
    _ ≤ _ := (minOrder p).trans (Nat.cast_le.mpr (le_max_left _ _))
  refine ⟨loss,Cnew,E,Rexp,N,fun p => ⟨hLoss p,hCnew p,hE p,hR p,le_max_right _ _,cut p,order p⟩,?_⟩
  intro base r C form
  let major (p : ℕ) := max 1 (firstMajor p)
  let profile (p n : ℕ) := max (firstProfile p n) (E p)
  have hC (p : ℕ) : 0 ≤ C p :=
    zero_le_one.trans ((hCnew p).trans ((le_max_left _ _).trans (le_max_right _ _)))
  let Next (_ p : ℕ) (v : ℝ) : Prop :=
    q₀ ≤ p ∧ (∀ {z : ℝ}, outerPacketWindowThreshold ≤ z → ∀ j, v ≤ outerFastScale z j →
      OuterPacketNewtonAtLayer basis bLin bStar hLin CH 1 1 (loss p) (Cnew p) (E p) (Rexp p) allowance p (N p) z j) ∧
    Cnew p*(1+Real.log (outerLayerFrequency v 1)) ≤ 1+(outerFastScale v 1)^2 ∧
    Real.exp (Rexp p*v^2) ≤ Real.exp ((outerFastScale v 1)^2) ∧
    Real.exp (Rexp p*v^2) ≤ Real.exp ((outerFastScale v 1)^(3/2:ℝ)/4)
  have next (q p : ℕ) (hp : q₀ ≤ p) (hpq : p ≤ q) : ∀ᶠ v : ℝ in atTop, Next p q v := by
    have eligible := hp.trans hpq
    have atOrder := ready q
    rw [max_eq_right ((one_le_two.trans hq₀).trans eligible)] at atOrder
    filter_upwards [atOrder,eventually_positive_packet_successor_costs (Cnew q) (Rexp q)] with v solve costs
    exact ⟨eligible,fun hz j large => solve hz j large,costs⟩
  obtain ⟨Lpkt,cover,chosen⟩ := exists_common_schedule_for_measured_finite_profile_words
    (initial := outerPacketWindowThreshold) hD hShift hGraph hδ 101 q₀ base N C major profile
    (fun n p => firstPacket p n) (fun p n => max (firstPacket p n) (max (Rexp p) (Cnew p)))
    hC (fun _ => le_max_left _ _)
    (First := fun p μ => First p (N p) μ) (Next := Next)
    (fun p hp => start p hp (N p) (le_max_right _ _)) next
  refine ⟨Lpkt,cover,?_⟩
  intro L
  have paidOrder := le_outerManuscriptFiniteOrderCost_order q₀ C Lpkt form r hC
    (fun p => zero_le_one.trans ((le_max_left _ _).trans (cover p))) (fun _ => zero_le_one.trans (le_max_left _ _))
  refine ⟨paidOrder,?_⟩
  filter_upwards [chosen] with μ chosenAt
  intro z q
  obtain ⟨hz,global,mono,unbounded,firstAt,stages⟩ := chosenAt
  refine ⟨hz,global,mono,unbounded,firstAt,?_,?_⟩
  · intro j p
    obtain ⟨_,_,shift,stage,cap,words⟩ := stages j
    refine ⟨shift,(le_max_left _ _).trans stage,cap,?_⟩
    intro T a R X normal support old φ amp lead P U Ugrad one grad top common t i m hi length
    have posU := zero_le_one.trans (one.trans grad)
    have uPos := zero_le_one.trans ((one_le_two.trans hz).trans (initial_scale_le_outerFastScale (one_le_two.trans hz) j))
    have within : U ≤ profile p (N p)*outerFastScale z j := by
      cases includeProfileCost with
      | false => exact top.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) uPos)
      | true => exact top
    have M := one_le_finiteSoundProfileLevelMajorant (show (1:ℝ) ≤ 1 from le_rfl) (N p) 101 (N p-2)
    have widen := le_mul_of_one_le_left posU M
    have wideGrad := le_mul_of_one_le_left (zero_le_one.trans one) M
    exact ((words (r p) le_rfl).2 U posU within).2.2 P
      ((by decide : 2 ≤ 6).trans (cut p)) le_rfl (le_max_left _ _) (one.trans grad) grad
      (common.mono widen wideGrad) t hi length
  · intro j p v u
    obtain ⟨eligible,solve,costs⟩ := (stages j).1
    exact ⟨eligible,solve global j le_rfl,costs⟩

end ChaplyginBlowup.Seed
