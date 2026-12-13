import ChaplyginBlowup.FirstPacketNextBackgroundOnChild
import ChaplyginBlowup.OuterScheduledPhysicalDerivativeClass

/-! Lu's scheduled all-order estimates on the actual corrected child,
its particle maps and the Jacobians of those same maps. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray Sobolev TimeSobolev Newton

/-- Closed time derivatives up to two and weighted spatial jets of every
order for the state and the four actual flow fields. -/
def FirstOuterScheduledPhysicalJets (T R y : ℝ) (f : Flow) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let I := Icc (0:ℝ) T
  let X (w : SpaceTime) := Φ w.1 w.2
  let ν := densityMeasure fun x => conjugatingWeight (5/4) R x^2
  let bound (m : ℕ) := (m.factorial:ℝ)^2*Real.exp (2*y^(7/8:ℝ)*(1+(m:ℝ)^16))
  let Pay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Space → E) (m : ℕ) :=
    let J := iteratedFDeriv ℝ m U
    MemLp J 2 ν ∧ lpNorm J 2 ν ≤ bound m ∧ ∀ x, conjugatingWeight (5/4) R x*‖J x‖ ≤ bound m
  Real.log R ≤ 2*y^(7/8:ℝ) ∧ ∀ (i : Fin 3) (t : I) m,
    Pay (fun x => iteratedDerivWithin i.val (fun s => flowSoundField f (s,x)) I (t:ℝ)) m ∧
    Pay (fun x => iteratedDerivWithin i.val (fun s => Φ s x-x) I (t:ℝ)) m ∧
    Pay (fun x => iteratedDerivWithin i.val (fun s => (Φ s).symm x-x) I (t:ℝ)) m ∧
    Pay (fun x => iteratedDerivWithin i.val (fun s => velocityJacobian X (s,x)-1) I (t:ℝ)) m ∧
    Pay (fun x => iteratedDerivWithin i.val (fun s => inverseFlowJacobian X (s,x)-1) I (t:ℝ)) m

/-- A single initialized physical particle flow carries all five scheduled estimates. -/
def FirstOuterScheduledParticleFlow (T R y Bflow : ℝ) (f : Flow) : Prop :=
  let I := Icc (0:ℝ) T
  let slab := I ×ˢ (univ : Set Space)
  ∃ (Φ : ℝ → Space ≃ₜ Space) (distortion : ℝ),
    let forward (w : SpaceTime) := Φ w.1 w.2
    let inverse (w : SpaceTime) := (Φ w.1).symm w.2
    1 ≤ distortion ∧ Real.log distortion ≤ Bflow ∧ (∀ x, forward (0,x) = x) ∧
    ClosedSlabFlowRegularity T forward (Function.uncurry f.v) ∧
    ContDiffOn ℝ ∞ forward slab ∧ ContDiffOn ℝ ∞ inverse slab ∧
    (∀ (t : I) x, ‖velocityJacobian forward (t,x)‖ ≤ distortion ∧
      ‖inverseFlowJacobian forward (t,x)‖ ≤ distortion) ∧
    FirstOuterScheduledPhysicalJets T R y f Φ

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 11000 in
set_option maxHeartbeats 25000000 in
theorem exists_first_outer_child_scheduled_physical_jets :
    ∃ Cw C₀ : ℝ, 0 < Cw ∧ 1 ≤ C₀ ∧ ∀ {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v))
      (hμ : 0 < μ) (_hz : 1 ≤ z)
      {R : ℝ} {hf : 1 ≤ outerLayerFrequency z 0} {hR : 1 ≤ R}
      {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
      {Rmean U Pparent P₀ ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ},
      0 ≤ Bphys → 0 ≤ γ → S/μ ≤ R → R ≤ P₀^(276:ℕ) →
      ∀ child : ExactOuterLayer μ z 1,
      IsFirstPacketExactOuterChild (old := old) ray hμ hf hR q bLin b hb N Rmean U Pparent P₀
        (Real.exp (z^(3/2:ℝ)/4)) ε X Ch εsolver Csolver Bphys γ Cq Dq child →
      let T := S/μ
      let y := outerFastScale z 1
      let G := 1+Real.log (outerLayerFrequency z 0)
      let d₀ := 1+bLin+9
      let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
      let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
      let price := Cw+dLow*Bphys+3
      ∀ {Corder Lorder : ℝ}, C₀*(1+price) ≤ Corder → 16*(1+Corder) ≤ Lorder → Lorder ≤ y^(1/8:ℝ) →
      FirstOuterScheduledParticleFlow T R y ((dLow*Bphys)*G) child.flow := by
  obtain ⟨Cw,hCw,physical⟩ := exists_first_outer_child_next_background_budget
  obtain ⟨C₀,hC₀,schedule⟩ := exists_closed_outer_state_flow_scheduled_envelope
  refine ⟨Cw,C₀,hCw,hC₀,?_⟩
  intro μ z S ℓ K old ray hμ hz R hf hR q bLin b hb N Rmean U Pparent P₀ ε X Ch εsolver
    Csolver Bphys γ Cq Dq hB hγ hTR hRprice child data T y G d₀ k₀ dLow price Corder Lorder hOrder hL hScale
  obtain ⟨_quarter,weighted,sm,speed,budget,Φ,D,hD,logD,start,regular,forward,inverse,dist⟩ :=
    physical ray hμ (zero_le_one.trans hz) hB hγ hTR hRprice child data
  have hy : 1 ≤ y := one_le_pow₀ hz
  have hdLow : 0 ≤ dLow := Nat.cast_nonneg _
  have priceNonneg : 0 ≤ price := add_nonneg (add_nonneg hCw.le (mul_nonneg hdLow hB)) (by norm_num)
  have paid := schedule (T := T) (a := 5/4) (R := R) (B := Cw*G) (Bflow := (dLow*Bphys)*G)
    (speed := 1) (K := D) (y := y) (C := price) (Cq := Corder) (L := Lorder) (f := child.flow)
    ray.time_pos (by norm_num) (by norm_num) (max_le hR hTR) (by norm_num) le_rfl hD logD hy
    priceNonneg hOrder hL hScale budget weighted sm speed Φ start regular forward inverse dist
  exact ⟨Φ,D,hD,logD,start,regular,forward,inverse,dist,paid⟩

end ChaplyginBlowup.Seed
