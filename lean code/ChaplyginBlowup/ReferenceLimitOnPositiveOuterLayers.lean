import ChaplyginBlowup.PhysicalClockOnTheActualPositiveLayers
import ChaplyginBlowup.OuterReferenceFromExactLayers
import ChaplyginBlowup.OuterInitialSobolevOfPhysicalLimit
import ChaplyginBlowup.OuterVorticalCompactTransfer
import ChaplyginBlowup.LockedTheorem11Conclusions
import ChaplyginBlowup.PhysicalStageStateCurves
import ChaplyginBlowup.OuterMachRadialCosts

/-! The positive layers have a common smooth reference solution and a
closed velocity and density endpoint before using a seed-to-first Fourier
comparison. The same physical times and fields are used in the limit. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology ENNReal ZeroAtInfty RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem outerFastScale_from_layer (z : ℝ) (j n : ℕ) :
    outerFastScale (outerFastScale z j) n = outerFastScale z (n+j) := by
  induction n with
  | zero => simp [outerFastScale]
  | succ n ih =>
    rw [Nat.succ_add]
    exact congrArg (fun v : ℝ => v^2) ih

/-- Take the spatial supremum on the same closed window, using the actual
second layer's decay at infinity and its radial gradient envelope. -/
private theorem state_bound_from_envelope {μ z T δ : ℝ} {n : ℕ} (stage : ExactOuterLayer μ z n)
    (radial : SeedSpatialRadialEnvelope stage.nextPacketStop (ENNReal.ofReal δ) stage.flow) (hδ : 0 ≤ δ)
    (inside : T ≤ stage.nextPacketStop) (withinStage : T < stage.target+6*outerSlowWidth z n/μ)
    (V : C(Icc (0:ℝ) T,C₀(Space,Space))) (C : C(Icc (0:ℝ) T,C₀(Space,ℝ)))
    (v : ∀ t x, V t x = stage.flow.v t x) (c : ∀ t x, C t x = (stage.flow.ρ t x)⁻¹-1) :
    ∀ t x, ‖V t x‖ ≤ δ ∧ ‖C t x‖ ≤ δ := by
  obtain ⟨B,_,_,pos,integrable,budget,grad⟩ := radial
  have integral : (∫ r in Ioi (0:ℝ), B r) ≤ δ := by
    have h := (le_self_add : eLpNorm B 1 _ ≤ _).trans budget
    have id : (∫ r in Ioi (0:ℝ), B r) = (eLpNorm B 1 (volume.restrict (Ioi (0:ℝ)))).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall pos) integrable.1,eLpNorm_one_eq_lintegral_enorm]
      exact congrArg ENNReal.toReal (lintegral_congr fun r => (Real.enorm_of_nonneg (pos r)).symm)
    exact id.trans_le ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hδ))
  intro t x
  have live : (t:ℝ) ∈ Ico 0 (stage.target+6*outerSlowWidth z n/μ) := ⟨t.property.1,t.property.2.trans_lt withinStage⟩
  let r : Icc (0:ℝ) stage.nextPacketStop := ⟨t,t.property.1,t.property.2.trans inside⟩
  have vEq : (V t : Space → Space) = stage.flow.v t := funext (v t)
  have cEq : (C t : Space → ℝ) = fun y => (stage.flow.ρ t y)⁻¹-1 := funext (c t)
  have vs : ‖V t‖ ≤ ∫ s in Ioi (0:ℝ), B s := by
    apply c0_norm_le_radialEnvelope _ ?_ integrable pos ?_
    · rw [vEq]; exact (stage.solves.smoothV_slice live).of_le (by simp)
    · rw [vEq]
      exact fun y => (le_add_of_nonneg_right (norm_nonneg _)).trans (grad r y)
  have cs : ‖C t‖ ≤ ∫ s in Ioi (0:ℝ), B s := by
    apply c0_norm_le_radialEnvelope _ ?_ integrable pos ?_
    · rw [cEq]
      have density : ContDiff ℝ ∞ (stage.flow.ρ t) :=
        stage.solves.smoothRho.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨live,mem_univ y⟩)
      exact ((density.inv fun y => (stage.solves.positiveRho t live y).ne').sub contDiff_const).of_le (by simp)
    · rw [cEq]
      intro y
      rw [fderiv_sub_const]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (grad r y)
  exact ⟨((V t).toBCF.norm_coe_le_norm x).trans (vs.trans integral),((C t).toBCF.norm_coe_le_norm x).trans (cs.trans integral)⟩

/-- Qualitative conclusions on these very positive layers, with the first
physical target included in the lifespan and the Sobolev tails. -/
structure ReferenceOnPositiveOuterLayers {μ z : ℝ} {q : ℕ → ℕ}
    (stages : PositiveOuterLayers μ z q) (w : Flow) : Prop where
  lifespan : 0 < stages.limitTime ∧ stages.limitTime ≤ μ⁻¹
  increasing : StrictMono (fun n => (stages.layer n).target)
  time_limit : Tendsto (fun n => (stages.layer n).target) atTop (𝓝 stages.limitTime)
  old_sobolev : stages.hasPreterminalSobolevTails stages.limitTime
  solves : SolvesOn w stages.limitTime
  maximal : MaximalFrom w w.trace stages.limitTime
  blowup : OriginBlowup w stages.limitTime
  gradient : GradientBlowup w stages.limitTime
  endpoint : EndpointState w stages.limitTime
  initial_curl : curl w.trace.v 0 ≠ 0
  center : ∀ t ∈ Ico 0 stages.limitTime, w.v t 0 = 0
  initial_sobolev : ∀ m, MemLp (iteratedFDeriv ℝ m w.trace.v) 2 (volume : Measure Space) ∧
    MemLp (iteratedFDeriv ℝ m (fun x => w.trace.ρ x-1)) 2 (volume : Measure Space)
  physical_limit : ∀ t ∈ Ico 0 stages.limitTime, ∀ x,
    Tendsto (fun n => (stages.layer n).flow.v t x) atTop (𝓝 (w.v t x)) ∧
    Tendsto (fun n => (stages.layer n).flow.ρ t x) atTop (𝓝 (w.ρ t x))
  peaks : ∀ᶠ n : ℕ in atTop, μ*outerShearSize z (n+4)/4 ≤ ‖curl (w.v (stages.layer (n+4)).target) 0‖

/-- Closed sound speed relative to rest on the given density endpoint. -/
def HasClosedReferenceSound {T : ℝ} (e : EndpointPair T) : Prop :=
  ∃ c : C(Icc (0:ℝ) T,C₀(Space,ℝ)), ∀ t x,
    c t x = (1+e.2 t x)⁻¹-1 ∧ ‖c t x‖ ≤ 1/4 ∧
      4/5 ≤ 1+e.2 t x ∧ 1+e.2 t x ≤ 4/3

set_option maxRecDepth 24000 in
set_option maxHeartbeats 14000000 in
/-- The physical limit of the constructed positive layers. The uniform
small-Mach Fourier estimate relative to the original seed is separate. -/
theorem eventually_reference_with_closed_sound_on_positive_layers {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {q : ℕ → ℕ} (stages : PositiveOuterLayers μ z q),
        Monotone q → Tendsto q atTop atTop → 3 ≤ q 2 →
        ∃ w : Flow, ReferenceOnPositiveOuterLayers stages w ∧
          ∀ e : EndpointPair stages.limitTime, e.restrictsTo w → HasClosedReferenceSound e := by
  let Krad : ℝ := 5*(2*(64*Real.exp 6+1)+3)
  have hRad : 0 < Krad := by dsimp [Krad]; positivity
  have near : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have small : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ^2 ≤ 1/8 := by
    have shrink := (near.pow 2).eventually_le_const (by norm_num : (0:ℝ)^2 < 1/8)
    exact shrink
  filter_upwards [eventually_positive_outer_layer_clocks hD,
    eventually_outerLayerRadialCost_mach_budget hD hRad (zero_lt_one : (0:ℝ)<1),self_mem_nhdsWithin,small]
    with μ clocks radial positive little
  intro z q stages orders unbounded three
  let T := stages.limitTime
  have hμ : 0 < μ := positive
  obtain ⟨hz,_,monotone,times,hT,life,_,_,windows,_⟩ := clocks stages
  let L := stages.layer
  let u n := (L (n+2)).flow
  let τ n := (L (n+2)).target
  let stop n := τ n+6*outerSlowWidth z (n+2)/μ
  let v := outerFastScale z 2
  have hv : 2 ≤ v := hz.trans (initial_scale_le_outerFastScale (one_le_two.trans hz) 2)
  have freq (n : ℕ) : outerLayerFrequency v n = outerLayerFrequency z (n+2) :=
    congrArg (fun a : ℝ => Real.exp (a^(3/2:ℝ))) (outerFastScale_from_layer z 2 n)
  have amp (n : ℕ) : outerPeakAmplitude v n = outerShearSize z (n+3) :=
    congrArg Real.exp (outerFastScale_from_layer z 2 n)
  have inside n : T < stop n := (windows (n+2)).2.2
  have live n : SolvesOn (u n) (stop n) := (L (n+2)).solves
  have hτ : Monotone τ := fun _ _ h => monotone.monotone (Nat.add_le_add_right h 2)
  have τlimit : Tendsto τ atTop (𝓝 T) := times.comp (tendsto_add_atTop_nat 2)
  have curves n :
      ∃ (V : C(Icc (0:ℝ) T,C₀(Space,Space))) (C : C(Icc (0:ℝ) T,C₀(Space,ℝ))),
        (∀ t x, V t x = (u n).v t x) ∧ ∀ t x, C t x = ((u n).ρ t x)⁻¹-1 := by
    obtain ⟨a,R,M,ha,hR,cost⟩ := (L (n+2)).weighted
    exact exists_state_curves_of_weighted_stage (live n) (inside n) ha hR (M := M)
      (fun t ht => cost t ⟨ht.1,ht.2.trans_lt (inside n)⟩)
  choose V C hV hC using curves
  have window : T ≤ (L 2).nextPacketStop := by
    change T ≤ (L 2).nextPacketTarget+6*outerSlowWidth z 3/μ
    rw [← (show (L 3).target = (L 2).nextPacketTarget from (stages.step 1).nextTarget)]
    exact (windows 3).2.2.le
  have base := state_bound_from_envelope (L 2) stages.secondRadial (by norm_num)
    window (inside 0) (V 0) (C 0) (hV 0) (hC 0)
  let B n := (stages.step (n+1)).envelope
  have cost n : (∫ r in Ioi (0:ℝ), B n r) ≤ outerLayerRadialCost Krad z (n+2) := (stages.step (n+1)).radialBudget
  have tail : Summable (fun n => outerLayerRadialCost Krad z (n+2)) := (summable_nat_add_iff 2).mpr radial.1
  have sum := Summable.of_nonneg_of_le (fun n => integral_nonneg (stages.step (n+1)).nonnegative) cost tail
  have total : (∑' n, ∫ r in Ioi (0:ℝ), B n r) ≤ μ^2 := by
    apply (sum.tsum_le_tsum cost tail).trans
    have non (i : ℕ) : 0 ≤ outerLayerRadialCost Krad z i := mul_nonneg hRad.le (Real.exp_nonneg _)
    have smaller := (le_add_of_nonneg_left (Finset.sum_nonneg fun i (_ : i ∈ Finset.range 2) => non i)).trans_eq
      (radial.1.sum_add_tsum_nat_add 2)
    exact smaller.trans (by simpa only [one_mul] using radial.2.le)
  have historyBound n : ‖spatialSobolevTraceSize (stages.step (n+1)).velocity (q (n+2))+
      spatialSobolevTraceSize (stages.step (n+1)).sound (q (n+2))‖ ≤ (outerLayerFrequency v n)⁻¹ := by
    rw [freq]; exact (stages.step (n+1)).historyBound
  choose err old errSize peak using fun n : ℕ => (stages.step (n+2)).peak
  obtain ⟨w,sol,maximal,blow,gradient,endpoint,limit,peaks,vEnd,cEnd,rEnd,describes,bounds⟩ :=
    exists_referenceFlow_from_exact_layers (K := outerPacketVelocityGradientCost) hv hμ hT u stop τ inside live hτ
      (fun n => (windows (n+2)).1) τlimit (fun n => q (n+2)) (fun _ _ le => orders (Nat.add_le_add_right le 2))
      (unbounded.comp (tendsto_add_atTop_nat 2)) three (fun n => (stages.step (n+1)).velocity)
      (fun n => (stages.step (n+1)).sound) (fun n => (stages.step (n+1)).velocitySpatial)
      (fun n => (stages.step (n+1)).soundSpatial) (fun n => (stages.step (n+1)).velocityRep)
      (fun n => (stages.step (n+1)).soundRep) historyBound V C hV hC B (fun n => (stages.step (n+1)).integrable)
      (fun n => (stages.step (n+1)).nonnegative) sum total (fun t x => (base t x).1) (fun t x => (base t x).2)
      (by linarith only [little]) (by linarith only [little])
      (fun n t x => (le_add_of_nonneg_right (norm_nonneg _)).trans ((stages.step (n+1)).radialGradient t
        ⟨t.property.1,t.property.2.trans_lt (inside (n+1))⟩ x))
      (fun n t x => (le_add_of_nonneg_left (norm_nonneg _)).trans ((stages.step (n+1)).radialGradient t
        ⟨t.property.1,t.property.2.trans_lt (inside (n+1))⟩ x))
      (fun n => (L (n+4)).normal) (fun n => (L (n+4)).amplitudeDirection) (fun n => (L (n+4)).normalUnit)
      (fun n => (L (n+4)).amplitudeUnit) (fun n => (L (n+4)).perpendicular) (fun n => (L (n+4)).parentGradient)
      err (fun n => by rw [amp]; exact old n) (fun n => by rw [freq]; exact errSize n)
      (fun n => by rw [amp]; exact peak n)
  have cover (t : ℝ) (ht : t ∈ Ico 0 T) : ∃ j, t < τ j := (τlimit.eventually (Ioi_mem_nhds ht.2)).exists
  have initial := (outer_initial_sobolev_of_physical_limit hv u stop τ hτ live
    (fun j n _ => (windows (j+2)).1.2.trans (inside n)) cover (fun n => q (n+2))
    (fun _ _ le => orders (Nat.add_le_add_right le 2)) (unbounded.comp (tendsto_add_atTop_nat 2))
    (fun n => (stages.step (n+1)).velocity) (fun n => (stages.step (n+1)).sound)
    (fun n => (stages.step (n+1)).velocitySpatial) (fun n => (stages.step (n+1)).soundSpatial)
    (fun n => (stages.step (n+1)).velocityRep) (fun n => (stages.step (n+1)).soundRep)
    historyBound hT (fun n => (windows (n+2)).1.1) (fun n => (L (n+2)).initialRegularity)
    w sol endpoint (limit 0 ⟨le_rfl,hT⟩)).1
  have center := center_velocity_eq_zero_of_odd_layers u (fun t ht => Eventually.of_forall fun n =>
    (L (n+2)).odd t ⟨ht.1,ht.2.trans (inside n)⟩) (fun t ht => (limit t ht 0).1)
  have closedSound (e : EndpointPair stages.limitTime) (rep : e.restrictsTo w) : HasClosedReferenceSound e := by
    obtain ⟨_,_,_,_,unique⟩ := (endpointState_iff_unique_extension_with_uniform_bound hT).mp endpoint
    have same : e = (vEnd,rEnd) := (unique e rep).trans (unique (vEnd,rEnd) describes).symm
    refine ⟨cEnd,?_⟩
    intro t x
    have density : 1+e.2 t x = (1+cEnd t x)⁻¹ := by
      rw [same]
      change 1+rEnd t x = _
      linarith only [(bounds t x).1]
    have sound : ‖cEnd t x‖ ≤ 1/4 := by linarith only [(bounds t x).2.2.1,little]
    have abs := abs_le.mp sound
    have positive : 0 < 1+cEnd t x := by linarith only [abs.1]
    rw [density,inv_inv,add_sub_cancel_left]
    have lo := (inv_le_inv₀ (by norm_num : (0:ℝ) < 5/4) positive).mpr
      (show 1+cEnd t x ≤ 5/4 by linarith only [abs.2])
    have hi := (inv_le_inv₀ positive (by norm_num : (0:ℝ) < 3/4)).mpr
      (show 3/4 ≤ 1+cEnd t x by linarith only [abs.1])
    exact ⟨rfl,sound,by norm_num at lo ⊢; exact lo,by norm_num at hi ⊢; exact hi⟩
  refine ⟨w,?_,closedSound⟩
  refine ⟨⟨hT,life⟩,monotone,times,stages.preterminal_sobolev_tails hz orders unbounded monotone.monotone times,
    sol,maximal,blow,gradient,endpoint,sol.initial_curl_ne_zero_of_center_blowup center blow,center,initial,?_,?_⟩
  · intro t ht x
    exact ⟨(tendsto_add_atTop_iff_nat 2).mp (limit t ht x).1,(tendsto_add_atTop_iff_nat 2).mp (limit t ht x).2⟩
  · filter_upwards [peaks] with n bound
    rwa [amp] at bound

theorem eventually_reference_on_positive_outer_layers {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {q : ℕ → ℕ} (stages : PositiveOuterLayers μ z q),
        Monotone q → Tendsto q atTop atTop → 3 ≤ q 2 →
        ∃ w : Flow, ReferenceOnPositiveOuterLayers stages w := by
  filter_upwards [eventually_reference_with_closed_sound_on_positive_layers hD] with μ build
  intro z q stages orders unbounded three
  obtain ⟨w,ref,_⟩ := build stages orders unbounded three
  exact ⟨w,ref⟩

/-- The extension is on the endpoint of any supplied reference of this very
sequence. Agreement of the physical layers identifies both components. -/
theorem eventually_closed_sound_on_actual_reference {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {q : ℕ → ℕ} {stages : PositiveOuterLayers μ z q} {w : Flow},
        ReferenceOnPositiveOuterLayers stages w → Monotone q → Tendsto q atTop atTop → 3 ≤ q 2 →
        ∀ e : EndpointPair stages.limitTime, e.restrictsTo w → HasClosedReferenceSound e := by
  filter_upwards [eventually_reference_with_closed_sound_on_positive_layers hD] with μ build
  intro z q stages w ref orders unbounded three e rep
  obtain ⟨u,other,sound⟩ := build stages orders unbounded three
  apply sound e
  intro t before x
  obtain ⟨vel,rho⟩ := ref.physical_limit t ⟨t.property.1,before⟩ x
  obtain ⟨vel',rho'⟩ := other.physical_limit t ⟨t.property.1,before⟩ x
  obtain ⟨ev,er⟩ := rep t before x
  exact ⟨ev.trans (tendsto_nhds_unique vel vel'),er.trans (congrArg (fun a : ℝ => a-1) (tendsto_nhds_unique rho rho'))⟩

end ChaplyginBlowup.Seed
