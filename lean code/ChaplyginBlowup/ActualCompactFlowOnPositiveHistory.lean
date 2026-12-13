import ChaplyginBlowup.ActualVorticityPeaksOnPositiveHistory
import ChaplyginBlowup.CompactEndpointOnTheActualReferenceHistory
import ChaplyginBlowup.CompactPhysicalFourierApproximation

/-! Apply finite propagation and the exterior cutoff to the reference
obtained from the actual positive packets. Keep the reference Fourier
representatives and the approximation error of these particular data. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev Gluing

/-- The two solutions agree inside the finite propagation radius, at their
closed endpoints, and at every physical origin peak. The Fourier bound is
relative to the actual reference trace at the specified Mach number. -/
structure CompactOnPositiveHistory {μ z : ℝ} {q : ℕ → ℕ} (s : ℝ)
    (stages : PositiveOuterLayers μ z q) (u exterior v : Flow) (R : ℝ)
    (e f : EndpointPair stages.limitTime) : Prop where
  radius : 8*(1+3*stages.limitTime) < R
  exterior_solves : SolvesOn exterior (2*stages.limitTime)
  exterior_trace : exterior.trace = compactExteriorData R u.trace
  exterior_small : ∀ t ∈ Icc 0 (2*stages.limitTime), ∀ x, ‖exterior.v t x‖+‖(exterior.ρ t x)⁻¹-1‖ ≤ μ^2
  exterior_initial : dataSize 4 exterior.trace < ENNReal.ofReal (μ^2/2)
  join_eq : v = join u exterior (R/2)
  trace_eq : v.trace = compactReferenceData R u.trace
  initial : InitialDataConditions v.trace
  solves : SolvesOn v stages.limitTime
  regular : v.SobolevRegularity s stages.limitTime
  maximal : MaximalFrom v v.trace stages.limitTime
  gradient : GradientBlowup v stages.limitTime
  blowup : OriginBlowup v stages.limitTime
  nonzero : curl v.trace.v 0 ≠ 0
  inside : ∀ t x, ‖x‖ < R/2 → v.v t x = u.v t x ∧ v.ρ t x = u.ρ t x
  peaks : ∀ n, μ*outerShearSize z (n+1)/4 ≤ ‖curl (v.v (stages.layer (n+1)).target) 0‖
  endpoint : EndpointState v stages.limitTime
  restricts : f.restrictsTo v
  unique : ∀ other : EndpointPair stages.limitTime, other.restrictsTo v → other = f
  closed_inside : ∀ (t : Icc (0:ℝ) stages.limitTime) x, ‖x‖ < R/2 →
    f.1 t x = e.1 t x ∧ f.2 t x = e.2 t x
  fourier : ∃ (U G V H : Fin 3 → SpatialL2) (p g a b : SpatialL2),
    (∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((u.trace.v x i : ℝ) : ℂ)) ∧
    (∀ i, IsWeightedTransform s (U i) (G i)) ∧
    ((p : Space → ℂ) =ᵐ[volume] fun x => ((u.trace.ρ x-1 : ℝ) : ℂ)) ∧ IsWeightedTransform s p g ∧
    (∀ i, (V i : Space → ℂ) =ᵐ[volume] fun x => ((v.trace.v x i : ℝ) : ℂ)) ∧
    (∀ i, IsWeightedTransform s (V i) (H i)) ∧
    ((a : Space → ℂ) =ᵐ[volume] fun x => ((v.trace.ρ x-1 : ℝ) : ℂ)) ∧ IsWeightedTransform s a b ∧
    Real.sqrt (∑ i, ‖H i-G i‖^2)+‖b-g‖ < μ^2/2 ∧
    dataSize s v.trace ≤ ENNReal.ofReal (Real.sqrt (∑ i, ‖G i‖^2)+‖g‖+μ^2/2)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem ReferenceOnPositiveOuterLayers.exists_compact_on_same_history {μ z : ℝ} {q : ℕ → ℕ}
    {stages : PositiveOuterLayers μ z q} {u : Flow} (ref : ReferenceOnPositiveOuterLayers stages u)
    (peaks : stages.retainsEveryPacket u) {e : EndpointPair stages.limitTime} (rep : e.restrictsTo u)
    (mach : μ ∈ Ioc 0 1) (s : ℝ) :
    ∃ (exterior v : Flow) (R : ℝ) (f : EndpointPair stages.limitTime),
      CompactOnPositiveHistory s stages u exterior v R e f := by
  have initialTime : (0:ℝ) ∈ Ico 0 stages.limitTime := ⟨le_rfl,ref.lifespan.1⟩
  have smoothV := ref.solves.smoothV_slice initialTime
  have smoothR : ContDiff ℝ ∞ (fun x => u.trace.ρ x-1) :=
    (ref.solves.smoothRho.comp_contDiff (f := fun x : Space => ((0:ℝ),x))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨initialTime,trivial⟩)).sub contDiff_const
  have vel m := (ref.initial_sobolev m).1
  have rho m := (ref.initial_sobolev m).2
  obtain ⟨U,G,p,g,hU,hG,hp,hg,_⟩ := exists_fourier_approximation_of_physical_data s u.trace smoothV smoothR vel rho
  have square : μ^2 ≤ 1 := (pow_le_pow_left₀ mach.1.le mach.2 2).trans_eq (one_pow 2)
  obtain ⟨R,exterior,v,radius,extSol,extTrace,extSmall,joined,cut,sol,initial,size,regular,
    endpoint,blow,maximal,gradient,_,sameCurl,nonzero,inside,V,H,a,b,hV,hH,ha,hb,gap,extInitial⟩ :=
    exists_compact_flow_of_actual_reference (sq_pos_of_pos mach.1) square u ref.solves ref.endpoint ref.blowup
      ref.initial_curl smoothV smoothR vel rho U G p g hU hG hp hg
  obtain ⟨f,restricts,_,_,unique⟩ := (endpointState_iff_unique_extension_with_uniform_bound ref.lifespan.1).mp endpoint
  have closed := endpoint_pairs_agree_on_inner_ball ref.lifespan.1 e f rep restricts (r := R/2)
    (fun t _ x hx => inside t x hx)
  refine ⟨exterior,v,R,f,radius,extSol,extTrace,extSmall,extInitial,joined,cut,initial,sol,regular,maximal,gradient,
    blow,nonzero,inside,?_,endpoint,restricts,unique,closed,U,G,V,H,p,g,a,b,hU,hG,hp,hg,hV,hH,ha,hb,gap,size⟩
  intro n
  rw [sameCurl]
  exact peaks.2 n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
/-- For all sufficiently small fixed Mach numbers produce compact initial
data and their actual singular flow. The cutoff density/velocity error
is at most μ²/2 in the original real-order Fourier readout. -/
theorem exists_actual_compact_flow_on_positive_history {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let z := X^(1/4:ℝ)
      let S := 6*X^(-(498:ℝ))
      ∃ (q : ℕ → ℕ) (stages : PositiveOuterLayers μ z q) (u exterior v : Flow) (R : ℝ)
        (e f : EndpointPair stages.limitTime),
        0 < μ ∧ Monotone q ∧ Tendsto q atTop atTop ∧
        ExactSeedInitialFourierBudget s (A*μ^(1/(1+η):ℝ)) (stages.layer 0).flow ∧
        SeedMachStateBound (S/μ) μ A (stages.layer 0).flow ∧
        (∃ Rfirst, FixedOrderFirstNewtonOnSeed (max 23 (⌈s+8⌉₊+1)) 5 (stages.layer 0) (stages.layer 1) Rfirst) ∧
        ReferenceOnPositiveOuterLayers stages u ∧ stages.retainsEveryPacket u ∧ e.restrictsTo u ∧
        (∀ other : EndpointPair stages.limitTime, other.restrictsTo u → other = e) ∧
        CompactOnPositiveHistory s stages u exterior v R e f := by
  obtain ⟨D,A,hD,hA,built⟩ := exists_actual_reference_retaining_every_packet hs hη
  refine ⟨D,A,hD,hA,?_⟩
  have near : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [built,near.eventually_le_const zero_lt_one] with μ data small
  intro X z S
  obtain ⟨q,stages,u,e,hμ,orders,unbounded,fourier,state,first,ref,keep,rep,_,_,unique⟩ := data
  obtain ⟨exterior,v,R,f,compact⟩ := ref.exists_compact_on_same_history keep rep ⟨hμ,small⟩ s
  exact ⟨q,stages,u,exterior,v,R,e,f,hμ,orders,unbounded,fourier,state,first,ref,keep,rep,unique,compact⟩

end ChaplyginBlowup.Seed
