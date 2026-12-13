import ChaplyginBlowup.ReferenceEndpointSeriesFromFiniteConstruction
import ChaplyginBlowup.CompactActualTransfer

/-! At the cutoff used in Section 7 the compact and reference solutions coincide
in the inner ball. The two physical continuous extensions also agree there at
the singular time. Their initial and terminal sums use the very same layer history. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ZeroAtInfty ENNReal
namespace ChaplyginBlowup

private theorem closed_pointwise_agreement {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E]
    (U V : C(Icc (0 : ℝ) T, C₀(Space, E))) (x : Space)
    (before : ∀ t : Icc (0 : ℝ) T, (t : ℝ) < T → U t x = V t x) :
    ∀ t : Icc (0 : ℝ) T, U t x = V t x := by
  have agree : EqOn (fun t => U t x) (fun t => V t x) {t | (t : ℝ) < T} := before
  exact fun t => agree.closure
    ((EndpointState.continuous_evaluation x).comp U.continuous)
    ((EndpointState.continuous_evaluation x).comp V.continuous)
    (EndpointState.dense_before_end hT t)

/-- Transfer physical endpoint values on the same inner ball on which the
interior solution was used, including at the right endpoint. -/
theorem Gluing.endpoint_pairs_agree_on_inner_ball {u v : Flow} {T r : ℝ} (hT : 0 < T)
    (e f : EndpointPair T) (he : e.restrictsTo u) (hf : f.restrictsTo v)
    (inside : ∀ t ∈ Ico 0 T, ∀ x, ‖x‖ < r → v.v t x = u.v t x ∧ v.ρ t x = u.ρ t x) :
    ∀ (t : Icc (0 : ℝ) T) (x : Space), ‖x‖ < r →
      f.1 t x = e.1 t x ∧ f.2 t x = e.2 t x := by
  intro t x hx
  have values (a : Icc (0 : ℝ) T) (ha : (a : ℝ) < T) :
      f.1 a x = e.1 a x ∧ f.2 a x = e.2 a x := by
    obtain ⟨vel, rho⟩ := inside a ⟨a.property.1, ha⟩ x hx
    obtain ⟨vf, rf⟩ := hf a ha x
    obtain ⟨ve, re⟩ := he a ha x
    exact ⟨vf.trans (vel.trans ve.symm), rf.trans ((congrArg (fun y : ℝ => y - 1) rho).trans re.symm)⟩
  exact ⟨closed_pointwise_agreement hT f.1 e.1 x (fun a ha => (values a ha).1) t,
    closed_pointwise_agreement hT f.2 e.2 x (fun a ha => (values a ha).2) t⟩

namespace Acoustic
open TimeSobolev Sobolev Seed

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3000000 in
/-- From the finite construction of Proposition 6.6 and its real-order seed
bound, take the actual cutoff with tolerance μ². The unique endpoints agree
on its whole inner ball and the original physical peak times still witness
the origin blowup of this particular compact solution. -/
theorem eventually_compact_endpoint_from_same_finite_construction
    {s η D A Krad Kshear Kstate : ℝ} (hs : 0 < s) (hη : 0 < η) (hD : 0 < D)
    (hA : 0 ≤ A) (hRad : 0 < Krad) (hState : 0 ≤ Kstate)
    (m q₀ : ℕ) (hsm : s ≤ (m : ℝ)) (hStart : max 3 m ≤ q₀)
    (costOrder : ℕ → ℝ) (hOrder : ∀ q : ℕ, (q : ℝ) ≤ costOrder q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4 : ℝ)
      ∀ h : FiniteOuterConstruction m μ z Krad Kshear Kstate q₀ costOrder,
      let seed := (h.layer 0 h.seed).flow
      ∀ Bv Bc : ℝ, (∀ i : Fin 3, HasNormAtMost s (fun x : Space => seed.v 0 x i) Bv) →
        HasNormAtMost s (fun x : Space => (seed.ρ 0 x)⁻¹-1) Bc →
        3*Bv+Bc ≤ A*μ^(1/(1+η) : ℝ) →
      ∃ (history : ∀ n, h.History n) (u w v : Flow) (R T : ℝ) (e f : EndpointPair T)
        (V : ℕ → C(Icc (0 : ℝ) T, C₀(Space, Space))),
        let L (n : ℕ) := h.layer n (history n)
        history 0 = h.seed ∧ (∀ n, h.previous n (history (n+1)) = history n) ∧
        StrictMono (fun n => (L n).target) ∧ Tendsto (fun n => (L n).target) atTop (𝓝 T) ∧
        (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (L n).flow.v t x) atTop (𝓝 (u.v t x)) ∧
          Tendsto (fun n => (L n).flow.ρ t x) atTop (𝓝 (u.ρ t x))) ∧
        SolvesOn u T ∧ OriginBlowup u T ∧ T ≤ μ⁻¹ ∧
        8*(1+3*T) < R ∧ SolvesOn w (2*T) ∧ w.trace = Gluing.compactExteriorData R u.trace ∧
        v = Gluing.join u w (R/2) ∧ v.trace = Gluing.compactReferenceData R u.trace ∧
        InitialDataConditions v.trace ∧ dataSize s v.trace ≤ ENNReal.ofReal (B*μ^(1/(1+η) : ℝ)+μ^2/2) ∧
        v.SobolevRegularity s T ∧ MaximalFrom v v.trace T ∧ OriginBlowup v T ∧ GradientBlowup v T ∧
        curl v.trace.v 0 ≠ 0 ∧ (∀ n, μ*outerShearSize z (n+1)/4 ≤ ‖curl (v.v (L (n+1)).target) 0‖) ∧
        e.restrictsTo u ∧ (∀ other : EndpointPair T, other.restrictsTo u → other = e) ∧
        f.restrictsTo v ∧ (∀ other : EndpointPair T, other.restrictsTo v → other = f) ∧
        (∀ t : Icc (0 : ℝ) T, ‖f.1 t‖ ≤ 1) ∧
        (∀ (t : Icc (0 : ℝ) T) x, 1/2 ≤ 1+f.2 t x ∧ 1+f.2 t x ≤ 3/2) ∧
        (∀ n t x, V n t x = (L n).flow.v t x) ∧ (∀ t x, V 0 t x = seed.v t x) ∧
        Summable (fun n => ‖V (n+1) - V n‖) ∧ (∑' n, ‖V (n+1) - V n‖) ≤ μ^2 ∧
        HasSum (fun n => V (n+1) - V n) (e.1 - V 0) ∧
        ∀ (t : Icc (0 : ℝ) T) (x : Space), ‖x‖ < R/2 →
          f.2 t x = e.2 t x ∧ f.1 t x = e.1 t x ∧
          f.1 t x = (V 0 t + ∑' n, (V (n+1) t - V n t)) x := by
  obtain ⟨B, hB, read⟩ := eventually_real_reference_with_endpoint_series
    (Kshear := Kshear) hs hη hD hA hRad hState m q₀ hsm hStart costOrder hOrder
  refine ⟨B, hB, ?_⟩
  filter_upwards [read, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with μ reference mach
  intro z h seed Bv Bc initialV initialC paid
  obtain ⟨history, u, T, e, V, seedEq, parent, _, increasing, time, limit, peaks,
    solves, endpoint, blowup, initialCurl, life, regV, regR, represents, unique,
    _, _, stages, first, summable, budget, sum, evaluated, U, G, p, g, hU, hG, hp, hg, fourier⟩ :=
    reference h Bv Bc initialV initialC paid
  have initialTime : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, solves.positiveTime⟩
  have smoothR : ContDiff ℝ ∞ (fun x => u.trace.ρ x - 1) :=
    (solves.smoothRho.comp_contDiff (f := fun x : Space => ((0:ℝ),x))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨initialTime,trivial⟩)).sub contDiff_const
  have square : μ^2 ≤ 1 := (pow_le_pow_left₀ mach.1.le
    (mach.2.trans (by norm_num : (1:ℝ)/2 ≤ 1)) 2).trans_eq (one_pow 2)
  obtain ⟨R, w, v, radius, exterior, extData, _, join, cutoff, _, initial, size, regular,
    compactEnd, compactBlowup, maximal, gradient, _, sameCurl, nonzero, inside, _⟩ :=
    Gluing.exists_compact_flow_of_actual_reference (sq_pos_of_pos mach.1) square u solves
      endpoint blowup initialCurl (solves.smoothV_slice initialTime) smoothR regV regR U G p g hU hG hp hg
  obtain ⟨f, describes, capV, capR, uniqueCompact⟩ :=
    (endpointState_iff_unique_extension_with_uniform_bound solves.positiveTime).mp compactEnd
  have agree := Gluing.endpoint_pairs_agree_on_inner_ball solves.positiveTime e f represents describes
    (r := R/2) (fun t _ x hx => inside t x hx)
  refine ⟨history, u, w, v, R, T, e, f, V, seedEq, parent, increasing, time, limit, solves, blowup,
    life, radius, exterior, extData, join, cutoff, initial,
    size.trans (ENNReal.ofReal_le_ofReal (add_le_add fourier (le_refl (μ^2/2)))), regular, maximal, compactBlowup,
    gradient, nonzero, ?_, represents, unique, describes, uniqueCompact, capV, capR, stages, first,
    summable, budget, sum, ?_⟩
  · intro n
    rw [sameCurl]
    exact peaks n
  · intro t x hx
    obtain ⟨vel, rho⟩ := agree t x hx
    exact ⟨rho, vel, vel.trans (congrArg (fun field : C₀(Space, Space) => field x) (evaluated t))⟩

end Acoustic
end ChaplyginBlowup
