import ChaplyginBlowup.CompactFromFiniteOuterUpdates
import ChaplyginBlowup.OuterMachDerivativeSchedule
import ChaplyginBlowup.OuterMachRadialCosts
import ChaplyginBlowup.OuterClosedMachState
import ChaplyginBlowup.SmoothSpatialL2Jets

/-! Consume the finite-history construction at the Mach number selected for
the initial norm and lifespan. The hypotheses concern the seed and one
successor on each admissible finite history. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ZeroAtInfty ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- Inputs available from a seed and a finite-stage induction. A successor
extends the supplied prefix and compares its new solution with that prefix. -/
structure FiniteOuterConstruction (m : ℕ) (μ z Krad Kshear Kstate : ℝ) (q₀ : ℕ) (L : ℕ → ℝ) where
  History : ℕ → Type*
  layer : ∀ n, History n → ExactOuterLayer μ z n
  previous : ∀ n, History (n+1) → History n
  seed : History 0
  seedFrame : (layer 0 seed).IsManuscriptSeed
  seedSpeed : ∀ t ∈ Ico 0 ((layer 0 seed).target+6*outerSlowWidth z 0/μ),
    ∀ x, ‖(layer 0 seed).flow.v t x‖ ≤ Kstate*μ
  seedSound : ∀ t ∈ Ico 0 ((layer 0 seed).target+6*outerSlowWidth z 0/μ),
    ∀ x, ‖((layer 0 seed).flow.ρ t x)⁻¹-1‖ ≤ Kstate*μ^2
  advance : ∀ n (h : History n), ∃ next : History (n+1), previous n next = h ∧
    Nonempty (ExactOuterLayerUpdate (outerManuscriptDerivativeOrder z q₀ L n) Kshear (outerLayerRadialCost Krad z n) (layer n h) (layer (n+1) next))

/-- Physical spatial derivatives at the initial time of the chosen seed. -/
structure InitialSpatialJet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Space → E) where
  values : List Space → HilbertSpatialL2 E
  spatial : ∀ k, HasSpatialWeakDerivativesTo k values
  represents : ∀ l, (values l : Space → E) =ᵐ[volume] orderedDerivative l f

private def initialSpatialJetOfSmooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : Space → E) (hf : ContDiff ℝ ∞ f)
    (hCoord : ∀ l : List (Fin 3), MemLp (orderedDerivative (l.map axis) f) 2 (volume : Measure Space)) :
    InitialSpatialJet f := by
  have hAll (l : List Space) : MemLp (orderedDerivative l f) 2 (volume : Measure Space) :=
    orderedDerivative_memLp_of_spatial_coordinates hf (fun w _ => hCoord w) l le_rfl
  refine ⟨fun l => (hAll l).toLp _,?_,fun l => (hAll l).coeFn_toLp⟩
  intro k l e _
  have hs : ContDiff ℝ ∞ (orderedDerivative l f) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)
  exact isSpatialWeakDerivative_toLp_of_differentiable (hs.differentiable (by simp)) e (hAll l) (hAll (e::l))

variable {m q₀ : ℕ} {μ z Krad Kshear Kstate : ℝ} {loss : ℕ → ℝ}

def ExactOuterLayer.initialVelocity {n : ℕ} (L : ExactOuterLayer μ z n) :
    InitialSpatialJet (L.flow.v 0) :=
  initialSpatialJetOfSmooth _ (L.solves.smoothV_slice ⟨le_rfl,L.solves.positiveTime⟩)
    (fun w => (L.initialRegularity w).1)

def ExactOuterLayer.initialSound {n : ℕ} (L : ExactOuterLayer μ z n) :
    InitialSpatialJet (fun x => (L.flow.ρ 0 x)⁻¹-1) := by
  have h₀ : (0:ℝ) ∈ Ico 0 (L.target+6*outerSlowWidth z n/μ) := ⟨le_rfl,L.solves.positiveTime⟩
  have hρ : ContDiff ℝ ∞ (L.flow.ρ 0) :=
    L.solves.smoothRho.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨h₀,trivial⟩)
  exact initialSpatialJetOfSmooth _ ((hρ.inv (fun x => (L.solves.positiveRho 0 h₀ x).ne')).sub contDiff_const)
    (fun w => (L.initialRegularity w).2)

/-- The initial norm is defined as soon as one exact layer is constructed. -/
def ExactOuterLayer.initialSize {n : ℕ} (L : ExactOuterLayer μ z n) (m : ℕ) : ℝ :=
  let V (w : List Space) : Trace 1 (HilbertSpatialL2 Space) := ContinuousMap.const _ (L.initialVelocity.values w)
  let C (w : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (L.initialSound.values w)
  ‖spatialSobolevTraceSize V m‖+‖spatialSobolevTraceSize C m‖

private theorem constant_trace_size_eq_of_same_initial_field
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}
    (U V : List Space → HilbertSpatialL2 E)
    (hU : HasSpatialWeakDerivativesTo m U) (hV : HasSpatialWeakDerivativesTo m V) (h : U [] = V []) :
    spatialSobolevTraceSize (fun l => ContinuousMap.const (Icc (0:ℝ) 1) (U l)) m =
      spatialSobolevTraceSize (fun l => ContinuousMap.const (Icc (0:ℝ) 1) (V l)) m := by
  have agree (l : List Space) (hl : l.length ≤ m) : U l = V l := by
    induction l with
    | nil => exact h
    | cons e w ih =>
      have hw : w.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
      have a := hU w e hw
      rw [ih hw.le] at a
      exact a.unique (hV w e hw)
  ext t
  change Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
    ∑ J : Fin k → Fin 3, ‖U ((List.ofFn J).map axis)‖^2) =
    Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
    ∑ J : Fin k → Fin 3, ‖V ((List.ofFn J).map axis)‖^2)
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl (fun k hk => congrArg (fun r : ℝ => (m.choose k:ℝ)*r) ?_)
  exact Finset.sum_congr rfl fun J _ => congrArg (fun v : HilbertSpatialL2 E => ‖v‖^2)
    (agree _ (by simpa only [List.length_map,List.length_ofFn] using Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- Any finite weak jets returned by the physical seed give its actual
initial size at that order, even when the arrays were selected separately. -/
theorem ExactOuterLayer.initialSize_eq_of_physical_jets {m n : ℕ} {μ z : ℝ}
    (L : ExactOuterLayer μ z n) (V : List Space → HilbertSpatialL2 Space) (C : List Space → HilbertSpatialL2 ℝ)
    (hv : HasSpatialWeakDerivativesTo m V) (hc : HasSpatialWeakDerivativesTo m C)
    (rv : (V [] : Space → Space) =ᵐ[volume] L.flow.v 0)
    (rc : (C [] : Space → ℝ) =ᵐ[volume] fun x => (L.flow.ρ 0 x)⁻¹-1) :
    L.initialSize m = ‖spatialSobolevTraceSize (fun l => ContinuousMap.const (Icc (0:ℝ) 1) (V l)) m‖+
      ‖spatialSobolevTraceSize (fun l => ContinuousMap.const (Icc (0:ℝ) 1) (C l)) m‖ := by
  unfold ExactOuterLayer.initialSize
  exact congrArg₂ (fun u v : Trace 1 ℝ => ‖u‖+‖v‖)
    (constant_trace_size_eq_of_same_initial_field _ _ (L.initialVelocity.spatial m) hv
      (Lp.ext ((L.initialVelocity.represents []).trans rv.symm)))
    (constant_trace_size_eq_of_same_initial_field _ _ (L.initialSound.spatial m) hc
      (Lp.ext ((L.initialSound.represents []).trans rc.symm)))

def FiniteOuterConstruction.initialVelocity (h : FiniteOuterConstruction m μ z Krad Kshear Kstate q₀ loss) :
    InitialSpatialJet ((h.layer 0 h.seed).flow.v 0) :=
  (h.layer 0 h.seed).initialVelocity

def FiniteOuterConstruction.initialSound (h : FiniteOuterConstruction m μ z Krad Kshear Kstate q₀ loss) :
    InitialSpatialJet (fun x => ((h.layer 0 h.seed).flow.ρ 0 x)⁻¹-1) :=
  (h.layer 0 h.seed).initialSound

def FiniteOuterConstruction.seedSize {m : ℕ} {μ z Krad Kshear Kstate : ℝ} {q₀ : ℕ} {L : ℕ → ℝ} (h : FiniteOuterConstruction m μ z Krad Kshear Kstate q₀ L) : ℝ :=
  (h.layer 0 h.seed).initialSize m

theorem FiniteOuterConstruction.seedSize_eq_initialSize (h : FiniteOuterConstruction m μ z Krad Kshear Kstate q₀ loss) :
    h.seedSize = (h.layer 0 h.seed).initialSize m := rfl

set_option maxRecDepth 7500 in
set_option maxHeartbeats 6500000 in
/-- At every sufficiently small Mach number the same compact flow carries
the initial norm, maximal lifespan, all central peaks, and the quantitative
endpoint estimates. Only the finite seed and one successor are physical inputs. -/
theorem exists_compact_family_from_finite_outer_updates {m : ℕ} (hm : 0 < m)
    {η R D A Krad Kshear Kstate : ℝ} (hη : 0 < η) (hR : 0 < R) (hD : 0 < D)
    (hRatio : (m:ℝ)/R ≤ η/(1+η)) (hA : 0 ≤ A) (hRad : 0 < Krad) (hState : 0 ≤ Kstate)
    {q₀ : ℕ} (hq₀ : max (m+8) 20 < q₀) (loss : ℕ → ℝ) (hLoss : ∀ q : ℕ, (q:ℝ) ≤ loss q) :
    ∃ B μ₀ : ℝ, 0 < B ∧ 0 < μ₀ ∧ μ₀ ≤ 1 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ h : FiniteOuterConstruction m μ z Krad Kshear Kstate q₀ loss,
      h.seedSize ≤ A*(μ*(μ^(-1/R))^(m:ℝ)+μ^2) →
      ∃ (U : Flow) (T : ℝ), SolvesOn U T ∧ InitialDataConditions U.trace ∧
        dataSize m U.trace ≤ ENNReal.ofReal (B*μ^(1/(1+η))) ∧
        U.SobolevRegularity m T ∧ EndpointState U T ∧ OriginBlowup U T ∧ T ≤ μ⁻¹ ∧
        MaximalFrom U U.trace T ∧ GradientBlowup U T ∧ curl U.trace.v 0 ≠ 0 ∧
        (∃ (V : C(Icc (0:ℝ) T,C₀(Space,Space))) (P : C(Icc (0:ℝ) T,C₀(Space,ℝ))),
          (∀ t : Icc (0:ℝ) T, (t:ℝ) < T → ∀ x, V t x = U.v t x ∧ P t x = U.ρ t x-1) ∧
          ∀ t x, ‖V t x‖ ≤ (Kstate+1)*μ ∧ ‖P t x‖ ≤ (3/2)*((Kstate+1)*μ^2)) ∧
        ∃ (history : ∀ n, h.History n) (w exterior : Flow) (radius : ℝ),
          let L (n : ℕ) := h.layer n (history n)
          history 0 = h.seed ∧ (∀ n, h.previous n (history (n+1)) = history n) ∧
          StrictMono (fun n => (L n).target) ∧ Tendsto (fun n => (L n).target) atTop (𝓝 T) ∧
          (L 1).target = outerSlowWidth z 0/μ ∧
          (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (L n).flow.v t x) atTop (𝓝 (w.v t x)) ∧
            Tendsto (fun n => (L n).flow.ρ t x) atTop (𝓝 (w.ρ t x))) ∧
          SolvesOn w T ∧ EndpointState w T ∧ OriginBlowup w T ∧
          (∀ n t, t ∈ Icc 0 (L n).target → ∀ x, ‖curl (w.v t) x-curl ((L n).flow.v t) x‖ ≤ μ^2) ∧
          8*(1+3*T) < radius ∧ SolvesOn exterior (2*T) ∧
          exterior.trace = Gluing.compactExteriorData radius w.trace ∧
          U = Gluing.join w exterior (radius/2) ∧ U.trace = Gluing.compactReferenceData radius w.trace ∧
          (∀ t, curl (U.v t) 0 = curl (w.v t) 0) ∧
          ∀ n, μ*outerShearSize z (n+1)/4 ≤ ‖curl (U.v (L (n+1)).target) 0‖ := by
  obtain ⟨K,hK,hConstruct⟩ := eventually_compact_flow_from_finite_updates m hm hD Kshear
  obtain ⟨δ,hδ,hSmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hConstruct.and ((eventually_outerManuscriptDerivativeOrder hD q₀ loss hLoss).and
      (eventually_outerLayerRadialCost_mach_budget hD hRad zero_lt_one)))
  obtain ⟨B,r,hB,hr,hr₁,hBound⟩ := exists_uniform_compact_initial_budget hη hR hD hRatio hK hA
  have hK₁ : 0 < Kstate+1 := add_pos_of_nonneg_of_pos hState zero_lt_one
  let cap := 1/(3*(Kstate+1))
  have hc : 0 < cap := one_div_pos.mpr (mul_pos (by norm_num) hK₁)
  refine ⟨B,min r (min δ cap),hB,lt_min hr (lt_min hδ hc),(min_le_left _ _).trans hr₁,?_⟩
  intro μ hμ hμsmall z h hSeedSize
  have hμr := hμsmall.trans (min_le_left _ _)
  have hμ₁ := hμr.trans hr₁
  have hμcap : μ ≤ cap := hμsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hProd : (Kstate+1)*μ ≤ 1/3 := by
    have hPay := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3) hK₁)).mp hμcap
    linarith only [hPay]
  have hSq : μ^2 ≤ μ := by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hμ₁ hμ.le
  have hV : Kstate*μ+μ^2 ≤ (Kstate+1)*μ := by linarith only [hSq]
  have hC : Kstate*μ^2+μ^2 ≤ 1/3 := by
    rw [show Kstate*μ^2+μ^2 = (Kstate+1)*μ^2 by ring]
    exact (mul_le_mul_of_nonneg_left hSq hK₁.le).trans hProd
  obtain ⟨build,hOrders,hRadial⟩ := hSmall ⟨hμ,hμsmall.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  let q := outerManuscriptDerivativeOrder z q₀ loss
  have hStart : q₀ ≤ q 0 := (hOrders.2.2 0).1
  have hmstart : m ≤ q 0 := (show m ≤ q₀ by omega).trans hStart
  have hThree : 3 ≤ q 0 := (show 3 ≤ q₀ by omega).trans hStart
  obtain ⟨hist,w,U,T,hSeed,hPrev,hLim,_,hLife,hSol,hInitial,hSize,hReg,hEnd,hBlow,hMax,hGrad,
      hAt,hVort,hPeaks,hCurl,hFirst,hMono,hTarget,hw,hwEnd,hwBlow,⟨e,rad,hRadius,he,heData,hJoin,hCut⟩,hStateBound⟩ :=
    build h.History h.layer h.previous h.seed q (outerLayerRadialCost Krad z)
      (Kstate*μ) (Kstate*μ^2) (μ^2) h.initialVelocity.values h.initialSound.values h.seedFrame hOrders.1 hOrders.2.1
      hThree hmstart hRadial.1 (by simpa only [one_mul] using hRadial.2.le) h.seedSpeed h.seedSound
      (hV.trans (hProd.trans (by norm_num))) hC (h.initialVelocity.spatial m) (h.initialSound.spatial m)
      (h.initialVelocity.represents []) (h.initialSound.represents []) h.advance
  have hClosed := exists_closed_mach_state (speed := (Kstate+1)*μ) (sound := (Kstate+1)*μ^2) hSol hEnd (by
    intro t ht x
    obtain ⟨hv,hc⟩ := hStateBound t ht x
    have hv₀ : μ ≤ (Kstate+1)*μ := by
      linarith only [mul_nonneg hState hμ.le]
    have hsame : Kstate*μ^2+μ^2 = (Kstate+1)*μ^2 := by ring
    exact ⟨hv.trans (max_le hV (hSq.trans hv₀)),hc.trans (max_le hsame.le
      ((le_add_of_nonneg_left (mul_nonneg hState (sq_nonneg μ))).trans_eq hsame))⟩)
  exact ⟨U,T,hSol,hInitial,hSize.trans (ENNReal.ofReal_le_ofReal (hBound hμ hμr hSeedSize)),hReg,
    hEnd,hBlow,hLife,hMax,hGrad,hVort,hClosed,hist,w,e,rad,hSeed,hPrev,hMono,hTarget,hFirst,hLim,
    hw,hwEnd,hwBlow,hCurl,hRadius,he,heData,hJoin,hCut,hAt,hPeaks⟩

end ChaplyginBlowup.Acoustic
