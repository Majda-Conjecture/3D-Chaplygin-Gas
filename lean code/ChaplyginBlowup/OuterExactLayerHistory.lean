import ChaplyginBlowup.RayPhysicalNextFrame
import ChaplyginBlowup.OuterPhysicalLifespan
import ChaplyginBlowup.PhysicalStageStateCurves
import ChaplyginBlowup.FixedMachCompactFromExactLayers

/-! Passage from finite exact layer updates to a single coherent fixed-Mach
history. Target times are computed during the construction. -/

noncomputable section
open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace ZeroAtInfty ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- A finite exact field with the two frame coefficients that determine
its next target time. The field is required only before its own stop time. -/
structure ExactOuterLayer (μ z : ℝ) (n : ℕ) where
  flow : Flow
  target : ℝ
  parentGradient : Space →L[ℝ] Space
  normal : Space
  amplitudeDirection : Space
  normalUnit : ‖normal‖ = 1
  amplitudeUnit : ‖amplitudeDirection‖ = 1
  perpendicular : ⟪normal,amplitudeDirection⟫ = 0
  couplingRange : EulerPacketMovingFrame.frameMatrix parentGradient normal amplitudeDirection 0 1 ∈ Set.Icc (1/2) 2
  tiltRange : (EulerPacketMovingFrame.frameMatrix parentGradient normal amplitudeDirection 2 1 /
    EulerPacketMovingFrame.frameMatrix parentGradient normal amplitudeDirection 0 1)*
      (outerFrameScale z n)^2 ∈ Set.Icc (1/2) 2
  solves : SolvesOn flow (target+6*outerSlowWidth z n/μ)
  odd : ∀ t ∈ Set.Ico 0 (target+6*outerSlowWidth z n/μ), ∀ x, flow.v t (-x) = -flow.v t x
  weighted : ∃ a R M : ℝ, 0 < a ∧ 0 < R ∧ ∀ t ∈ Set.Ico 0 (target+6*outerSlowWidth z n/μ),
    ∀ x, conjugatingWeight a R x*(‖flow.v t x‖+‖(flow.ρ t x)⁻¹-1‖) ≤ M
  initialRegularity : ∀ l : List (Fin 3),
    MemLp (orderedDerivative (l.map axis) (flow.v 0)) 2 (volume : Measure Space) ∧
    MemLp (orderedDerivative (l.map axis) (fun y => (flow.ρ 0 y)⁻¹-1)) 2 (volume : Measure Space)

def ExactOuterLayer.coupling {μ z : ℝ} {n : ℕ} (L : ExactOuterLayer μ z n) : ℝ :=
  EulerPacketMovingFrame.frameMatrix L.parentGradient L.normal L.amplitudeDirection 0 1

def ExactOuterLayer.tilt {μ z : ℝ} {n : ℕ} (L : ExactOuterLayer μ z n) : ℝ :=
  EulerPacketMovingFrame.frameMatrix L.parentGradient L.normal L.amplitudeDirection 2 1 / L.coupling

/-- The actual comparison delivered for one pair of consecutive stages.
Each derivative array identifies the physical difference of this pair,
and the peak decomposition is evaluated on the new physical velocity. -/
structure ExactOuterLayerUpdate {μ z : ℝ} {n : ℕ} (q : ℕ) (K cost : ℝ)
    (parent : ExactOuterLayer μ z n) (child : ExactOuterLayer μ z (n+1)) where
  nextTarget : child.target = parent.target +
    (outerFrameScale z (n+1)/Real.sqrt (parent.tilt*parent.coupling*outerShearSize z n))/μ
  velocity : List Space → Trace parent.target (HilbertSpatialL2 Space)
  sound : List Space → Trace parent.target (HilbertSpatialL2 ℝ)
  velocitySpatial : ∀ t, HasSpatialWeakDerivativesTo q (fun l => velocity l t)
  soundSpatial : ∀ t, HasSpatialWeakDerivativesTo q (fun l => sound l t)
  velocityRep : ∀ t, (velocity [] t : Space → Space) =ᵐ[volume] fun x => child.flow.v t x-parent.flow.v t x
  soundRep : ∀ t, (sound [] t : Space → ℝ) =ᵐ[volume] fun x => (child.flow.ρ t x)⁻¹-(parent.flow.ρ t x)⁻¹
  historyBound : ‖spatialSobolevTraceSize velocity q+spatialSobolevTraceSize sound q‖ ≤ (outerLayerFrequency z n)⁻¹
  envelope : ℝ → ℝ
  integrable : IntegrableOn envelope (Ioi 0)
  nonnegative : ∀ r, 0 ≤ envelope r
  radialBudget : (∫ r in Ioi (0:ℝ), envelope r) ≤ cost
  radialGradient : ∀ t ∈ Set.Ico 0 (child.target+6*outerSlowWidth z (n+1)/μ), ∀ x,
    ‖fderiv ℝ (fun y => child.flow.v t y-parent.flow.v t y) x‖+
      ‖fderiv ℝ (fun y => (child.flow.ρ t y)⁻¹-(parent.flow.ρ t y)⁻¹) x‖ ≤ envelope ‖x‖
  parentAtTarget : child.parentGradient = μ⁻¹ • fderiv ℝ (parent.flow.v child.target) 0
  peak : ∃ E : Space →L[ℝ] Space, ‖child.parentGradient‖ ≤ K*outerShearSize z n ∧
    ‖E‖ ≤ (outerLayerFrequency z n)^(-(1/4):ℝ) ∧
    fderiv ℝ (child.flow.v child.target) 0 =
      μ • (child.parentGradient+outerShearSize z (n+1) •
        (innerSL ℝ child.normal).smulRight child.amplitudeDirection+E)

/-- Choose the stages successively from a seed and a true finite-history
successor. A history can carry any additional induction invariants required
to construct its successor. The limit time and all window relations are
then derived from the delays on this chosen history. -/
theorem eventually_exists_exact_outer_history {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ (History : ℕ → Type*) (layer : ∀ n, History n → ExactOuterLayer μ z n)
        (previous : ∀ n, History (n+1) → History n) (seed : History 0) (q : ℕ → ℕ) (K : ℝ) (cost : ℕ → ℝ),
        (layer 0 seed).target = 0 →
        (∀ n (h : History n), ∃ next : History (n+1), previous n next = h ∧
          Nonempty (ExactOuterLayerUpdate (q n) K (cost n) (layer n h) (layer (n+1) next))) →
        ∃ (history : ∀ n, History n) (T : ℝ),
          let L (n : ℕ) := layer n (history n)
          let τ (j : ℕ) := (L j).target
          let S (j : ℕ) := τ j+6*outerSlowWidth z j/μ
          history 0 = seed ∧ (∀ n, previous n (history (n+1)) = history n) ∧
          (∀ n, Nonempty (ExactOuterLayerUpdate (q n) K (cost n) (L n) (L (n+1)))) ∧
          2 ≤ z ∧ τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop (𝓝 T) ∧ 0 < T ∧ T ≤ μ⁻¹ ∧
          outerSlowWidth z 0/(2*μ) ≤ T ∧ T < 6*outerSlowWidth z 0/μ ∧
          (∀ j, τ j ∈ Set.Ico 0 T ∧ T-τ j ≤ 4*outerSlowWidth z j/μ ∧ T < S j) ∧
          ∀ j, S (j+1) < S j := by
  filter_upwards [eventually_outer_physical_times_from_frames hD] with μ hClock
  intro z History layer previous seed q K cost hSeed advance
  let next (n : ℕ) (h : History n) := Classical.choose (advance n h)
  let history (n : ℕ) : History n := Nat.rec (motive := fun j => History j) seed next n
  let L (n : ℕ) := layer n (history n)
  have update (n : ℕ) : Nonempty (ExactOuterLayerUpdate (q n) K (cost n) (L n) (L (n+1))) :=
    (Classical.choose_spec (advance n (history n))).2
  let Δ (n : ℕ) := outerFrameScale z (n+1)/Real.sqrt ((L n).tilt*(L n).coupling*outerShearSize z n)
  let T := (∑' n, Δ n)/μ
  have hEq (j : ℕ) : (L j).target = (∑ n ∈ Finset.range j, Δ n)/μ := by
    induction j with
    | zero =>
      rw [sum_range_zero,zero_div]
      exact hSeed
    | succ j hj =>
      rw [(Classical.choice (update j)).nextTarget,hj,sum_range_succ,add_div]
  have hTime := hClock (fun n => (L n).coupling) (fun n => (L n).tilt)
    (fun n => (L n).couplingRange) (fun n => (L n).tiltRange)
  refine ⟨history,T,rfl,(fun n => (Classical.choose_spec (advance n (history n))).1),update,?_⟩
  let windows (τ : ℕ → ℝ) : Prop :=
    2 ≤ z ∧ τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop (𝓝 T) ∧ 0 < T ∧ T ≤ μ⁻¹ ∧
      outerSlowWidth z 0/(2*μ) ≤ T ∧ T < 6*outerSlowWidth z 0/μ ∧
      (∀ j, τ j ∈ Set.Ico 0 T ∧ T-τ j ≤ 4*outerSlowWidth z j/μ ∧
        T < τ j+6*outerSlowWidth z j/μ) ∧
      ∀ j, τ (j+1)+6*outerSlowWidth z (j+1)/μ < τ j+6*outerSlowWidth z j/μ
  exact (congrArg windows (funext hEq)).mpr hTime

end ChaplyginBlowup.Acoustic
