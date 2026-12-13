import ChaplyginBlowup.SoundSmoothedJetLimit
import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.SpatialWeakCoordinateWords
import ChaplyginBlowup.WithinUniformDerivativeLimit

/-! Read continuous classical fields and their closed time derivatives
from a coherent family of continuous Hilbert-space spatial jets. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "F" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 6500000 in
theorem exists_soundSlab_physicalJets {T : ℝ}
    (V : Word → Trace T H)
    (hV : ∀ t l i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t)) :
    let I := Icc (0:ℝ) T
    ∃ Z : Word → Trace T F,
      (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) ∧
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) ∧
      ∀ l, Tendsto (fun n : ℕ =>
        (⟨fun t => soundBoundedMollifier n (V l t),
          (soundBoundedMollifier n).continuous.comp (V l).continuous⟩ : Trace T F))
        atTop (𝓝 (Z l)) := by
  intro I
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let W (l : List Space) := coordinateJetEvaluation l V
  have hW (l : List Space) (t : I) :
      W l t = coordinateJetEvaluation l (fun j => V j t) := coordinateJetEvaluation_trace_apply V l t
  have hWu (t : I) (l : List Space) (e : Space) : IsSpatialWeakDerivative e (W l t) (W (e::l) t) := by
    rw [hW,hW]
    exact coordinateJetEvaluation_weakDerivative (fun l => V l t) (hV t) l e
  have hEq (l : Word) (t : I) : W (l.map axis) t = V l t := by
    rw [hW,coordinateJetEvaluation_map_axis]
  have hEq' (l : Word) : W (l.map axis) = V l := ContinuousMap.ext (hEq l)
  obtain ⟨Z,hZ,hRep⟩ := exists_uniform_soundJet_representatives (fun _ => W)
    (fun _ t l e => hWu t l e) V (fun l => by rw [hEq']; exact tendsto_const_nhds) hV
  refine ⟨Z,fun l t => hRep t l,?_,?_⟩
  · intro l t x
    exact hasFDerivAt_soundJet_of_uniform_limit _ Z hZ
      (fun n j s y => hasFDerivAt_soundMollifiedTrajectory n (fun m => W m s) (hWu s) j y) l t x
  · intro l
    simpa only [hEq'] using hZ l

set_option maxHeartbeats 6400000 in
theorem exists_soundSlab_physicalTimeJets {T : ℝ} (hT : 0 ≤ T)
    (V D : Word → Trace T H)
    (hV : ∀ t l i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t))
    (hD : ∀ t l i, IsSpatialWeakDerivative (axis i) (D l t) (D (i::l) t))
    (hDt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (V l))
      (D l t) (Icc 0 T) t) :
    let I := Icc (0:ℝ) T
    ∃ Z U : Word → Trace T F,
      (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) ∧
      (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume] U l t) ∧
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) ∧
      (∀ l t x, HasFDerivAt (U l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => U (i::l) t x)) x) ∧
      ∀ l (t : I), HasDerivWithinAt (traceExtension hT (Z l)) (U l t) I t := by
  intro I
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨Z,hZ,hZx,hZl⟩ := exists_soundSlab_physicalJets V hV
  obtain ⟨U,hU,hUx,hUl⟩ := exists_soundSlab_physicalJets D hD
  refine ⟨Z,U,hZ,hU,hZx,hUx,fun l t => ?_⟩
  let z (n : ℕ) (s : ℝ) := soundBoundedMollifier n (traceExtension hT (V l) s)
  let u (n : ℕ) (s : ℝ) := soundBoundedMollifier n (traceExtension hT (D l) s)
  let Z₀ := traceExtension hT (Z l)
  let U₀ := traceExtension hT (U l)
  have hPoint (s : ℝ) (_ : s ∈ I) : Tendsto (fun n => z n s) atTop (𝓝 (Z₀ s)) :=
    ((ContinuousMap.evalCLM ℝ (projIcc 0 T hT s)).continuous.tendsto _).comp (hZl l)
  have hUnif : TendstoUniformly u U₀ atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hUl l) ε hε] with n hn s
    let Q : Trace T F :=
      ⟨fun t => soundBoundedMollifier n (D l t),(soundBoundedMollifier n).continuous.comp (D l).continuous⟩
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := Q) (g := U l) (projIcc 0 T hT s)).trans_lt hn
  have hder (n : ℕ) (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (z n) (u n s) I s := by
    let t' : I := ⟨s,hs⟩
    have he : u n s = soundBoundedMollifier n (D l t') := by
      simp only [u,traceExtension,projIcc_of_mem hT hs,t']
    rw [he]
    exact (soundBoundedMollifier n).hasFDerivAt.comp_hasDerivWithinAt s (hDt l t')
  let L := smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)
  have h := ChaplyginBlowup.hasFDerivWithinAt_of_uniform_derivative_limit (convex_Icc 0 T)
    (L.uniformContinuous.comp_tendstoUniformlyOn hUnif.tendstoUniformlyOn)
    (fun n s hs => (hder n s hs).hasFDerivWithinAt) hPoint t.property
  have hEval : L (U₀ t) 1 = U l t := by
    change (1:ℝ) • U l (projIcc 0 T hT t) = U l t
    rw [one_smul,projIcc_of_mem hT t.property]
  exact h.hasDerivWithinAt.congr_deriv hEval

end ChaplyginBlowup.Acoustic
