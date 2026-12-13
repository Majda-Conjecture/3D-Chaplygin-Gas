import ChaplyginBlowup.SoundCauchySpatialTrajectories
import ChaplyginBlowup.SoundSmoothedJetLimit
import ChaplyginBlowup.SoundPhysicalTimeLimit
import ChaplyginBlowup.SoundPhysicalEquation
import ChaplyginBlowup.SoundPhysicalRHSPath

/-! The unsmoothed sound solution on the common interval. Its
classical fields and continuous Hilbert jets represent the same
limit with the prescribed initial data. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped Topology BoundedContinuousFunction ContDiff

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 13000000 in
theorem exists_soundCauchy_classicalLimit :
    ∃ (τ₀ : ℝ) (rate : ℕ → ℝ), 0 < τ₀ ∧ (∀ m, 0 < rate m) ∧
      ∀ (S T : ℝ), 0 < S → ∀ hT : 0 ≤ T, S*T ≤ τ₀ →
      ∀ (u₀ : List Space → H),
        (∀ l e, IsSpatialWeakDerivative e (u₀ l) (u₀ (e::l))) →
        soundCauchySobolevEnergy 5 u₀ ≤ S^2 →
        let I := Icc (0:ℝ) T
        let t₀ : I := ⟨0,le_rfl,hT⟩
        ∃ (V : List (Fin 3) → C(I,H)) (Z : List (Fin 3) → C(I,Cᵇ)),
          (∀ l, V l t₀ = u₀ (l.map axis)) ∧
          (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) ∧
          (∀ l t i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t)) ∧
          (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
            (soundSpatialDifferential (fun i => Z (i::l) t x)) x) ∧
          (∀ l, ∃ D : C(I,H),
            (∀ t : I, (D t : Space → AcousticFibre) =ᵐ[volume]
              fun x => soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (TimeSobolev.traceExtension hT (V l)) (D t) I t) ∧
          (∀ l, ∃ D : I → Cᵇ,
            (∀ t x, D t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
            ∀ t : I, HasDerivWithinAt (TimeSobolev.traceExtension hT (Z l)) (D t) I t) ∧
          (∀ l, ContDiffOn ℝ ∞ (fun z : SpaceTime => Z l (projIcc 0 T hT z.1) z.2)
            (I ×ˢ (univ : Set Space))) ∧
          SoundEquations (fun t x => (Z [] (projIcc 0 T hT t) x).snd)
            (fun t x => 1+(Z [] (projIcc 0 T hT t) x).fst) T ∧
          (∀ t : I, soundCoordinateSobolevEnergy 5 (fun l => V l t) ≤ 4*S^2) ∧
          (∀ m ≥ 5, ∀ t : I,
            soundCoordinateSobolevEnergy m (fun l => V l t) ≤
              soundCauchySobolevEnergy m u₀*Real.exp (rate m*S*(t:ℝ))) ∧
          ∃ Y : ℕ → List Space → ℝ → H,
            (∀ n l, Y n l 0 = spatialMollifier n (u₀ l)) ∧
            (∀ n l e t, IsSpatialWeakDerivative e (Y n l t) (Y n (e::l) t)) ∧
            (∀ n l t, t ∈ I → HasDerivWithinAt (Y n l)
              (spatialMollifierJet n l (soundMollifiedFlux n (Y n [] t))) I t) ∧
            (∀ l (t : I), Tendsto (fun n => Y n (l.map axis) t) atTop (𝓝 (V l t))) ∧
            (∀ l (t : I), Tendsto (fun n => soundBoundedMollifier n (Y n (l.map axis) t)) atTop (𝓝 (Z l t))) ∧
            ∀ l (t : I), Tendsto (fun n => spatialMollifier n (Y n (l.map axis) t)) atTop (𝓝 (V l t)) := by
  obtain ⟨τ₀,rate,hτ₀,hRate,hTrajectories⟩ := exists_soundCauchy_spatialTrajectories
  refine ⟨τ₀,rate,hτ₀,hRate,?_⟩
  intro S T hS hT hST u₀ hu₀ hU₀ I t₀
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨V,Y,hV₀,hVWeak,hELow,hEHigh,hStart,hWeak,hY,hV⟩ :=
    hTrajectories S T hS hT hST u₀ hu₀ hU₀
  let U (n : ℕ) (t : ℝ) (l : List Space) := Y n l t
  have hC (n : ℕ) (l : List Space) : ContinuousOn (Y n l) I :=
    fun t ht => (hY n l t ht).continuousWithinAt
  let W (n : ℕ) (l : List Space) : C(I,H) :=
    ⟨fun t => Y n l t,continuousOn_iff_continuous_restrict.mp (hC n l)⟩
  obtain ⟨Z,hZ,hRep⟩ := exists_uniform_soundJet_representatives W
    (fun n t l e => hWeak n l e t) V hV hVWeak
  have hSpace (l : List (Fin 3)) (t : I) (x : Space) :
      HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x :=
    hasFDerivAt_soundJet_of_uniform_limit _ Z hZ
      (fun n j s y => hasFDerivAt_soundMollifiedTrajectory n (U n s) (fun l e => hWeak n l e s) j y) l t x
  have hTime := exists_soundPhysicalTimeJet_derivative hT U hC
    (fun n t l e => hWeak n l e t)
    (fun n t l => soundMollifiedFluxJet n (Y n [] t) (l.map axis))
    (fun n t => soundMollifiedFluxJet_ae_physical n (U n t) (fun l e => hWeak n l e t))
    (fun n t ht l => soundMollifiedCauchy_orderedDerivative (hY n (l.map axis) t ht)) Z hZ
  have hRep' (l : List (Fin 3)) (t : I) : (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t :=
    hRep t l
  refine ⟨V,Z,hV₀,hRep',fun l t i => hVWeak t l i,hSpace,?_,hTime,?_,?_,hELow,hEHigh,?_⟩
  · exact fun l => soundPhysicalRHS_timeDerivative_spatialL2 hT Z V hRep' hTime l
  · exact soundPhysical_jet_smoothOn hT Z hSpace hTime
  · exact soundEquations_of_physicalJets hT Z (hSpace []) (hTime [])
  · refine ⟨Y,hStart,hWeak,hY,fun l t => ?_,fun l t => ?_,fun l t => ?_⟩
    · exact ((ContinuousMap.evalCLM ℝ t).continuous.tendsto (V l)).comp (hV l)
    · exact ((ContinuousMap.evalCLM ℝ t).continuous.tendsto (Z l)).comp (hZ l)
    · have h := tendsto_smoothed_soundJet (fun n l => W n (l.map axis)) V hV hVWeak l
      exact ((ContinuousMap.evalCLM ℝ t).continuous.tendsto (V l)).comp h

end ChaplyginBlowup.Acoustic
