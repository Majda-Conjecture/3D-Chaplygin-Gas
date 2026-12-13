import ChaplyginBlowup.SeedPhysicalCorrectionFourier
import ChaplyginBlowup.SoundWeightedQuadratic

/-! The physical sound correction has zero sound trace at time zero.
Transfer the real-order Fourier bound of this finite state to the same
exact velocity and density using the weighted Hilbert trace of the error. -/
noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev

theorem initial_data_after_newton_correction {s : ℝ} (q : ℕ) (hs : s ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T aw R : ℝ} (hT : 0 ≤ T), 0 ≤ aw → aw ≤ (3:ℝ)/2 → 1 ≤ R →
    ∀ (U : SpaceTime → SoundState) (exactFlow : Flow)
      (Y : List Space → Trace T (HilbertSpatialL2 AcousticFibre))
      (ζ : ℝ → Space → AcousticFibre) (vB cB err : ℝ),
    (∀ i : Fin 3, HasNormAtMost s (fun x => (U (0,x)).fst i) vB) →
    HasNormAtMost s (fun x => ((U (0,x)).snd)⁻¹-1) cB →
    (∀ x, exactFlow.ρ 0 x = ((U (0,x)).snd)⁻¹) →
    (∀ x, ζ 0 x = soundFibreEquiv ((exactFlow.v 0 x,(exactFlow.ρ 0 x)⁻¹)-U (0,x))) →
    (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Y l t)) →
    (∀ (t : Icc (0:ℝ) T), (Y [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight aw R x • ζ t x) →
    ‖spatialSobolevTraceSize Y q‖ ≤ err →
    (∀ i : Fin 3, HasNormAtMost s (fun x => exactFlow.v 0 x i) (vB+C*err)) ∧
    HasNormAtMost s (fun x => exactFlow.ρ 0 x-1) cB := by
  obtain ⟨C,hC,weighted⟩ := correction_velocity_fourier_of_weighted_jets q hs
  refine ⟨C,hC,?_⟩
  intro T aw R hT ha hu hR U exactFlow Y ζ vB cB err vInit ρInit ρeq diff weak rep size
  let t₀ := leftEndpoint hT
  constructor
  · intro i
    have vdiff := weighted hT ha hu hR Y (fun (t : Icc (0:ℝ) T) => ζ t) weak rep i t₀
    have same (x : Space) : (ζ t₀ x).snd i = exactFlow.v 0 x i-(U (0,x)).fst i := by
      change (ζ 0 x).snd i = _
      rw [diff]
      rfl
    have d : HasNormAtMost s (fun x => exactFlow.v 0 x i-(U (0,x)).fst i) (C*‖spatialSobolevTraceSize Y q‖) := by
      simpa only [same] using vdiff
    have add : ((fun x : Space => (U (0,x)).fst i)+(fun x => exactFlow.v 0 x i-(U (0,x)).fst i)) =
        (fun x => exactFlow.v 0 x i) := by
      funext x
      simp only [Pi.add_apply]
      abel
    have raw := (vInit i).add d
    rw [add] at raw
    exact raw.mono_budget (by gcongr)
  · simpa only [ρeq] using ρInit

end ChaplyginBlowup.Seed
