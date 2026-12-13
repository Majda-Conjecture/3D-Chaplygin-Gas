import ChaplyginBlowup.SeedInitialDataAfterNewtonCorrection
import ChaplyginBlowup.SeedPreparedCorrectedInitialFourier

/-! Physical output of the seed correction at a fixed finite phase sum.
The same flow is used for the equation, reflection, initial density and
the closed-interval weighted time jets. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev

structure ClosedSeedNewtonSolution (U : SpaceTime → SoundState) (T aw R err : ℝ) (q : ℕ) where
  flow : Flow
  solves : SolvesOn flow T
  closedSmooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (flow.v z.1 z.2,(flow.ρ z.1 z.2)⁻¹))
    (Icc 0 T ×ˢ (univ : Set Space))
  initialDensity : ∀ x, flow.ρ 0 x = ((U (0,x)).snd)⁻¹
  reflection : ∀ (t : Icc (0:ℝ) T) x, flow.ρ t (-x) = flow.ρ t x ∧ flow.v t (-x) = -flow.v t x
  subsonic : ∀ (t : Icc (0:ℝ) T) x, (1:ℝ)/2 ≤ (flow.ρ t x)⁻¹ ∧ (flow.ρ t x)⁻¹ ≤ 2 ∧
    ‖flow.v t x‖ ≤ (1/2:ℝ)*(flow.ρ t x)⁻¹
  jet : Fin 3 → ℝ → Space → AcousticFibre
  weightedJet : Fin 3 → List Space → Trace T EnergySpace
  physicalError : ∀ (t : Icc (0:ℝ) T) x, jet 0 t x = soundFibreEquiv ((flow.v t x,(flow.ρ t x)⁻¹)-U (t,x))
  timeDerivative : ∀ (i : Fin 2) t x, HasDerivAt (fun s => jet i.castSucc s x) (jet i.succ t x) t
  representative : ∀ i (t : Icc (0:ℝ) T), (weightedJet i [] t : Space → AcousticFibre) =ᵐ[volume]
    fun x => conjugatingWeight aw R x • jet i t x
  weakDerivatives : ∀ i k t, HasSpatialWeakDerivativesTo k (fun l => weightedJet i l t)
  weightedL2 : ∀ i, Real.sqrt ((2*Real.pi)^3)*‖spatialSobolevTraceSize (weightedJet i) q‖ ≤ err
  weightedPointwise : ∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
    conjugatingWeight aw R x*‖orderedDerivative (l.map axis) (jet i t) x‖ ≤ err
  spatialDecay : ∃ C : ℝ, ∀ (t : Icc (0:ℝ) T) x,
    conjugatingWeight aw R x*(‖flow.v t x‖+‖(flow.ρ t x)⁻¹-1‖) ≤ C
  spatialSobolev : ∀ (t : Icc (0:ℝ) T) (l : List (Fin 3)),
    MemLp (orderedDerivative (l.map axis) (flow.v t)) 2 volume ∧
    MemLp (orderedDerivative (l.map axis) (fun x => (flow.ρ t x)⁻¹-1)) 2 volume

theorem ClosedSeedNewtonSolution.real_initial_data_at_mach {s : ℝ} (q : ℕ) (hs : s ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T aw R err μ freq vB cB : ℝ} {U : SpaceTime → SoundState},
    (seed : ClosedSeedNewtonSolution U T aw R err q) → 0 ≤ aw → aw ≤ (3:ℝ)/2 → 1 ≤ R →
    1 ≤ freq → R*err ≤ μ^2*freq⁻¹ →
    (∀ i : Fin 3, HasNormAtMost s (fun x => (U (0,x)).fst i) vB) →
    HasNormAtMost s (fun x => ((U (0,x)).snd)⁻¹-1) cB →
    (∀ i : Fin 3, HasNormAtMost s (fun x => seed.flow.v 0 x i) (vB+K*μ^2)) ∧
    HasNormAtMost s (fun x => seed.flow.ρ 0 x-1) cB := by
  obtain ⟨C,hC,correct⟩ := initial_data_after_newton_correction q hs
  let A := Real.sqrt ((2*Real.pi)^3)
  have ap : 0 < A := Real.sqrt_pos.2 (pow_pos (mul_pos (by norm_num) Real.pi_pos) 3)
  refine ⟨C/A,div_pos hC ap,?_⟩
  intro T aw R err μ freq vB cB U seed ha hu hR hf pay vInit ρInit
  have hT := seed.solves.positiveTime.le
  have n := seed.weightedL2 0
  change A*‖spatialSobolevTraceSize (seed.weightedJet 0) q‖ ≤ err at n
  have e0 := (mul_nonneg ap.le (norm_nonneg _)).trans n
  have eμ : err ≤ μ^2 := (le_mul_of_one_le_left e0 hR).trans (pay.trans
    (mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ hf)))
  have norm : ‖spatialSobolevTraceSize (seed.weightedJet 0) q‖ ≤ μ^2/A := by
    rw [le_div_iff₀ ap,mul_comm]
    exact n.trans eμ
  have both := correct hT ha hu hR U seed.flow (seed.weightedJet 0) (seed.jet 0) vB cB (μ^2/A)
    vInit ρInit seed.initialDensity (seed.physicalError (leftEndpoint hT)) (seed.weakDerivatives 0)
    (seed.representative 0) norm
  have coeff : C*(μ^2/A) = C/A*μ^2 := by ring
  simpa only [coeff] using both

end ChaplyginBlowup.Seed
