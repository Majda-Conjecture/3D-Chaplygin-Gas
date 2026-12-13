import ChaplyginBlowup.ManuscriptHistorySingleLayerBound
import ChaplyginBlowup.SeedClosedNewtonSolution
import ChaplyginBlowup.SoundEulerRepresentation
import ChaplyginBlowup.OldWindowJointSobolevOrder
import ChaplyginBlowup.ManuscriptFourierNorm

/-! The history estimate applies to the physical flow of the supplied
Newton correction. It uses the actual approximation trace on the same
earlier window, including a window of length zero. -/

noncomputable section

open Set MeasureTheory

namespace ChaplyginBlowup.Seed

open Acoustic Sobolev TimeSobolev

private theorem flowSoundField_eq_normalized (F : Flow) (z : SpaceTime) :
    flowSoundField F z = soundFibreEquiv (F.v z.1 z.2,(F.ρ z.1 z.2)⁻¹)-soundRest := by
  apply WithLp.ofLp_injective 2
  change ((F.ρ z.1 z.2)⁻¹-1,F.v z.1 z.2) = ((F.ρ z.1 z.2)⁻¹-1,F.v z.1 z.2-0)
  rw [sub_zero]

set_option maxHeartbeats 18000000 in
theorem ClosedSeedNewtonSolution.history_of_actual_approximation
    {S T a R err f leading mean : ℝ} {q : ℕ} {Z : SpaceTime → SoundState}
    (child : ClosedSeedNewtonSolution Z T a R err q) (parent : Flow)
    (hS : 0 ≤ S) (hST : S ≤ T) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 4 ≤ f)
    (A : List Space → Trace S EnergySpace) (hA : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => A l t)) :
    let L := (2:ℝ)^(q+1)*(2:ℝ)^q
    let W := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    (∀ t, (A [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      soundFibreEquiv (Z (t,x))-soundFibreEquiv (parent.v t x,(parent.ρ t x)⁻¹)) →
    ‖spatialSobolevTraceSize A q‖ ≤ leading+mean →
    L*leading ≤ f^(-2:ℝ) → L*mean ≤ f^(-7/4:ℝ) →
    L*(W*(err/angularFourierFactor)) ≤ f^(-3:ℝ) →
    ∃ (V : List Space → Trace S (HilbertSpatialL2 Space)) (C : List Space → Trace S (HilbertSpatialL2 ℝ)),
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t)) ∧
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => C l t)) ∧
      (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => child.flow.v t x-parent.v t x) ∧
      (∀ t, (C [] t : Space → ℝ) =ᵐ[volume] fun x => (child.flow.ρ t x)⁻¹-(parent.ρ t x)⁻¹) ∧
      ∀ m ≤ q, ‖spatialSobolevTraceSize V m+spatialSobolevTraceSize C m‖ ≤ f⁻¹ := by
  intro L W hApprox hSize hOsc hMean hErr
  let j (t : Icc (0:ℝ) S) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
  let p (t : Icc (0:ℝ) S) (x : Space) := flowSoundField parent (t,x)
  let b (t : Icc (0:ℝ) T) (x : Space) := soundFibreEquiv (Z (t,x))-soundRest
  let u (t : Icc (0:ℝ) T) (x : Space) := flowSoundField child.flow (t,x)
  have old_trace (t : Icc (0:ℝ) S) : (A [] t : Space → AcousticFibre) =ᵐ[volume] fun x => b (j t) x-p t x := by
    refine (hApprox t).trans (.of_forall fun x => ?_)
    change _ = soundFibreEquiv (Z (t,x))-soundRest-flowSoundField parent (t,x)
    rw [flowSoundField_eq_normalized]
    abel
  have correction_trace (t : Icc (0:ℝ) T) : (child.weightedJet 0 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (u t x-b t x) := by
    refine (child.representative 0 t).trans (.of_forall fun x => ?_)
    change conjugatingWeight a R x • child.jet 0 t x =
      conjugatingWeight a R x • (flowSoundField child.flow (t,x)-(soundFibreEquiv (Z (t,x))-soundRest))
    rw [child.physicalError t x,map_sub,flowSoundField_eq_normalized]
    congr 1
    abel
  have hNorm : ‖spatialSobolevTraceSize (child.weightedJet 0) q‖ ≤ err/angularFourierFactor :=
    (le_div_iff₀ angularFourierFactor_pos).mpr ((mul_comm _ _).le.trans (child.weightedL2 0))
  have hPaid : L*(W*‖spatialSobolevTraceSize (child.weightedJet 0) q‖) ≤ f^(-3:ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm (by dsimp only [W]; positivity))
      (by dsimp only [L]; positivity)).trans hErr
  obtain ⟨C,V,hC,hV,rC,rV,bound⟩ := exists_manuscriptHistorySingleLayerBound
    hS hST ha ha' hR hf q p b u A (child.weightedJet 0) hA (child.weakDerivatives 0)
    old_trace correction_trace hSize hOsc hMean hPaid
  refine ⟨V,C,hV,hC,rV,?_,?_⟩
  · intro t
    refine (rC t).trans (.of_forall fun x => ?_)
    change (child.flow.ρ t x)⁻¹-1-((parent.ρ t x)⁻¹-1) = _
    ring
  · intro m hm
    exact (norm_joint_spatialSobolevTraceSize_monotone V C hm).trans
      ((norm_add_le _ _).trans ((add_comm _ _).le.trans bound))

end ChaplyginBlowup.Seed
