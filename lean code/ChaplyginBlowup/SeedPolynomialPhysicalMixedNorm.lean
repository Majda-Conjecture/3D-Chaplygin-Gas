import ChaplyginBlowup.SeedPolynomialScaleArithmetic
import ChaplyginBlowup.SeedPhysicalMixedFromSpatialL2

/-! Uniform spatial slices with polynomial coefficients in the scale
give the manuscript's single mixed factorial. The Mach factor is kept
outside the scale bound, including at the time endpoints. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem polynomial_mixed_bound_of_physical_slices {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {A B R : ℝ → ℝ} (pa : HasSeedScalePowerBound A) (pb : HasSeedScalePowerBound B)
    (pr : HasSeedScalePowerBound R) :
    ∃ k : ℕ, ∀ X ≥ (2:ℝ), 0 ≤ A X → 0 ≤ B X → 0 ≤ R X →
    ∀ {T ε : ℝ}, 0 < T → 0 ≤ ε → ∀ (t : Icc (0:ℝ) T) (i j : ℕ) (U : SpaceTime × ℝ → F),
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let θj := List.replicate j ((0,1):SpaceTime × ℝ)
    let ti := List.replicate i ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ U Ω →
    (∀ θ, SpatialGevreyL2 (fun x => orderedDerivativeWithin S ti
      (fun z => orderedDerivativeWithin Ω θj U (z,θ)) (t,x))
      ((A X*((B X)^j*(j.factorial:ℝ)^2))*ε) (R X)) →
    ∀ l : List (Fin 3), ProfileMixedBounds (profileMixedJet T U t i j l)
      (ε*(X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)) := by
  obtain ⟨E,hE,embed⟩ := profile_mixed_bounds_of_spatial_gevrey (F := F)
  let C (x : ℝ) := (1+E*(1+8*R x+(4*R x)^2*4))*A x
  have pc : HasSeedScalePowerBound C := by
    dsimp only [C]
    repeat' first
      | assumption
      | exact HasSeedScalePowerBound.const _
      | apply HasSeedScalePowerBound.add
      | apply HasSeedScalePowerBound.mul
  obtain ⟨k,pack⟩ := pc.mixed pb ((HasSeedScalePowerBound.const 4).mul pr)
  refine ⟨k,?_⟩
  intro X hX a₀ b₀ r₀ T ε hT hε t i j U S Ω θj ti su src l
  have c₀ : 0 ≤ C X := by dsimp only [C]; positivity
  have paid := pack X hX l.length j
  simp only [abs_of_nonneg c₀,abs_of_nonneg b₀,abs_of_nonneg (show 0 ≤ 4*R X by positivity)] at paid
  have result := embed hT (mul_nonneg (mul_nonneg a₀ (mul_nonneg (pow_nonneg b₀ _) (sq_nonneg _))) hε)
    r₀ t i j U su src l
  apply result.mono
  calc
    _ = ε*((C X*(B X)^j*(j.factorial:ℝ)^2)*(4*R X)^l.length*(l.length.factorial:ℝ)^2) := by
      dsimp only [C]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left paid hε

end ChaplyginBlowup.Seed
