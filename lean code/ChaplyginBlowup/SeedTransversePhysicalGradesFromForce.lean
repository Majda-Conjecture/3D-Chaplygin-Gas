import ChaplyginBlowup.SeedPreparedCancelledTransverseTransport
import ChaplyginBlowup.SeedTransverseMixedUniformSlice
import ChaplyginBlowup.SeedPolynomialPhysicalMixedNorm
import ChaplyginBlowup.SeedCompletedStateFixedAngle

/-! A quadratically small physical force gives the full mixed estimates
of the same zero-initial transverse correction. Its value costs one
power of Mach on the long slab, while its positive time jets retain two. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.transverse_physical_grades_from_force (b q : ℕ)
    {τ₀ speed A Q At Qt B R P r M Mt : ℝ} (ht : 0 < τ₀) (hB : 0 ≤ B)
    (hR : 0 < R) (hP : 1 ≤ P) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
    ∀ {N k : ℕ}, 2 ≤ k → k ≤ N → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := w.v z.1 z.2
    let W (z : SpaceTime) : SoundState := (v z,(w.ρ z.1 z.2)⁻¹)
    ∀ {ini before : ℕ → SoundProfile} {F L : SpaceTime → SoundState} {κ : SpaceTime × ℝ → Space}
      {U : SoundProfile} {J J' : Set Space},
    ini 2 = P₂ → FiniteProfileConstruction T period W m ini k before →
    (∀ i < k, V i = before i) → V k = (fun e => before k e+L e.1+(κ e,0)) →
    IsCompact J → IsCompact J' → ClosedProfileStepEquations T period k W L m before κ U J J' →
    (∀ y θ, κ ((0,y),θ) = 0) → (∀ s ∈ I, ∀ x ∉ J, L (s,x) = 0) →
    ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ L S →
    (∀ i ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (before i) Ω) →
    EqOn (soundJetLinearizationWithin S W L) F S →
    EqOn F (fun z => -averageOf period (fun θ => profileKnownForce k (m z) before (z,θ)+
      (inner ℝ (m z) (before k (z,θ)).fst • (profileAngleDerivative (before 1) (z,θ)).fst,0))) O →
    let f := cancelledTransverseInput S k W F L m before
    let Z := X^q
    (∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (profileTimeAngleSlice T f t i j θ)
      ((Z*(Z^j*(j.factorial:ℝ)^2))*μ^2) Z) →
    ∀ (t : I) i, i ≤ b → ∀ j (l : List (Fin 3)),
      ProfileMixedBounds (profileMixedJet T κ t i j l)
        (μ^(if i=0 then 1 else 2 : ℕ)*(X^(p*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)) := by
  obtain ⟨Cp,Dp,Ce,R₀,Qe,Hc,Rc,hCp,hDp,hCe,hR₀,hQe,hHc,hRc,solve⟩ := transverse_from_cancelled_input b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) ht hB hR hP hr hM hMt
  let Z (x : ℝ) := x^q
  let D (x : ℝ) := max R₀ (2*max Dp (Z x))
  let Rv (x : ℝ) := Qe*(1+12*D x)
  let Rd (x : ℝ) := max Rc (max (Rv x) (D x))
  let D₁ := ∑ l : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj l : Space →L[ℝ] ℝ)‖
  let Kt (x : ℝ) := 1+(2:ℝ)^b*(‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖*Hc+D₁*Hc*(4*((8:ℝ)^b*Rd x)))
  let amp (x : ℝ) := (1+(Kt x)^b)*(1+Ce*τ₀)*Cp*Z x
  let rad (x : ℝ) := (8:ℝ)^b*Rd x
  have z : HasSeedScalePowerBound Z := HasSeedScalePowerBound.coordinate.pow q
  have d : HasSeedScalePowerBound D :=
    (HasSeedScalePowerBound.const _).max ((HasSeedScalePowerBound.const 2).mul ((HasSeedScalePowerBound.const _).max z))
  have rv : HasSeedScalePowerBound Rv := (HasSeedScalePowerBound.const _).mul
    ((HasSeedScalePowerBound.const 1).add ((HasSeedScalePowerBound.const 12).mul d))
  have rd : HasSeedScalePowerBound Rd := (HasSeedScalePowerBound.const _).max (rv.max d)
  have kt : HasSeedScalePowerBound Kt := by
    dsimp only [Kt]
    repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.add
                  | apply HasSeedScalePowerBound.mul
  have ga : HasSeedScalePowerBound amp :=
    ((((HasSeedScalePowerBound.const 1).add (kt.pow b)).mul (HasSeedScalePowerBound.const _)).mul
      (HasSeedScalePowerBound.const Cp)).mul z
  have gr : HasSeedScalePowerBound rad := (HasSeedScalePowerBound.const _).mul rd
  obtain ⟨p,read⟩ := polynomial_mixed_bound_of_physical_slices (F := Space) ga z gr
  refine ⟨p,?_⟩
  intro X hX τ μ hτ leτ hμ hu N k hk kN w φ m a P₂ V K hist T I S O Ω v W
    ini before F L κ U J J' ini2 prev early shape cJ cJ' step zero off sf sl reg eq src f Zx force t i hi j l
  have energy := (solve hτ leτ hμ hu hk kN hist ini2 prev early shape cJ cJ' step zero off sf sl reg eq src).2
  have z₀ : 0 ≤ Z X := pow_nonneg (zero_le_one.trans (one_le_two.trans hX)) _
  have d₀ : 0 ≤ D X := hR₀.le.trans (le_max_left _ _)
  have v₀ : 0 ≤ Rv X := by dsimp only [Rv]; positivity
  have vr : Rv X ≤ Rd X := (le_max_left _ _).trans (le_max_right _ _)
  have rd₀ := v₀.trans vr
  have d₁ : 0 ≤ D₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have k₁ : 1 ≤ Kt X := by dsimp only [Kt]; apply le_add_of_nonneg_right; positivity
  have k₀ := zero_le_one.trans k₁
  have a₀ : 0 ≤ amp X := by dsimp only [amp]; positivity
  have r₀ : 0 ≤ rad X := mul_nonneg (by positivity) rd₀
  have w₀ : 0 ≤ (Z X)^j*(j.factorial:ℝ)^2 := mul_nonneg (pow_nonneg z₀ _) (sq_nonneg _)
  apply read X hX a₀ z₀ r₀ (div_pos hτ hμ) (pow_nonneg hμ.le _) t i j κ step.1 _ l
  intro θ
  have run := energy j θ (mul_nonneg z₀ w₀) z₀ (fun s k hk => force s k hk j θ) t
  have mixed := transverse_mixed_uniform_slice hμ leτ ht.le hCe.le hCp.le z₀ w₀ v₀ vr k₁ b i hi t
    (fun z => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) κ (z,θ)) run.1 run.2
  simpa only [mul_comm (μ^(if i=0 then 1 else 2 : ℕ))] using mixed

end ChaplyginBlowup.Seed
