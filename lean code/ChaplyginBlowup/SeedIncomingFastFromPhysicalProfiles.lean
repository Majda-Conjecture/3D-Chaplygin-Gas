import ChaplyginBlowup.SeedTransverseMixedFastAdvection
import ChaplyginBlowup.SeedPhysicalProfileSliceRates

/-! The extra fast term in the mean integrand uses the velocity of the
current incoming profile and the angular derivative of the first one. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem incoming_fast_from_physical_profiles {T X μ M R : ℝ} (hT : 0 < T) (hx : 0 ≤ X)
    (hμ : 0 ≤ μ) (hM : 0 ≤ M) (hR : 0 ≤ R) (i j q : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ)
    (m : SpaceTime → Space) (u : SpaceTime × ℝ → Space) (V : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z := X^q
    let Rc := 4*Z
    let D := 4*Rc
    let A := D*Z
    let R' := max R Rc
    let I := innerSL ℝ (E := Space)
    let P := (lsmul ℝ ℝ (E := Space)).flip
    let W := D^j*(j.factorial:ℝ)^2
    let g (e : SpaceTime × ℝ) := ⟪m e.1,u e⟫_ℝ • ((fderivWithin ℝ V Ω e) (0,1)).fst
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ V Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (List.replicate k ((1,0):SpaceTime)) m (t,x)) M R) →
    (∀ k ≤ i, ∀ n (l : List (Fin 3)),
      let size := X^(q*(l.length+n+1))*((l.length+n).factorial:ℝ)^2
      ProfileMixedBounds (profileMixedJet T u t k n l) (μ*size) ∧
      ProfileMixedBounds (profileMixedJet T (fun e => (V e).fst) t k n l) (μ*size)) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime))
      (fun z => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) g (z,θ)) (t,x))
      ((3*((2:ℝ)^i*‖P‖*A*((2:ℝ)^i*(‖I‖*M*Z)))*W)*μ^2) (2*(2*R')) := by
  intro S Ω Z Rc D A R' I P W g sm su sv normal input
  have z₀ : 0 ≤ Z := pow_nonneg hx _
  have r₀ : 0 ≤ Rc := mul_nonneg (by norm_num) z₀
  have d₀ : 0 ≤ D := mul_nonneg (by norm_num) r₀
  have a₀ : 0 ≤ A := mul_nonneg d₀ z₀
  have grow : Rc ≤ D := by dsimp only [D]; linarith only [r₀]
  apply transverse_incoming_fast_mixed_grade hT (hR.trans (le_max_left _ _)) d₀ a₀ z₀ hM hμ i j t θ
    m u V sm su sv (fun k hk => spatialGevreySup_mono hM hR le_rfl (le_max_left _ _) (normal k hk))
  intro n _ k hk
  have vel := (fixed_angle_profile_rates hT hx hμ t k n q su (fun l => (input k hk n l).1) θ).1
  have lead := (fixed_angle_profile_rates hT hx hμ t k (n+1) q sv.fst (fun l => (input k hk (n+1) l).2) θ).2
  constructor
  · apply spatialGevreyL2_mono (by positivity) r₀ _ (le_max_right _ _) vel
    calc
      μ*Z*Rc^n*(n.factorial:ℝ)^2 ≤ μ*Z*D^n*(n.factorial:ℝ)^2 := by gcongr
      _ = _ := by ring
  · apply spatialGevreySup_mono (by positivity) r₀ _ (le_max_right _ _) lead
    have fac := factorial_add_sq_le n 1
    simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] at fac
    refine (mul_le_mul_of_nonneg_left fac (mul_nonneg (mul_nonneg hμ z₀) (pow_nonneg r₀ _))).trans_eq ?_
    dsimp only [A,D]
    rw [pow_succ Rc n,mul_pow (4:ℝ) Rc n]
    ring

end ChaplyginBlowup.Seed
