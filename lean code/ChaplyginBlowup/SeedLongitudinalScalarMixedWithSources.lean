import ChaplyginBlowup.SeedLongitudinalScalarMixedGrade

/-! Restore the actual mean and unaveraged periodic source after estimating
the two linearized scalar terms. All three summands refer to the same
longitudinal remainder at the same time and angle. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem longitudinal_scalar_mixed_with_sources {T R A B H₀ H₁ μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 ≤ μ) (hu : μ ≤ 1) (t : Icc (0:ℝ) T)
    (i j : ℕ) (θ : ℝ) (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (u κ : SpaceTime × ℝ → Space) (σ F meanF periodicF : SpaceTime × ℝ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let e (k : ℕ) : ℕ := if k=0 then 0 else 1
    let g (z : SpaceTime) := fderiv ℝ (fun x => c (z.1,x)) z.2
    let D (y : SpaceTime × ℝ) := fderivWithin ℝ (fun z => σ (z,y.2)) S y.1 (1,v y.1)
    let div (w : SpaceTime × ℝ → Space) (y : SpaceTime × ℝ) := spatialDivergence (fun z => w (z,y.2)) y.1
    let read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (f : SpaceTime × ℝ → E) (x : Space) :=
      orderedDerivativeWithin S (d k) (fun z => orderedDerivativeWithin Ω α f (z,θ)) (t,x)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ κ Ω →
    ContDiffOn ℝ ∞ σ Ω → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ meanF Ω → ContDiffOn ℝ ∞ periodicF Ω →
    (∀ y ∈ Ω, F y-(meanF y+periodicF y) = D y+g y.1 (u y)-c y.1*div u y-spatialDivergence v y.1*σ y+
      (g y.1 (κ y)-c y.1*div κ y)) →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) v (t,x)) (A*μ) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) c (t,x)) (A*μ^(e k)) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) g (t,x)) (A*μ^(e k)) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (spatialDivergence v) (t,x)) (A*μ^(e k)) R) →
    (∀ k ≤ i, SpatialGevreyL2 (read k u) (B*μ^(1+e k)) R ∧ SpatialGevreyL2 (read k κ) (B*μ^(1+e k)) R) →
    (∀ k ≤ i+1, SpatialGevreyL2 (read k σ) (B*μ^2) R) →
    SpatialGevreyL2 (read i meanF) (H₀*μ^(1+e i)) (8*R) →
    SpatialGevreyL2 (read i periodicF) (H₁*μ^(1+e i)) (8*R) →
    SpatialGevreyL2 (read i F) ((longitudinalScalarCost i R A*B+(H₀+H₁))*μ^(1+e i)) (8*R) := by
  intro S Ω d α e g D div read sv sc su sk ss sF sM sP law geom vel scalar gm gp
  let src := meanF+periodicF
  let clean := F-src
  have sSrc : ContDiffOn ℝ ∞ src Ω := sM.add sP
  have sClean : ContDiffOn ℝ ∞ clean Ω := sF.sub sSrc
  have main := longitudinal_scalar_mixed_from_physical_fields hT hR hA hB hμ hu t i j θ
    v c u κ σ clean sv sc su sk ss law geom vel scalar
  have sourceBound := (closed_profile_mixed_add_sub hT t (d i) α θ meanF periodicF sM sP gm gp).1
  have total := (closed_profile_mixed_add_sub hT t (d i) α θ clean src sClean sSrc main sourceBound).1
  have eq : clean+src = F := sub_add_cancel _ _
  rw [eq] at total
  simpa only [add_mul] using total

end ChaplyginBlowup.Seed
