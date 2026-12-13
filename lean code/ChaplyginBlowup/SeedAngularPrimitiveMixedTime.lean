import ChaplyginBlowup.SeedClosedPrimitiveSpatialGrades
import ChaplyginBlowup.SeedAngularMaterialJets

/-! The angular primitive in the longitudinal update. For positive
angular order its derivative is the preceding angular derivative of the
same source. For order zero the normalized primitive costs at most two
periods. The physical derivative word can include the two time faces. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Angle Acoustic

theorem closed_angular_primitive_mixed_grade {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p T H R : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hH : 0 ≤ H) (hR : 0 ≤ R) {K : Set Space} (hK : IsCompact K)
    (F : SpaceTime × ℝ → E) (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let α (k : ℕ) := List.replicate k ((0,1):SpaceTime × ℝ)
    let P (e : SpaceTime × ℝ) := normalizedPrimitive p (fun β => F (e.1,β)) e.2
    let read (k : ℕ) (f : SpaceTime × ℝ → E) (s : ℝ) (x : Space) :=
      orderedDerivativeWithin S l (fun z => orderedDerivativeWithin Ω (α k) f (z,s)) (t,x)
    ContDiffOn ℝ ∞ F Ω → (∀ y ∈ S, y.2 ∉ K → ∀ β, F (y,β) = 0) →
    (∀ y ∈ S, Function.Periodic (fun β => F (y,β)) p ∧ averageOf p (fun β => F (y,β)) = 0) →
    (∀ β, SpatialGevreyL2 (read (j-1) F β) H R) →
    SpatialGevreyL2 (read j P θ) ((max 1 (2*p))*H) R := by
  intro S Ω α P read sF off pm src
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sP : ContDiffOn ℝ ∞ P Ω := normalizedPrimitive_contDiffOn_product
    (isClosed_Icc.prod isClosed_univ) ((convex_Icc _ _).prod convex_univ) hs hp.le sF
  cases j with
  | zero =>
    have g := closedWord_normalizedPrimitive_spatial_grade hp hT hK t l θ sF off pm src
    exact spatialGevreyL2_mono (by positivity) hR
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hH) le_rfl g
  | succ j =>
    have eq : EqOn (fun z => orderedDerivativeWithin Ω (α (j+1)) P (z,θ))
        (fun z => orderedDerivativeWithin Ω (α j) F (z,θ)) S := by
      intro z hz
      have cont : Continuous (fun s : ℝ => F (z,s)) := continuousOn_univ.mp
        (sF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun s _ => ⟨hz,mem_univ s⟩))
      have hd : deriv (normalizedPrimitive p (fun s => F (z,s))) = fun s => F (z,s) :=
        funext fun s => (normalizedPrimitive_hasDerivAt p cont s).deriv
      calc
        _ = iteratedDeriv (j+1) (normalizedPrimitive p (fun s => F (z,s))) θ :=
          closedProfile_angleJet_eq_iteratedDeriv hs sP (j+1) hz θ
        _ = iteratedDeriv j (fun s => F (z,s)) θ := by rw [iteratedDeriv_succ',hd]
        _ = _ := (closedProfile_angleJet_eq_iteratedDeriv hs sF j hz θ).symm
    have word : read (j+1) P θ = read j F θ := funext fun x =>
      orderedDerivativeWithin_congr_eqOn eq l (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [word]
    exact spatialGevreyL2_mono hH hR (le_mul_of_one_le_left hH (le_max_left 1 (2*p))) le_rfl
      (by simpa only [Nat.add_one_sub_one] using src θ)

end ChaplyginBlowup.Seed
