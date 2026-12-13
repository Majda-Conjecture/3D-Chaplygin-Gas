import ChaplyginBlowup.SeedProfileFastProductPositiveTime
import ChaplyginBlowup.SeedClosedTimeFiniteSum
import ChaplyginBlowup.SeedSlowProductComponentGrades

/-! The slow term contains only the three Cartesian derivatives.
Its positive time jets obey the same cubic Mach bound as the fast term. -/
noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem slowProfile_positive_time (n : ℕ) (hn : 0 < n) {H T μ R : ℝ} (hH : 1 ≤ H)
    (hT : 0 < T) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hR : 0 ≤ R) (t : Icc (0:ℝ) T)
    (u : SpaceTime → SoundState) (J : SpaceTime → SoundJet) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let e (k : ℕ) := if k = 0 then 0 else 1
    let w (i : Fin 3) (z : SpaceTime) := J z (0,axis i)
    let f (z : SpaceTime) := soundSpaceOperator (u z) (J z)
    ContDiffOn ℝ ∞ u S → (∀ i, ContDiffOn ℝ ∞ (w i) S) →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (fun z => (u z).fst) (t,x)) (H*μ^(1+e k)) R ∧
      SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (fun z => (u z).snd) (t,x)) (H*μ^2) R ∧
      ∀ i, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => (w i z).fst) (t,x)) (H*μ^(1+e k)) R ∧
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => (w i z).snd) (t,x)) (H*μ^2) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => (f z).fst) (t,x))
      (3*(fastProfileTimeBudget n H*μ^3)) (2*(2*R)) ∧
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => (f z).snd) (t,x))
      (3*(fastProfileTimeBudget n H*μ^3)) (2*(2*R)) := by
  intro S d e w f hu hw g
  let P (i : Fin 3) (z : SpaceTime) := profileFastProduct (axis i) (u z) (w i z)
  have hH₀ := zero_le_one.trans hH
  have constant (i : Fin 3) (k : ℕ) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d k) (fun _ : SpaceTime => axis i) (t,x)) (H*μ^e k) R := by
    cases k with
    | zero =>
      intro l x
      cases l with
      | nil => simpa [d,e,axis,PiLp.norm_single,orderedDerivativeWithin,orderedDerivative] using hH
      | cons j l =>
        change ‖orderedDerivative ((j::l).map axis) (fun _ : Space => axis i) x‖ ≤ _
        rw [orderedDerivative_const_nonempty (axis i) _ (by simp)]
        simp only [Pi.zero_apply,norm_zero]
        positivity
    | succ k =>
      have vanish (j : ℕ) : orderedDerivativeWithin S (d (j+1)) (fun _ : SpaceTime => axis i) = 0 := by
        induction j with
        | zero => funext z; simp [d,orderedDerivativeWithin]
        | succ j ih =>
          funext z
          change fderivWithin ℝ (orderedDerivativeWithin S (d (j+1)) (fun _ : SpaceTime => axis i)) S z (1,0) = 0
          rw [ih]; simp
      intro l x
      simp_rw [vanish k]
      have hz : orderedDerivative (l.map axis) (fun _ : Space => (0:Space)) x = 0 := by
        cases l with
        | nil => rfl
        | cons j l => rw [orderedDerivative_const_nonempty (0:Space) _ (by simp)]; rfl
      change ‖orderedDerivative (l.map axis) (fun _ : Space => (0:Space)) x‖ ≤ _
      rw [hz,norm_zero]; positivity
  have each (i : Fin 3) := (profileFastProduct_positive_time n hn hH₀).2 hT hR hμ hμ₁ t
    (fun _ => axis i) u (w i) contDiffOn_const hu (hw i) (fun k hk => ⟨constant i k,(g k hk).1,
      (g k hk).2.1,(g k hk).2.2 i⟩)
  have sm (i : Fin 3) : ContDiffOn ℝ ∞ (P i) S := by
    let a := contDiffOn_const (s := S) (c := axis i) (𝕜 := ℝ) (n := ∞)
    exact (((a.inner ℝ hu.fst).smul (hw i)).sub (hu.snd.smul (((hw i).snd.smul a).prodMk (a.inner ℝ (hw i).fst))))
  have form (z) : f z = ∑ i : Fin 3, P i z := slow_product_as_coordinate_products _ _
  simp_rw [form,Prod.fst_sum,Prod.snd_sum]
  constructor
  · simpa using closedWord_sum_spatial_grade hT t (d n) (Finset.univ : Finset (Fin 3))
      (fun i z => (P i z).fst) (fun _ => fastProfileTimeBudget n H*μ^3) (fun i _ => (sm i).fst) (fun i _ => (each i).1)
  · simpa using closedWord_sum_spatial_grade hT t (d n) (Finset.univ : Finset (Fin 3))
      (fun i z => (P i z).snd) (fun _ => fastProfileTimeBudget n H*μ^3) (fun i _ => (sm i).snd) (fun i _ => (each i).2)

end ChaplyginBlowup.Seed
