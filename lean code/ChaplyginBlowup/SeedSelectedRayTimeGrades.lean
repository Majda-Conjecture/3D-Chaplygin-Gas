import ChaplyginBlowup.SeedPreparedRayCoefficientTime
import ChaplyginBlowup.SeedTransportAllTimeGrades

/-! Positive Eulerian time derivatives of the actual leading amplitude from
the same preparations and particle-ray equation as the finite profiles. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem PreparedFiniteSeedHistory.amplitude_time_grades (b : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hB : 0 ≤ B)
    (hR : 0 < R) (hP : 1 ≤ P) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧
      ∀ {X τ μ : ℝ}, 2 ≤ X → 0 < τ → 0 < μ → μ ≤ 1 → ∀ {N : ℕ}
        {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
        {V : ℕ → SoundProfile} {J : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V J →
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let v (z : SpaceTime) := w.v z.1 z.2
      let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
      let rad := max D (Q*X^1000)
      let cost := ∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖
      let K := 1+(2:ℝ)^b*(‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖*H+cost*H*(4*((8:ℝ)^b*rad)))
      (∀ z ∈ S, fderivWithin ℝ a S z (1,v z) =
        amplitudeRhs (velocityJacobian v z) (m z) (a z)) →
      ∀ (t : I) i, i ≤ b → SpatialGevreyL2
        (fun x => orderedDerivativeWithin S (d i) a (t,x))
        (K^i*A*μ^(if i = 0 then 1 else 2)) ((8:ℝ)^i*rad) := by
  obtain ⟨H,D,hH,hD,all⟩ := PreparedFiniteSeedHistory.ray_coefficient_time_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  refine ⟨H,D,hH,hD,?_⟩
  intro X τ μ hX hτ hμ hu N w φ m a P₂ V J history T I S v d rad cost K law t i hi
  obtain ⟨hL,coeff⟩ := all hτ hμ hu history
  obtain ⟨_,_,_,_,_,_,sw,_,_,sa,_,_,_,_,_,_,_,_,_,_,_,_,amp,_⟩ := history
  let L (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
  have hT : 0 < T := div_pos hτ hμ
  have hQX : 0 ≤ Q*X^1000 := mul_nonneg hQ.le (pow_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans hX) _)
  have hRad : 0 ≤ rad := hD.le.trans (le_max_left _ _)
  have zeroWord (l : List SpaceTime) : orderedDerivativeWithin S l (0 : SpaceTime → Space) = 0 := by
    induction l with
    | nil => rfl
    | cons e w ih =>
      funext z
      change fderivWithin ℝ (orderedDerivativeWithin S w (0 : SpaceTime → Space)) S z e = 0
      rw [ih,fderivWithin_zero]
      rfl
  have zeroSpatial : SpatialGevreyL2 (fun _ : Space => (0:Space)) 0 rad := by
    intro l
    rw [orderedDerivative_zero]
    exact ⟨MeasureTheory.MemLp.zero,by simp⟩
  have zeroGrade (j : ℕ) : SpatialGevreyL2
      (fun x => orderedDerivativeWithin S (d j) (0 : SpaceTime → Space) (t,x)) (A*μ^2) rad := by
    rw [zeroWord]
    exact spatialGevreyL2_mono le_rfl hRad (mul_nonneg hA.le (sq_nonneg μ)) le_rfl zeroSpatial
  have ode (z : SpaceTime) (hz : z ∈ S) :
      fderivWithin ℝ a S z (1,v z) = L z (a z)+(0:Space) := by
    simpa only [L,rayAmplitudeCoefficient_apply,add_zero] using law z hz
  have inputs (j : ℕ) (hj : j < b) :=
    And.intro (spatialGevreySup_mono (mul_nonneg hH.le hμ.le) hD.le le_rfl (le_max_left D (Q*X^1000)) (coeff t j hj.le).1)
      (And.intro (spatialGevreySup_mono (mul_nonneg hH.le hμ.le) hD.le le_rfl (le_max_left D (Q*X^1000)) (coeff t j hj.le).2)
        (zeroGrade j))
  have value := spatialGevreyL2_mono (mul_nonneg hA.le hμ.le) hQX le_rfl (le_max_right D _) (amp t).2.1
  have smoothZero : ContDiffOn ℝ ∞ (0 : SpaceTime → Space) S := contDiffOn_const
  exact forced_transport_finite_time_grades hT hH.le hA.le hRad hμ.le hu b t v L a (0 : SpaceTime → Space)
    sw.fst hL sa smoothZero ode inputs value i hi

end ChaplyginBlowup.Seed
