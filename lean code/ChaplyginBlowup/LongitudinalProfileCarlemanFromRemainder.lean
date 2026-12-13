import ChaplyginBlowup.LongitudinalProfileFromRemainderBudgets
import ChaplyginBlowup.LongitudinalOrderedWordWeight

/-! Propagate the manuscript's order-sixteen weight through the actual
inverse symbol and the zero-mean primitive. The coefficient only pays for
the slow directions assigned to it in the Leibniz formula. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Angle DerivativeWeight

theorem longitudinalProfile_carleman_from_remainder {T p : ℝ} (ht : 0 < T) (hp : 0 < p)
    {K : Set Space} (hK : IsCompact K) (X Y m : SpaceTime → Space) (c : SpaceTime → ℝ)
    (R P : SoundProfile) (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ)
    (w : Space → ℝ) (hw : Continuous w) {amp A r s h d : ℝ} (positive : 0 < amp)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s) (hh : 0 ≤ h) (hd : 0 ≤ d) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    let b (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    let parts := derivativePartitions l
    let a (i : Fin parts.length) := (parts.get i).1
    let u (i : Fin parts.length) := (parts.get i).2
    let H (v : List SpaceTime) := h*weight v.length A r
    let D (v : List SpaceTime) := d*weight (v.length+(j-1)) A s
    let jet (i : Fin parts.length) := closedProfileAngleWord t (u i) (j-1) R
    let out := closedProfileAngleWord t l j P
    let C := max 1 (2*p)
    let bound := (3*C*h*d)*weight (l.length+(j-1)) A (max r s)
    ContinuousOn X S → ContinuousOn Y S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ c S →
    (∀ u ∈ I, ∀ x, X (u,Y (u,x)) = x) →
    (∀ u ∈ I, ∀ y ∈ K, c (u,X (u,y)) ≠ 0 ∧ m (u,X (u,y)) ≠ 0) →
    ContDiffOn ℝ ∞ R Ω → (∀ e ∈ Ω, Y e.1 ∉ K → R e=0) → ContDiffOn ℝ ∞ P Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0) →
    (∀ z ∈ S, ∀ θ, HasDerivAt (fun α => P (z,α)) (-phaseAcousticInverse (c z) (m z) (R (z,θ))) θ) →
    (∀ i x, Y (t,x) ∈ K → ‖orderedDerivativeWithin S (a i) b (t,x)‖ ≤ H (a i)) →
    (∀ i, (∀ y, ‖jet i y‖ ≤ amp*D (u i)) ∧
      eLpNorm (fun y : Space × ℝ => w y.1 • jet i y) 2 ν ≤ ENNReal.ofReal (amp*D (u i))) →
    (∀ y, ‖out y‖/amp ≤ bound) ∧
      eLpNorm (fun y : Space × ℝ => w y.1 • out y) 2 ν ≤ ENNReal.ofReal (amp*bound) := by
  intro I S Ω ν b parts a u H D jet out C bound cx cy sm sc inv nz sR off sP norm rate geom input
  have Hpos (v : List SpaceTime) : 0 ≤ H v := by dsimp only [H,weight]; positivity
  have Dpos (v : List SpaceTime) : 0 ≤ D v := by dsimp only [D,weight]; positivity
  have Cpos : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have est := longitudinalProfile_mixed_bounds_from_remainder ht hp hK X Y m c R P t l j w hw
    positive H D D cx cy sm sc inv nz sR off sP norm rate (fun i => ⟨Hpos _,geom i⟩) input
  let total := ∑ i, H (a i)*D (u i)
  have scaled : total = (h*d) * ∑ i, weight (a i).length A r * weight ((u i).length+(j-1)) A s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by dsimp only [H,D]; ring)
  have cap : C*total ≤ bound := calc
    _ = C*(h*d) * ∑ i, weight (a i).length A r * weight ((u i).length+(j-1)) A s := by
      rw [scaled,← mul_assoc C (h*d)]
    _ ≤ C*(h*d) * (3*weight (l.length+(j-1)) A (max r s)) :=
      mul_le_mul_of_nonneg_left (ordered_partition_angle_weight_sum l (j-1) hA hr hs) (by positivity)
    _ = _ := by dsimp only [bound]; ring
  have budget : ENNReal.ofReal total = ∑ i, ENNReal.ofReal (H (a i))*ENNReal.ofReal (D (u i)) := by
    dsimp only [total]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Hpos (a i)) (Dpos (u i)))]
    exact Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_mul (Hpos _))
  refine ⟨fun y => (est.1 y).trans cap,est.2.trans ?_⟩
  rw [← budget,← ENNReal.ofReal_mul Cpos,← ENNReal.ofReal_mul positive.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left cap positive.le)

end ChaplyginBlowup.Acoustic
