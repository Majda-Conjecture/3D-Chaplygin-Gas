import ChaplyginBlowup.LongitudinalConstructOnMovingSupport
import ChaplyginBlowup.LongitudinalProfileCarlemanFromRemainder
import ChaplyginBlowup.LongitudinalCoefficientFromGeometryWords

/-! The physical mixed estimate of the constructed next longitudinal
profile on moving labels. Its coefficient costs come from the original
sound speed and normal; the amplitude divides the differentiated
profile on the selected slice. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Angle DerivativeWeight

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4500000 in
theorem constructed_longitudinal_mixed_grade {T p : ℝ} (ht : 0 < T) (hp : 0 < p)
    {K : Set Space} (hK : IsCompact K) (X Y m : SpaceTime → Space) (c : SpaceTime → ℝ)
    (R : SoundProfile) (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ) (w : Space → ℝ) (hw : Continuous w)
    {amp A r s C M δ d : ℝ} (positive : 0 < amp) (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (hδ : 0 < δ) (hd : 0 ≤ d) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    let P (e : SpaceTime × ℝ) := -phaseAcousticInverse (c e.1) (m e.1)
      (normalizedPrimitive p (fun θ => R (e.1,θ)) e.2)
    let V := 3*‖innerSL ℝ (E := Space)‖*M*M
    let Q := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*C*V
    let r' := (1+3*δ⁻¹*Q)*r
    let H := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*δ⁻¹*M
    let price := (3*max 1 (2*p)*H*d)*weight (l.length+(j-1)) A (max r' s)
    let out := closedProfileAngleWord t l j P
    ContinuousOn X S → ContinuousOn Y S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ c S →
    (∀ u ∈ I, ∀ x, X (u,Y (u,x)) = x) →
    (∀ u ∈ I, ∀ a ∈ K, δ ≤ |c (u,X (u,a))| * ‖m (u,X (u,a))‖^2) →
    ContDiffOn ℝ ∞ R Ω → (∀ e ∈ Ω, Y e.1 ∉ K → R e = 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) →
    (∀ x, Y (t,x) ∈ K → ∀ v : List SpaceTime, v.Sublist l →
      ‖orderedDerivativeWithin S v c (t,x)‖ ≤ C*weight v.length A r ∧
      ‖orderedDerivativeWithin S v m (t,x)‖ ≤ M*weight v.length A r) →
    (∀ v : List SpaceTime, v.Sublist l → let f := closedProfileAngleWord t v (j-1) R
      (∀ y, ‖f y‖ ≤ amp*(d*weight (v.length+(j-1)) A s)) ∧
      eLpNorm (fun y : Space × ℝ => w y.1 • f y) 2 ν ≤ ENNReal.ofReal (amp*(d*weight (v.length+(j-1)) A s))) →
    (∀ y, ‖out y‖/amp ≤ price) ∧
      eLpNorm (fun y : Space × ℝ => w y.1 • out y) 2 ν ≤ ENNReal.ofReal (amp*price) := by
  intro I S Ω ν P V Q r' H price out cx cy sm sc inverse lower sr off angular coeff input
  have nz (u : ℝ) (hu : u ∈ I) (a : Space) (ha : a ∈ K) : c (u,X (u,a)) ≠ 0 ∧ m (u,X (u,a)) ≠ 0 := by
    have pos := hδ.trans_le (lower u hu a ha)
    constructor <;> intro zero
    · rw [zero,abs_zero,zero_mul] at pos; exact lt_irrefl _ pos
    · rw [zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at pos; exact lt_irrefl _ pos
  obtain ⟨sp,_,pa,rate,_⟩ := longitudinal_primitive_on_moving_support ht hp hK X Y m c R cx sm sc inverse nz sr off angular
  have vpos : 0 ≤ V := by dsimp only [V]; positivity
  have qpos : 0 ≤ Q := by dsimp only [Q]; positivity
  have hpos : 0 ≤ H := by dsimp only [H]; positivity
  have rp : 0 ≤ r' := by dsimp only [r']; positivity
  apply longitudinalProfile_carleman_from_remainder ht hp hK X Y m c R P t l j w hw
    positive hA rp hs hpos hd cx cy sm sc inverse nz sr off sp pa rate
  · intro i x hx
    let a := ((derivativePartitions l).get i).1
    have first : a.Sublist l := (subwords_of_derivative_partition (List.get_mem (derivativePartitions l) i)).1
    have gate := lower (t:ℝ) t.property (Y (t,x)) hx
    rw [inverse (t:ℝ) t.property x] at gate
    exact inverse_symbol_word_of_sound_and_normal ht hA hr hc hm hδ c m a sc sm (t,x) ⟨t.property,mem_univ x⟩
      gate (fun v h => (coeff x hx v (h.trans first)).1) (fun v h => (coeff x hx v (h.trans first)).2)
  · intro i
    exact input _ (subwords_of_derivative_partition (List.get_mem (derivativePartitions l) i)).2

end ChaplyginBlowup.Acoustic
