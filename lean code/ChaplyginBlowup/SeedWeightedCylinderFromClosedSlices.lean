import ChaplyginBlowup.SeedResidualFullTensorFromSlices
import ChaplyginBlowup.SeedIteratedScaledTimeOnClosedSlices
import ChaplyginBlowup.SeedClosedProfileSliceSupport
import ChaplyginBlowup.SeedWeightedProfileJets
import ChaplyginBlowup.PhaseGraphSpatialWeightTime

/-! Control the original radial weight on each iterate of the scaled
physical time derivative. The exponent is fixed before the Mach number,
radius, and frequency. The time-slice cone gives a common spatial ball. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Angle Acoustic DerivativeWeight

theorem weighted_cylinder_of_closed_slices (levels q : ℕ) {H Rc : ℝ} (hH : 0 ≤ H) (hRc : 0 ≤ Rc) :
    ∃ k : ℕ, ∀ X ≥ (2:ℝ), ∀ {T freq aw R L : ℝ}, 0 < T → 1 ≤ freq →
    aw/2 ∈ Icc (0:ℝ) 1 → 1 ≤ R → L < R → ∀ (φ : SpaceTime → ℝ) (F : SoundProfile),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))
    let phaseRate (z : SpaceTime) := fderivWithin ℝ φ S z (1,0)
    let Fw (y : SpaceTime × ℝ) := conjugatingWeight aw R y.1.2 • F y
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) period) →
    (∀ t ∈ I, ∀ x ∉ Metric.closedBall (0:Space) L, ∀ θ, F ((t,x),θ) = 0) →
    (∀ (t : I) h, h ≤ levels → SpatialGevreySup
      (fun x => orderedDerivativeWithin S (List.replicate h ((1,0):SpaceTime)) phaseRate (t,x)) H Rc) →
    ClosedProfileSliceBounds T (X^q) levels F →
    ∀ (i : Fin (levels+1)) (t : I) (n : ℕ),
      let G := ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[i.val]) Fw
      eLpNorm (iteratedFDeriv ℝ n (fun y : Space × ℝ => G ((t,y.1),y.2))) 2 ν ≤
        ENNReal.ofReal (X^k*weight n 0 (X^k)) := by
  obtain ⟨d,iterate⟩ := iterated_scaled_time_on_closed_slices levels 0 q hH hRc
  have poly := HasSeedScalePowerBound.coordinate.pow d
  obtain ⟨k,gate⟩ := ((HasSeedScalePowerBound.const (6*Real.sqrt period)).mul poly).max
    ((HasSeedScalePowerBound.const 4).max ((HasSeedScalePowerBound.const 4).mul poly))
  refine ⟨k,?_⟩
  intro X hx T freq aw R L ht hf ha hr cover φ F I S Ω ν phaseRate Fw sφ reg per off coeff grades i t n G
  let D := X^d
  let Z := X^k
  let op : SoundProfile → SoundProfile := phaseScaledTimeOperatorWithin S freq⁻¹ φ
  let U := (op^[i.val]) F
  let slice (y : Space × ℝ) := U ((t,y.1),y.2)
  have x₀ := zero_le_two.trans hx
  have d₀ : 0 ≤ D := pow_nonneg x₀ _
  have z₀ : 0 ≤ Z := pow_nonneg x₀ _
  have rpos := zero_lt_one.trans_le hr
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have leLevel : i.val ≤ levels := Nat.le_of_lt_succ i.isLt
  have bounds := iterate X hx ht (inv_nonneg.mpr (zero_le_one.trans hf)) (inv_le_one_of_one_le₀ hf)
    φ F sφ reg (fun t h hh => coeff t h (by omega)) (by simpa only [Nat.zero_add] using grades) i.val leLevel
  have ugrade : ClosedProfileSliceBounds T D 0 U := bounds.2
  have deps := phaseScaledTimeOperatorWithin_iterate_properties (I := I) Metric.isClosed_closedBall
    (r := freq⁻¹) (p := period) i.val unique sφ reg per off
  have supp := closedProfile_word_slice_support ht Metric.isClosed_closedBall (U := U) t [] bounds.1 deps.2.2
  have sm : ContDiff ℝ ∞ slice := supp.1
  have hs : tsupport slice ⊆ Metric.closedBall (0:Space) L ×ˢ (univ : Set ℝ) := supp.2
  have raw (n : ℕ) : eLpNorm (iteratedFDeriv ℝ n slice) 2 ν ≤
      ENNReal.ofReal ((Real.sqrt period*D)*weight n 0 (4*D)) := by
    have bnd := full_cylinder_tensor_of_spatial_slices (A := D) (R := D) ht d₀ d₀ U t 0 n bounds.1
      (ugrade t 0 le_rfl)
    simpa only [slice,List.replicate_zero,orderedDerivativeWithin,weight,zero_mul,Real.exp_zero,mul_one] using bnd.2
  have commute : (fun y : Space × ℝ => G ((t,y.1),y.2)) = fun y => conjugatingWeight aw R y.1 • slice y := by
    funext y
    exact phaseScaledTimeOperatorWithin_iterate_smul_spatial unique freq⁻¹ sφ
      (conjugatingWeight_contDiff aw R) reg i.val (show (((t:ℝ),y.1),y.2) ∈ Ω from
        ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩)
  rw [commute]
  have weighted := eLpNorm_iteratedFDeriv_weightedProfile_le ha rpos cover (mul_nonneg (by norm_num) d₀)
    (mul_nonneg (Real.sqrt_nonneg _) d₀) ν (by norm_num : (1:ℝ≥0∞) ≤ 2) sm hs raw n
  refine weighted.trans (ENNReal.ofReal_le_ofReal ?_)
  have cap := (le_abs_self _).trans (gate X hx)
  change max ((6*Real.sqrt period)*D) (max 4 (4*D)) ≤ Z at cap
  obtain ⟨amp,radius⟩ := max_le_iff.mp cap
  have radius' : max (4/R) (4*D) ≤ Z := by
    obtain ⟨const4,poly4⟩ := max_le_iff.mp radius
    exact max_le ((div_le_self (by norm_num : (0:ℝ) ≤ 4) hr).trans const4) poly4
  have rw₀ : 0 ≤ max (4/R) (4*D) := (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) d₀).trans (le_max_right _ _)
  have Dn : 0 ≤ weight n 0 (max (4/R) (4*D)) := by
    simp only [weight,zero_mul,Real.exp_zero,mul_one]
    exact mul_nonneg (pow_nonneg rw₀ _) (sq_nonneg _)
  have up : weight n 0 (max (4/R) (4*D)) ≤ weight n 0 Z := by
    simp only [weight,zero_mul,Real.exp_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rw₀ radius' n) (sq_nonneg _)
  exact mul_le_mul ((mul_assoc 6 (Real.sqrt period) D).symm.le.trans amp) up Dn z₀

end ChaplyginBlowup.Seed
