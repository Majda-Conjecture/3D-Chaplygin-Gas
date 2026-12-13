import ChaplyginBlowup.PhaseGraphClosedTimeJets
import ChaplyginBlowup.SeedResidualTimeAngleSlices
import ChaplyginBlowup.SeedClosedMixedSliceSum
import ChaplyginBlowup.SeedScalarRemainderCoefficientGrades
import ChaplyginBlowup.SeedPolynomialScaleArithmetic
import ChaplyginBlowup.SeedGevreyWordBudget

/-! The phase-graph time operator acts on one physical cylinder.  A
scaled time derivative takes the next slow time derivative and one
angular derivative times the actual phase velocity. The closed-slab
identity also applies to endpoint slices. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

def ClosedProfileSliceBounds (T R : ℝ) (b : ℕ) (F : SoundProfile) : Prop :=
  ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j θ, SpatialGevreyL2
    (profileTimeAngleSlice T F t i j θ) (R*(R^j*(j.factorial:ℝ)^2)) R

set_option maxHeartbeats 1400000 in
theorem scaled_time_on_closed_slices (b q : ℕ) {H Rc : ℝ} (hh : 0 ≤ H) (hc : 0 ≤ Rc) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {T r : ℝ}, 0 < T → 0 ≤ r → r ≤ 1 →
    ∀ (φ : SpaceTime → ℝ) (F : SoundProfile),
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let c (z : SpaceTime) := fderivWithin ℝ φ S z (1,0)
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ (t : Icc (0:ℝ) T) k, k ≤ b → SpatialGevreySup
      (fun x => orderedDerivativeWithin S (List.replicate k ((1,0):SpaceTime)) c (t,x)) H Rc) →
    ClosedProfileSliceBounds T (X^q) (b+1) F →
    ClosedProfileSliceBounds T (X^p) b (phaseScaledTimeOperatorWithin S r φ F) := by
  let mul : ℝ →L[ℝ] SoundState →L[ℝ] SoundState := lsmul ℝ ℝ
  let D (x : ℝ) := x^q
  let A (x : ℝ) := D x+((2:ℝ)^b*(‖mul‖*H*(D x*(4*D x))))
  let radius (x : ℝ) := 2*max (D x) Rc
  have pd : HasSeedScalePowerBound D := HasSeedScalePowerBound.coordinate.pow q
  have pa : HasSeedScalePowerBound A := pd.add ((HasSeedScalePowerBound.const _).mul
    ((HasSeedScalePowerBound.const _).mul (pd.mul ((HasSeedScalePowerBound.const 4).mul pd))))
  have pr : HasSeedScalePowerBound radius := (HasSeedScalePowerBound.const 2).mul (pd.max (HasSeedScalePowerBound.const Rc))
  obtain ⟨p,gate⟩ := (pa.max ((HasSeedScalePowerBound.const 4).mul pd)).max pr
  refine ⟨p,?_⟩
  intro X hx T r ht hr unit φ F S Ω c sφ sf coeff grades t i hi j θ
  have hx₀ := zero_le_two.trans hx
  have dx : 0 ≤ D X := pow_nonneg hx₀ _
  have dx' : D X ≤ 4*D X := by linarith only [dx]
  have limits := (le_abs_self _).trans (gate X hx)
  change max (max (A X) (4*D X)) (radius X) ≤ X^p at limits
  obtain ⟨g,radius_bound⟩ := max_le_iff.mp limits
  obtain ⟨cost,angle⟩ := max_le_iff.mp g
  let E := max (D X) Rc
  let V := (4*D X)^j*(j.factorial:ℝ)^2
  have e₀ : 0 ≤ E := dx.trans (le_max_left _ _)
  have v₀ : 0 ≤ V := mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) dx) _) (sq_nonneg _)
  let Z (y : SpaceTime × ℝ) := fderivWithin ℝ F Ω y (((1,0):SpaceTime),(0:ℝ))
  let U (y : SpaceTime × ℝ) := fderivWithin ℝ F Ω y (0,1)
  let op := r • ContinuousLinearMap.id ℝ SoundState
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have dr := sf.fderivWithin (unique.prod uniqueDiffOn_univ) (m := ∞) (by simp)
  have sz : ContDiffOn ℝ ∞ Z Ω := dr.clm_apply contDiffOn_const
  have su : ContDiffOn ℝ ∞ U Ω := dr.clm_apply contDiffOn_const
  have sc : ContDiffOn ℝ ∞ c S := (sφ.fderivWithin unique (m := ∞) (by simp)).clm_apply contDiffOn_const
  have normOp : ‖op‖ ≤ 1 := by simpa only [op,norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_of_nonneg hr] using unit
  have slow : SpatialGevreyL2 (profileTimeAngleSlice T (op ∘ Z) t i j θ) (D X*V) (2*E) := by
    obtain ⟨smooth,eq⟩ := profileTimeAngleSlice_map ht t i j θ Z op sz
    rw [eq]
    have z : SpatialGevreyL2 (profileTimeAngleSlice T Z t i j θ) (D X*(D X^j*(j.factorial:ℝ)^2)) (D X) := by
      rw [profileTimeAngleSlice_time ht t F i j θ sf]
      exact grades t (i+1) (by omega) j θ
    apply spatialGevreyL2_mono (mul_nonneg (norm_nonneg _) (by positivity)) dx _ _ (z.postcomp smooth op)
    · exact (mul_le_of_le_one_left (by positivity) normOp).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dx dx' j) (sq_nonneg _)) dx)
    · exact (le_max_left (D X) Rc).trans (by linarith only [e₀] : E ≤ 2*E)
  let gain := (D X*(4*D X))*V
  have gn : 0 ≤ gain := by dsimp only [gain]; positivity
  have uu (k : ℕ) (hk : k ≤ i) : SpatialGevreyL2 (profileTimeAngleSlice T U t k j θ) gain E := by
    rw [profileTimeAngleSlice_angle]
    apply spatialGevreyL2_mono (by positivity) dx _ (le_max_left _ _) (grades t k (by omega) (j+1) θ)
    simpa only [gain,V,mul_assoc] using seedGevrey_succ_factor_le dx dx j
  have fast : SpatialGevreyL2 (profileTimeAngleSlice T (fun y => mul (c y.1) (U y)) t i j θ)
      ((2:ℝ)^i*(‖mul‖*H*gain)) (2*E) := by
    unfold profileTimeAngleSlice
    simpa only [one_pow,mul_one] using
      (profile_coefficient_mixed_time_grade mul ht e₀ hh gn (μ := 1) zero_le_one le_rfl 0 0 i j t θ c U sc su
        (fun k hk => by simpa only [one_pow,mul_one] using
          spatialGevreySup_mono hh hc le_rfl (le_max_right (D X) Rc) (coeff t k (hk.trans hi)))
        (fun k hk => by
          simp only [one_pow,mul_one]
          change SpatialGevreyL2 (profileTimeAngleSlice T U t k j θ) gain E
          exact uu k hk))
  have sfast := (mul.contDiff.comp_contDiffOn (sc.comp contDiff_fst.contDiffOn
    (show MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S from fun _ h => h.1))).clm_apply su
  have sum := (closed_profile_mixed_add_sub ht t (List.replicate i ((1,0):SpaceTime))
    (List.replicate j ((0,1):SpaceTime × ℝ)) θ (op ∘ Z) (fun y => mul (c y.1) (U y))
    (op.contDiff.comp_contDiffOn sz) sfast slow fast).1
  have amount : D X*V+(2:ℝ)^i*(‖mul‖*H*gain) ≤ (X^p)*((X^p)^j*(j.factorial:ℝ)^2) := calc
    _ ≤ D X*V+(2:ℝ)^b*(‖mul‖*H*gain) := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (mul_nonneg (mul_nonneg (norm_nonneg mul) hh) gn))
    _ = A X*V := by dsimp only [A,gain]; ring
    _ ≤ _ := mul_le_mul cost (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) angle j) (sq_nonneg _))
      v₀ (pow_nonneg hx₀ _)
  exact spatialGevreyL2_mono (by positivity) (mul_nonneg (by norm_num) e₀) amount radius_bound sum

end ChaplyginBlowup.Seed
