import ChaplyginBlowup.SeedClosedResidualTailCoordinates
import ChaplyginBlowup.SeedNormalizedClosedResidualMixed
import ChaplyginBlowup.SeedQuadraticResidualOnPhysicalScale
import ChaplyginBlowup.SeedLinearResidualOnPhysicalScale

/-! On the very same prepared history the true normalized residual has
closed-time, fixed-angle spatial Gevrey estimates. Its coefficients are
formed from the actual background, phase and finite profiles. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 1800000 in
theorem PreparedFiniteSeedHistory.normalized_residual_mixed (b q N : ℕ) (hN : 1 ≤ N)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let D := X^p
    (∀ h ∈ Finset.Icc 1 N, CompletedProfileMixedGrades T X μ (b+1) q (V h)) →
    ∀ {freq : ℝ}, 1 ≤ freq → ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j θ,
    SpatialGevreyL2 (profileTimeAngleSlice T (normalizedProfileRemainderWithin S N freq⁻¹ W φ V) t i j θ)
      ((D*(D^j*(j.factorial:ℝ)^2))*μ) D := by
  obtain ⟨l,linear⟩ := PreparedFiniteSeedHistory.linear_residual_on_physical_scale b q
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨v,quadratic⟩ := PreparedFiniteSeedHistory.quadratic_residual_on_physical_scale N b q
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  let I := Finset.Icc N (2*N)
  let J := Finset.Icc 1 N
  let c := (I.card:ℝ)*((J.card:ℝ)+1)
  let u := max l v
  have poly := HasSeedScalePowerBound.coordinate.pow u
  obtain ⟨p,cost⟩ := poly.max ((HasSeedScalePowerBound.const c).mul poly)
  refine ⟨p,?_⟩
  intro X hx τ μ hτ hμ unit w φ m a P₂ V K hist T S W D grades freq hf t i hi j θ
  have ht : 0 < T := div_pos hτ hμ
  have hx₁ := one_le_two.trans hx
  have hx₀ := zero_le_one.trans hx₁
  let E := X^u
  let A₀ := (E*(E^j*(j.factorial:ℝ)^2))*μ
  let B₀ := ((J.card:ℝ)+1)*A₀
  have e₀ : 0 ≤ E := pow_nonneg hx₀ _
  have a₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have b₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have total := (le_abs_self _).trans (cost X hx)
  change max E (c*E) ≤ D at total
  obtain ⟨radius,scalar⟩ := max_le_iff.mp total
  let Ω := S ×ˢ (univ : Set ℝ)
  let d := List.replicate i ((1,0):SpaceTime)
  let α := List.replicate j ((0,1):SpaceTime × ℝ)
  have boundsLinear := linear X hx hτ hμ unit hist
  have boundsQuad := quadratic X hx hτ hμ unit hist
    (fun n hn t i hi j l => grades n hn t i (hi.trans (Nat.le_succ b)) j l)
  obtain ⟨_,_,_,_,_,_,sw,sφ,_,_,_,_,normal,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,_⟩ := hist
  have sv (n : ℕ) (hn : n ∈ J) : ContDiffOn ℝ ∞ (V n) Ω := (reg n hn).1
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have grow (g : ℕ) (hg : g ≤ u) : (X^g)*((X^g)^j*(j.factorial:ℝ)^2) ≤ E*(E^j*(j.factorial:ℝ)^2) := by
    have up : X^g ≤ E := pow_le_pow_right₀ hx₁ hg
    exact mul_le_mul up (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hx₀ g) up j) (sq_nonneg _))
      (mul_nonneg (pow_nonneg (pow_nonneg hx₀ _) _) (sq_nonneg _)) e₀
  let U (n : ℕ) := residualLinearProfileWithin S W (V n)
  have grade_nonneg (g : ℕ) : 0 ≤ (X^g)*((X^g)^j*(j.factorial:ℝ)^2) :=
    mul_nonneg (pow_nonneg hx₀ g) (mul_nonneg (pow_nonneg (pow_nonneg hx₀ g) j) (sq_nonneg _))
  have sL (n : ℕ) (hn : n ∈ J) : ContDiffOn ℝ ∞ (U n) Ω := by
    have first : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S := fun _ h => h.1
    have dz := (sw.fderivWithin unique (m := ∞) (by simp)).comp contDiff_fst.contDiffOn first
    let F (y : SpaceTime × ℝ) := (fderivWithin ℝ (V n) Ω y).comp (inl ℝ SpaceTime ℝ)
    have sf : ContDiffOn ℝ ∞ F Ω :=
      ((sv n hn).fderivWithin (unique.prod uniqueDiffOn_univ) (m := ∞) (by simp)).clm_comp contDiffOn_const
    exact ((sf.clm_apply contDiffOn_const).add (soundSpace_contDiffOn (sw.comp contDiff_fst.contDiffOn first) sf)).add
      (soundSpace_contDiffOn (sv n hn) dz)
  have coef (k : ℕ) (hk : k ∈ I) : SpatialGevreyL2
      (profileTimeAngleSlice T (soundProfileCoefficientWithin S N k W φ V) t i j θ) B₀ E := by
    obtain ⟨nk,kn⟩ := Finset.mem_Icc.mp hk
    let terms := J.filter (fun n => n=k)
    let L (y : SpaceTime × ℝ) := ∑ n ∈ terms, U n y
    let G := residualTailQuadraticWithin S N k m V
    obtain ⟨sg,quad⟩ := boundsQuad k kn t i hi j θ
    have quadBound : SpatialGevreyL2 (profileTimeAngleSlice T G t i j θ) A₀ E :=
      spatialGevreyL2_mono (mul_nonneg (grade_nonneg v) (sq_nonneg μ)) (pow_nonneg hx₀ v)
        (mul_le_mul (grow v (le_max_right _ _))
        (by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left unit hμ.le)
        (sq_nonneg μ) (grade_nonneg u)) (pow_le_pow_right₀ hx₁ (le_max_right _ _)) quad
    have regL (n : ℕ) (hn : n ∈ terms) := sL n (Finset.mem_filter.mp hn).1
    have individual (n : ℕ) (hn : n ∈ terms) : SpatialGevreyL2 (profileTimeAngleSlice T (U n) t i j θ) A₀ E := by
      have h := (Finset.mem_filter.mp hn).1
      exact spatialGevreyL2_mono (mul_nonneg (grade_nonneg l) hμ.le) (pow_nonneg hx₀ l)
        (mul_le_mul_of_nonneg_right (grow l (le_max_left _ _)) hμ.le)
        (pow_le_pow_right₀ hx₁ (le_max_left _ _)) (boundsLinear n h (grades n h) t i hi j θ)
    have summed := profileTimeAngleSlice_finset_sum ht terms U (fun _ => A₀) t i j θ regL individual
    have both := (closed_profile_mixed_add_sub ht t d α θ L G (ContDiffOn.sum regL) sg summed quadBound).1
    have expansion : EqOn (soundProfileCoefficientWithin S N k W φ V) (fun y => L y+G y) Ω := by
      intro y hy
      exact (residual_tail_coordinate_expansion hN nk W φ m V (sφ.differentiableOn (by simp))
        (fun z hz => (normal z hz).1) (fun n hn => (sv n hn).differentiableOn (by simp)) y hy).trans (add_assoc _ _ _)
    rw [profileTimeAngleSlice_congr t i j θ expansion]
    have number : (terms.card:ℝ) ≤ (J.card:ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ J)
    have amount : (∑ _n ∈ terms, A₀)+A₀ ≤ B₀ := by
      simp only [Finset.sum_const,nsmul_eq_mul,B₀,add_mul,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right number a₀) le_rfl
    exact spatialGevreyL2_mono (add_nonneg (Finset.sum_nonneg fun _ _ => a₀) a₀) e₀ amount le_rfl both
  have sum := normalized_closed_residual_mixed ht (inv_nonneg.mpr (zero_le_one.trans hf))
    (inv_le_one_of_one_le₀ hf) e₀ N W φ V t i j θ (fun _ => B₀) sw sφ sv (fun k hk => ⟨b₀,coef k hk⟩)
  have count : (∑ _k ∈ I, B₀) = (c*E)*(E^j*(j.factorial:ℝ)^2)*μ := by
    simp only [Finset.sum_const,nsmul_eq_mul,B₀,A₀,c]; ring
  apply spatialGevreyL2_mono (Finset.sum_nonneg fun _ _ => b₀) e₀ _ radius sum
  rw [count]
  exact mul_le_mul_of_nonneg_right (mul_le_mul scalar (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e₀ radius j)
    (sq_nonneg _)) (mul_nonneg (pow_nonneg e₀ _) (sq_nonneg _)) (pow_nonneg hx₀ _)) hμ.le

end ChaplyginBlowup.Seed
