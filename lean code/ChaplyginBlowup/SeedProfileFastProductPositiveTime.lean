import ChaplyginBlowup.SeedFastMeanPositiveTime
import ChaplyginBlowup.SeedFastTrilinearTime
import ChaplyginBlowup.SeedClosedTimeDifferenceGrade
import ChaplyginBlowup.SoundProfileKnownSource

/-! Both components of a positive time derivative of the actual fast
profile product. The two velocity factors gain one power between them;
the other three products already contain a sound component. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Explicit coefficient in the cubic estimate, polynomially bounded
in the supplied profile budget independently of the Mach number. -/
def fastProfileTimeBudget (n : ℕ) (H : ℝ) : ℝ :=
  let J := innerSL ℝ (E := Space)
  let L := lsmul ℝ ℝ (E := Space)
  let L₀ := lsmul ℝ ℝ (E := ℝ)
  let B := max H ((2:ℝ)^n*‖J‖*H^2)
  let A := (2:ℝ)^n*‖L‖*B^2
  let Q (a b : ℝ) := (2:ℝ)^n*(a*((2:ℝ)^n*(b*H*H))*H)
  A+Q ‖L.flip‖ ‖L.flip‖+Q ‖L₀‖ ‖J‖+Q ‖J‖ ‖L.flip‖

theorem profileFastProduct_positive_time (n : ℕ) (hn : 0 < n) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ fastProfileTimeBudget n H ∧ ∀ {T R μ : ℝ}, 0 < T → 0 ≤ R → 0 ≤ μ → μ ≤ 1 →
      ∀ (t : Icc (0:ℝ) T) (m : SpaceTime → Space) (u w : SpaceTime → SoundState),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
      let e (k : ℕ) := if k = 0 then 0 else 1
      let f (z : SpaceTime) := profileFastProduct (m z) (u z) (w z)
      ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ w S →
      (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) m (t,x)) (H*μ^(e k)) R ∧
        SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (fun z => (u z).fst) (t,x)) (H*μ^(1+e k)) R ∧
        SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) (fun z => (u z).snd) (t,x)) (H*μ^2) R ∧
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => (w z).fst) (t,x)) (H*μ^(1+e k)) R ∧
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) (fun z => (w z).snd) (t,x)) (H*μ^2) R) →
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => (f z).fst) (t,x)) (fastProfileTimeBudget n H*μ^3) (2*(2*R)) ∧
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) (fun z => (f z).snd) (t,x)) (fastProfileTimeBudget n H*μ^3) (2*(2*R)) := by
  let J := innerSL ℝ (E := Space)
  let L := lsmul ℝ ℝ (E := Space)
  let L₀ := lsmul ℝ ℝ (E := ℝ)
  let B := max H ((2:ℝ)^n*‖J‖*H^2)
  let A := (2:ℝ)^n*‖L‖*B^2
  let Q (a b : ℝ) := (2:ℝ)^n*(a*((2:ℝ)^n*(b*H*H))*H)
  let C := A+Q ‖L.flip‖ ‖L.flip‖+Q ‖L₀‖ ‖J‖+Q ‖J‖ ‖L.flip‖
  have hQ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ Q a b := by dsimp only [Q]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have h₁ := hQ (norm_nonneg L.flip) (norm_nonneg L.flip)
  have h₂ := hQ (norm_nonneg L₀) (norm_nonneg J)
  have h₃ := hQ (norm_nonneg J) (norm_nonneg L.flip)
  refine ⟨by change 0 ≤ C; dsimp only [C]; linarith,?_⟩
  intro T R μ hT hR hμ hμ₁ t m u w S d e f hm hu hw g
  have gm (k) (hk : k ≤ n) := (g k hk).1
  have gu (k) (hk : k ≤ n) := (g k hk).2.1
  have gs (k) (hk : k ≤ n) := (g k hk).2.2.1
  have gw (k) (hk : k ≤ n) := (g k hk).2.2.2.1
  have gz (k) (hk : k ≤ n) := (g k hk).2.2.2.2
  have gm₀ (k) (hk : k ≤ n) := spatialGevreySup_mono (by positivity) hR
    (mul_le_of_le_one_right hH (pow_le_one₀ hμ hμ₁ : μ^(e k) ≤ 1)) le_rfl (gm k hk)
  have first (k) : H*μ^(1+e k) ≤ H*μ :=
    mul_le_mul_of_nonneg_left (by simpa only [pow_one] using pow_le_pow_of_le_one hμ hμ₁ (Nat.le_add_right 1 (e k))) hH
  have gu₀ (k) (hk : k ≤ n) := spatialGevreySup_mono (by positivity) hR (first k) le_rfl (gu k hk)
  have gw₀ (k) (hk : k ≤ n) := spatialGevreyL2_mono (by positivity) hR (first k) le_rfl (gw k hk)
  let α (z : SpaceTime) := J (m z) (u z).fst
  let v (z : SpaceTime) := L.flip (m z) (u z).snd
  have ha : ContDiffOn ℝ ∞ α S := (J.contDiff.comp_contDiffOn hm).clm_apply hu.fst
  have hv : ContDiffOn ℝ ∞ v S := (L.flip.contDiff.comp_contDiffOn hm).clm_apply hu.snd
  have a := fastMeanVelocity_positive_time hT hR hH hμ hμ₁ n hn t m (fun z => (u z).fst)
    (fun z => (w z).fst) hm hu.fst hw.fst gm gu gw
  have b := trilinear_time_uniform_grade L.flip L.flip hT hR hH (mul_nonneg hH (sq_nonneg μ))
    (mul_nonneg hH (sq_nonneg μ)) n t m (fun z => (u z).snd) (fun z => (w z).snd) hm hu.snd hw.snd gm₀ gs gz
  have c := trilinear_time_uniform_grade J L₀ hT hR hH (mul_nonneg hH hμ)
    (mul_nonneg hH (sq_nonneg μ)) n t m (fun z => (u z).fst) (fun z => (w z).snd) hm hu.fst hw.snd gm₀ gu₀ gz
  have e₀ := trilinear_time_uniform_grade L.flip J hT hR hH (mul_nonneg hH (sq_nonneg μ))
    (mul_nonneg hH hμ) n t m (fun z => (u z).snd) (fun z => (w z).fst) hm hu.snd hw.fst gm₀ gs gw₀
  have vform (z) : (f z).fst = α z • (w z).fst - (w z).snd • v z := by
    change _ - (u z).snd • ((w z).snd • m z) = _ - (w z).snd • ((u z).snd • m z)
    rw [smul_comm (u z).snd (w z).snd]
    rfl
  have sform (z) : (f z).snd = α z • (w z).snd - ⟪v z,(w z).fst⟫_ℝ := by
    change _ - (u z).snd * ⟪m z,(w z).fst⟫_ℝ = _ - ⟪(u z).snd • m z,(w z).fst⟫_ℝ
    rw [real_inner_smul_left]
    rfl
  simp_rw [vform,sform]
  have rate {i j x y : ℝ} : (2:ℝ)^n*(i*((2:ℝ)^n*(j*H*(H*x)))*(H*y)) = Q i j*(x*y) := by dsimp only [Q]; ring
  have hμ₃ : 0 ≤ μ^3 := pow_nonneg hμ _
  have hμ₄ : μ^2*μ^2 ≤ μ^3 := by simpa only [← pow_add] using (pow_le_pow_of_le_one hμ hμ₁ (show 3 ≤ 2+2 by decide))
  have hR' : 0 ≤ 2*(2*R) := by positivity
  have capV : A+Q ‖L.flip‖ ‖L.flip‖ ≤ C := by dsimp only [C]; linarith
  have capS : Q ‖L₀‖ ‖J‖+Q ‖J‖ ‖L.flip‖ ≤ C := by dsimp only [C]; linarith
  constructor
  · have h := closedWord_sub_spatial_grade hT t (d n) _ _ (ha.smul hw.fst) (hw.snd.smul hv) a b
    refine spatialGevreyL2_mono (by positivity) hR' ?_ le_rfl h
    change A*μ^3+_ ≤ C*μ^3
    rw [rate]
    calc
      _ ≤ A*μ^3+Q ‖L.flip‖ ‖L.flip‖*μ^3 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hμ₄ h₁)
      _ = (A+Q ‖L.flip‖ ‖L.flip‖)*μ^3 := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right capV hμ₃
  · have h := closedWord_sub_spatial_grade hT t (d n) _ _ (ha.smul hw.snd) (hv.inner ℝ hw.fst) c e₀
    refine spatialGevreyL2_mono (by positivity) hR' ?_ le_rfl h
    rw [show H*μ = H*(μ^1) by rw [pow_one],rate,rate,pow_one,
      show μ*μ^2 = μ^3 by ring,show μ^2*μ = μ^3 by ring,← add_mul]
    exact mul_le_mul_of_nonneg_right capS hμ₃

end ChaplyginBlowup.Seed
