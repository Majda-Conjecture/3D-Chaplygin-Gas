import ChaplyginBlowup.SeedPreparedNormalAllTime
import ChaplyginBlowup.SeedPhaseProjectionAllTime
import ChaplyginBlowup.SeedPreparedSoundAllTime

/-! Physical multipliers of the longitudinal acoustic primitive. Both
m/|m|² and m/(c |m|²) are formed from the selected history. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.longitudinal_multiplier_time_grades (n : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
        {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      let T := τ/μ
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
      let v (z : SpaceTime) := (‖m z‖^2)⁻¹ • m z
      let h (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
      let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
      let e (j : ℕ) : ℕ := if j = 0 then 0 else 1
      ContDiffOn ℝ ∞ v S ∧ ContDiffOn ℝ ∞ h S ∧ ∀ (t : Icc (0:ℝ) T) j, j ≤ n →
        SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) v (t,x)) (H*μ^(e j)) D ∧
        SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) h (t,x)) (H*μ^(e j)) D := by
  obtain ⟨C₀,R₀,h₀,hr₀,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades n
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨Cc,Rc,hc,hrc,sound⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades n
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let dot := innerSL ℝ (E := Space)
  let scale := lsmul ℝ ℝ (E := Space)
  let A₀ := (2:ℝ)^n*‖dot‖*C₀^2
  have ha₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  obtain ⟨Ci,Ri,hci,hri,invert⟩ := exists_positive_reciprocal_time_grades n ha₀
    (show 0 < 2*R₀ by positivity) hP
  let M₀ := max Ci C₀
  let D₀ := max Ri R₀
  let H₁ := (2:ℝ)^n*‖scale‖*M₀^2
  let M₁ := max Cc H₁
  let D₁ := max Rc (2*D₀)
  let H₂ := (2:ℝ)^n*‖scale‖*M₁^2
  let H := 1+H₁+H₂
  have m₀ : 0 < M₀ := hci.trans_le (le_max_left _ _)
  have d₀ : 0 < D₀ := hri.trans_le (le_max_left _ _)
  have h₁ : 0 ≤ H₁ := by dsimp only [H₁]; positivity
  have m₁ : 0 < M₁ := hc.trans_le (le_max_left _ _)
  have d₁ : 0 < D₁ := hrc.trans_le (le_max_left _ _)
  have h₂ : 0 ≤ H₂ := by dsimp only [H₂]; positivity
  refine ⟨H,2*D₁,by dsimp only [H]; positivity,by positivity,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K hist T S c v h d e
  have gm := normal hτ hμ hu hist
  obtain ⟨_,sci,gc⟩ := sound hτ hμ hu hist
  obtain ⟨_,_,_,_,_,_,_,_,sm,_,_,_,_,_,_,_,_,_,_,_,_,range,_⟩ := hist
  let s (z : SpaceTime) := dot (m z) (m z)
  have rep (z : SpaceTime) : s z = ‖m z‖^2 := by simp only [s,dot,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  have sr (z) (hz : z ∈ S) : s z ∈ Icc P⁻¹ P := by rw [rep]; exact range z hz
  have ss : ContDiffOn ℝ ∞ s S := (dot.contDiff.comp_contDiffOn sm).clm_apply sm
  have si := ss.inv (fun z hz => ((inv_pos.mpr (zero_lt_one.trans_le hP)).trans_le (sr z hz).1).ne')
  have normEq : v = fun z => scale (s z)⁻¹ (m z) := funext fun z => by
    change (‖m z‖^2)⁻¹ • m z = (s z)⁻¹ • m z
    rw [rep]
  have sv : ContDiffOn ℝ ∞ v S := normEq.symm ▸ ((scale.contDiff.comp_contDiffOn si).clm_apply sm)
  have geoEq : h = fun z => scale (c z)⁻¹ (v z) := by
    funext z
    change (c z*‖m z‖^2)⁻¹ • m z = (c z)⁻¹ • ((‖m z‖^2)⁻¹ • m z)
    rw [mul_inv_rev,smul_smul,mul_comm]
  rw [geoEq]
  refine ⟨sv,(scale.contDiff.comp_contDiffOn sci).clm_apply sv,?_⟩
  intro t j jn
  have hT : 0 < T := div_pos hτ hμ
  have grad := gm t
  have sq := coefficient_product_time_grades dot hT h₀.le hr₀.le hμ.le hu n t m m sm sm grad grad
  have inv := invert hT hμ.le hu s ss sr t sq
  have gv (i : ℕ) (hi : i ≤ n) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d i) v (t,x)) (H₁*μ^(e i)) (2*D₀) := by
    rw [normEq]
    exact coefficient_product_time_grades scale hT m₀.le d₀.le hμ.le hu n t _ m si sm
      (fun k hk => spatialGevreySup_mono (mul_nonneg hci.le (pow_nonneg hμ.le _)) hri.le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hμ.le _)) (le_max_left _ _) (inv k hk))
      (fun k hk => spatialGevreySup_mono (mul_nonneg h₀.le (pow_nonneg hμ.le _)) hr₀.le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hμ.le _)) (le_max_right _ _) (grad k hk)) i hi
  have hμ₂ : μ^2 ≤ μ := by nlinarith only [mul_nonneg hμ.le (sub_nonneg.mpr hu)]
  have gh := coefficient_product_time_grades scale hT m₁.le d₁.le hμ.le hu n t (fun z => (c z)⁻¹) v sci sv
    (fun k hk => spatialGevreySup_mono (mul_nonneg hc.le (pow_nonneg (sq_nonneg μ) _)) hrc.le
      (mul_le_mul (le_max_left Cc H₁) (pow_le_pow_left₀ (sq_nonneg μ) hμ₂ _) (pow_nonneg (sq_nonneg μ) _) m₁.le)
      (le_max_left _ _) ((gc t).2 k hk).2)
    (fun k hk => spatialGevreySup_mono (mul_nonneg h₁ (pow_nonneg hμ.le _)) (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hμ.le _)) (le_max_right _ _) (gv k hk)) j jn
  exact ⟨spatialGevreySup_mono (mul_nonneg h₁ (pow_nonneg hμ.le _)) (by positivity)
    (mul_le_mul_of_nonneg_right (by dsimp only [H]; linarith only [h₂]) (pow_nonneg hμ.le _))
    ((le_max_right Rc (2*D₀)).trans (by linarith only [d₁.le] : D₁ ≤ 2*D₁)) (gv j jn),
    spatialGevreySup_mono (mul_nonneg h₂ (pow_nonneg hμ.le _)) (by positivity)
      (mul_le_mul_of_nonneg_right (by dsimp only [H]; linarith only [h₁]) (pow_nonneg hμ.le _)) le_rfl gh⟩

end ChaplyginBlowup.Seed
