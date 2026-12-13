import ChaplyginBlowup.SeedResidualTailLinearMixed
import ChaplyginBlowup.SeedPeriodicForceScale

/-! A uniform exponent for the linear coefficient at the last retained
order. Taking a time derivative of that coefficient uses the profile
estimate one time order higher on the same selected history. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1500000 in
theorem PreparedFiniteSeedHistory.linear_residual_on_physical_scale (b q : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let D := X^p
    ∀ n ∈ Finset.Icc 1 N, CompletedProfileMixedGrades T X μ (b+1) q (V n) →
    ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j θ, SpatialGevreyL2
      (profileTimeAngleSlice T (residualLinearProfileWithin S W (V n)) t i j θ)
      ((D*(D^j*(j.factorial:ℝ)^2))*μ) D := by
  obtain ⟨H,E,hH,hE,background⟩ := PreparedFiniteSeedHistory.residual_background_columns b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let c := ‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖
  let g (h : Fin 3) := profileFastProductAtNormal (axis h)
  let d (x : ℝ) := 4*(4*x^q)
  let a (x : ℝ) := c*x^q
  let a' (x : ℝ) := d x*a x
  let L (i : ℕ) (h : Fin 3) (x : ℝ) := (2:ℝ)^i*(‖g h‖*H*a' x)
  let L' (i : ℕ) (h : Fin 3) (x : ℝ) := (2:ℝ)^i*(‖(g h).flip‖*H*a x)
  let cost (i : ℕ) (x : ℝ) := (a x+∑ h : Fin 3, L i h x)+∑ h : Fin 3, L' i h x
  let rad (x : ℝ) := 2*max (d x) E
  have poly := HasSeedScalePowerBound.coordinate.pow q
  have pd : HasSeedScalePowerBound d := (HasSeedScalePowerBound.const 4).mul ((HasSeedScalePowerBound.const 4).mul poly)
  have pa : HasSeedScalePowerBound a := (HasSeedScalePowerBound.const c).mul poly
  have pa' : HasSeedScalePowerBound a' := pd.mul pa
  have pl (i : ℕ) (h : Fin 3) : HasSeedScalePowerBound (L i h) :=
    (HasSeedScalePowerBound.const _).mul ((HasSeedScalePowerBound.const _).mul pa')
  have pl' (i : ℕ) (h : Fin 3) : HasSeedScalePowerBound (L' i h) :=
    (HasSeedScalePowerBound.const _).mul ((HasSeedScalePowerBound.const _).mul pa)
  have pc (i : ℕ) : HasSeedScalePowerBound (cost i) := (pa.add
    (HasSeedScalePowerBound.finset_sum Finset.univ _ (fun h _ => pl i h))).add
      (HasSeedScalePowerBound.finset_sum Finset.univ _ (fun h _ => pl' i h))
  have pr : HasSeedScalePowerBound rad := (HasSeedScalePowerBound.const 2).mul (pd.max (HasSeedScalePowerBound.const E))
  have per (i : ℕ) := ((pc i).max pd).max pr
  choose exponent bound using per
  let p := (Finset.range (b+1)).sup exponent
  refine ⟨p,?_⟩
  intro X hx τ μ hτ hμ unit N w φ m amp P₂ V K hist T S W D n hn grades t i hi j θ
  have hx₁ := one_le_two.trans hx
  have hx₀ := zero_le_one.trans hx₁
  have paid := (le_abs_self _).trans ((bound i X hx).trans (pow_le_pow_right₀ hx₁
    (Finset.le_sup (f := exponent) (Finset.mem_range.mpr (by omega : i < b+1)))))
  change max (max (cost i X) (d X)) (rad X) ≤ D at paid
  obtain ⟨caps,radius⟩ := max_le_iff.mp paid
  obtain ⟨money,angle⟩ := max_le_iff.mp caps
  have pos : 0 ≤ d X := by dsimp only [d]; positivity
  have c₀ : 0 ≤ c := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have a₀ : 0 ≤ a X := mul_nonneg c₀ (pow_nonneg hx₀ _)
  have a'₀ : 0 ≤ a' X := mul_nonneg pos a₀
  have factor₀ : 0 ≤ μ*(d X^j*(j.factorial:ℝ)^2) := by positivity
  let U := μ*(d X^j*(j.factorial:ℝ)^2)
  let raw := c*(μ*X^q*(4*X^q)^j*(j.factorial:ℝ)^2)
  have r₀ : 0 ≤ raw := by dsimp only [raw]; positivity
  have smaller : 4*X^q ≤ d X := by dsimp only [d]; linarith only [pow_nonneg hx₀ q]
  have raw_bound : raw ≤ a X*U := calc
    _ = (a X*μ)*((4*X^q)^j*(j.factorial:ℝ)^2) := by dsimp only [raw,a]; ring
    _ ≤ (a X*μ)*(d X^j*(j.factorial:ℝ)^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) smaller j) (sq_nonneg _)) (mul_nonneg a₀ hμ.le)
    _ = _ := by ring
  have raw_deriv : ((d X*a X)*μ)*(d X^j*(j.factorial:ℝ)^2) = a' X*U := by
    dsimp only [a',U]; ring
  obtain ⟨sc,coeff⟩ := background hτ hμ unit hist
  obtain ⟨_,_,_,_,_,_,sw,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,_⟩ := hist
  have actual := residual_tail_linear_mixed (div_pos hτ hμ) hx₀ hμ.le unit hH.le hE.le
    W (V n) t i j (show i+1 ≤ b+1 by omega) θ sw (reg n hn).1 grades sc (fun k hk => coeff t k (hk.trans hi))
  change SpatialGevreyL2 _
    ((raw+∑ h : Fin 3, (2:ℝ)^i*(‖g h‖*H*(((d X*a X)*μ)*(d X^j*(j.factorial:ℝ)^2))))+
      ∑ h : Fin 3, (2:ℝ)^i*(‖(g h).flip‖*H*raw)) (rad X) at actual
  rw [raw_deriv] at actual
  have est : (raw+(∑ h : Fin 3, (2:ℝ)^i*(‖g h‖*H*(a' X*U))))+
      ∑ h : Fin 3, (2:ℝ)^i*(‖(g h).flip‖*H*raw) ≤ cost i X*U := by
    dsimp only [cost]
    rw [add_mul,add_mul,Finset.sum_mul,Finset.sum_mul]
    refine add_le_add (add_le_add raw_bound (Finset.sum_le_sum fun h _ => ?_))
      (Finset.sum_le_sum fun h _ => ?_)
    · dsimp only [L]; exact le_of_eq (by ring)
    · calc
        _ ≤ (2:ℝ)^i*(‖(g h).flip‖*H*(a X*U)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left raw_bound (mul_nonneg (g h).flip.opNorm_nonneg hH.le))
          (pow_nonneg zero_le_two _)
        _ = _ := by dsimp only [L']; ring
  have done : cost i X*U ≤ (D*(D^j*(j.factorial:ℝ)^2))*μ := calc
    _ ≤ D*U := mul_le_mul_of_nonneg_right money factor₀
    _ = (D*(d X^j*(j.factorial:ℝ)^2))*μ := by dsimp only [U]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos angle j) (sq_nonneg _)) (pow_nonneg hx₀ _)) hμ.le
  have pos' : 0 ≤ rad X := by dsimp only [rad]; positivity
  apply spatialGevreyL2_mono _ pos' (est.trans done) radius actual
  have power₂ : 0 ≤ (2:ℝ)^i := pow_nonneg zero_le_two _
  exact add_nonneg (add_nonneg r₀ (Finset.sum_nonneg fun h _ =>
    mul_nonneg power₂ (mul_nonneg (mul_nonneg (g h).opNorm_nonneg hH.le) (mul_nonneg a'₀ factor₀))))
    (Finset.sum_nonneg fun h _ =>
      mul_nonneg power₂ (mul_nonneg (mul_nonneg (g h).flip.opNorm_nonneg hH.le) r₀))

end ChaplyginBlowup.Seed
