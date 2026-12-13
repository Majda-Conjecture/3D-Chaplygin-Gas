import ChaplyginBlowup.SeedPreparedNormalizedResidualMixed
import ChaplyginBlowup.SeedPreparedUnweightedAnsatzSlices
import ChaplyginBlowup.SeedWeightedCylinderFromClosedSlices
import ChaplyginBlowup.SeedPhaseTimeCoefficientOnHistory
import ChaplyginBlowup.SoundProfileClosedResidual

/-! The two weighted cylinders in the selected finite seed use the same
background, profiles, phase, frequency, and radius. The state needs two
scaled time derivatives and its normalized residual needs one. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Angle DerivativeWeight

/-- The radial cylinder estimates of the selected approximate state and
its normalized residual on the same phase graph. -/
def FiniteSeedWeightedCylinders (T freq X : ℝ) (k N : ℕ) (aw R : ℝ)
    (W : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) : Prop :=
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let F (y : SpaceTime × ℝ) := (W y.1+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j y)-((0,1):SoundState)
  let E := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
  let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))
  let control (h : ℕ) (U : SoundProfile) := ∀ (i : Fin (h+1)) (t : I) (n : ℕ),
    let Uw (y : SpaceTime × ℝ) := conjugatingWeight aw R y.1.2 • U y
    let J := ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[i.val]) Uw
    eLpNorm (iteratedFDeriv ℝ n (fun y : Space × ℝ => J ((t,y.1),y.2))) 2 ν ≤
      ENNReal.ofReal (X^k*weight n 0 (X^k))
  control 2 F ∧ control 1 E

theorem PreparedFiniteSeedHistory.weighted_residual_cylinders (N q : ℕ) (hN : 2 ≤ N)
    {speed A Q At Qt B Rn P r M Mt : ℝ} (hspeed : 2 ≤ speed)
    (hB : 0 ≤ B) (hRn : 0 < Rn) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ k : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ freq aw R : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 → 1 ≤ freq →
    aw/2 ∈ Icc (0:ℝ) 1 → 2+speed*(τ/μ) < R →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    (∀ j ∈ Finset.Icc 1 N, CompletedProfileMixedGrades T X μ 2 q (V j)) →
    FiniteSeedWeightedCylinders T freq X k N aw R W φ V := by
  obtain ⟨H,D,hH,hD,phase⟩ := PreparedFiniteSeedHistory.phase_time_coefficient 2
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hRn hr hM hMt
  obtain ⟨kF,ansatz⟩ := PreparedFiniteSeedHistory.unweighted_ansatz_slices N 2 q
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := Rn) (P := P) hr hM hMt
  obtain ⟨kE,residual⟩ := PreparedFiniteSeedHistory.normalized_residual_mixed 1 q N (by omega)
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hRn hr hM hMt
  obtain ⟨pF,payF⟩ := weighted_cylinder_of_closed_slices 2 kF hH.le hD.le
  obtain ⟨pE,payE⟩ := weighted_cylinder_of_closed_slices 1 kE hH.le hD.le
  let p := max pF pE
  refine ⟨p,?_⟩
  intro X hx τ μ freq aw R hτ hμ unit hf haw cover w φ m a P₂ V K data T W grades
  unfold FiniteSeedWeightedCylinders
  intro I S F E ν control
  have ht : 0 < T := div_pos hτ hμ
  have hx₁ := one_le_two.trans hx
  have hx₀ := zero_le_one.trans hx₁
  have freq₀ := zero_lt_one.trans_le hf
  let L := 2+speed*T
  let Ω := S ×ˢ (univ : Set ℝ)
  have timeLe : T ≤ speed*T := le_mul_of_one_le_left ht.le (one_le_two.trans hspeed)
  have hR : 1 ≤ R := (show 1 ≤ L by dsimp only [L]; linarith only [ht,timeLe]).trans cover.le
  have cjets := (phase hτ hμ unit data).2
  have fgrade : ClosedProfileSliceBounds T (X^kF) 2 F := ansatz X hx hτ hμ unit hf data grades
  have raw := residual X hx hτ hμ unit data grades hf
  have egrade : ClosedProfileSliceBounds T (X^kE) 1 E := by
    intro t i hi j θ
    let C := X^kE*((X^kE)^j*(j.factorial:ℝ)^2)
    have cn : 0 ≤ C := mul_nonneg (pow_nonneg hx₀ _) (mul_nonneg (pow_nonneg (pow_nonneg hx₀ _) _) (sq_nonneg _))
    exact spatialGevreyL2_mono (mul_nonneg cn hμ.le) (pow_nonneg hx₀ _) (mul_le_of_le_one_right cn unit)
      le_rfl (raw t i hi j θ)
  obtain ⟨_,_,_,_,_,_,sw,sφ,_,_,_,far,_,_,_,_,_,_,_,_,_,_,_,ball,_,compact,reg,cancel⟩ := data
  -- The actual residual and its angle period are read before phase evaluation.
  have smoothsAndSupport :
      (ContDiffOn ℝ ∞ F Ω ∧ (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) period) ∧
        ∀ t ∈ I, ∀ x ∉ Metric.closedBall (0:Space) L, ∀ θ, F ((t,x),θ) = 0) ∧
      (ContDiffOn ℝ ∞ E Ω ∧ (∀ z ∈ S, Function.Periodic (fun θ => E (z,θ)) period) ∧
        ∀ t ∈ I, ∀ x ∉ Metric.closedBall (0:Space) L, ∀ θ, E ((t,x),θ) = 0) := by
    obtain ⟨_,se,ep,eo,_⟩ := closedSoundProfileResidual_eq_normalized ht N (p := period) compact.isClosed
      sw sφ reg cancel freq₀.ne'
    have sf : ContDiffOn ℝ ∞ F Ω := ((sw.comp contDiff_fst.contDiffOn
      (show MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω S from fun _ hy => hy.1)).add
      (ContDiffOn.sum (fun j hj => ((reg j hj).1).const_smul ((freq⁻¹)^j)))).sub contDiffOn_const
    refine ⟨⟨sf,?_,?_⟩,se,ep,?_⟩
    · intro z hz θ
      have e : (∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (z,θ+period)) =
          ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (z,θ) :=
        Finset.sum_congr rfl (fun j hj => congrArg ((freq⁻¹)^j • ·) ((reg j hj).2.1 z hz θ))
      exact congrArg (fun v : SoundState => (W z+v)-((0,1):SoundState)) e
    · intro t ht' x outside θ
      have hk : x ∉ K := fun hk => outside (ball ▸ hk)
      have large : L < ‖x‖ := lt_of_not_ge (fun h => outside (by simpa only [Metric.mem_closedBall,dist_zero_right] using h))
      have bkg : W (t,x) = (0,1) := far t ht' x ((show 2+T ≤ L from add_le_add le_rfl timeLe).trans_lt large)
      change (W (t,x)+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j ((t,x),θ))-((0,1):SoundState) = 0
      rw [bkg,Finset.sum_eq_zero (fun j hj => by rw [(reg j hj).2.2 t ht' x hk θ,smul_zero]),add_zero,sub_self]
    · exact fun t ht' x outside θ => eo t ht' x (fun hk => outside (ball ▸ hk)) θ
  obtain ⟨fprops,eprops⟩ := smoothsAndSupport
  have fromF := payF X hx ht hf haw hR cover φ F sφ fprops.1 fprops.2.1 fprops.2.2 cjets fgrade
  have fromE := payE X hx ht hf haw hR cover φ E sφ eprops.1 eprops.2.1 eprops.2.2
    (fun t h hh => cjets t h (by omega)) egrade
  have increase (e : ℕ) (he : e ≤ p) (n : ℕ) :
      ENNReal.ofReal (X^e*weight n 0 (X^e)) ≤ ENNReal.ofReal (X^p*weight n 0 (X^p)) := by
    have h := pow_le_pow_right₀ hx₁ he
    have nonneg := pow_nonneg hx₀ e
    apply ENNReal.ofReal_le_ofReal
    simp only [weight,zero_mul,Real.exp_zero,mul_one]
    exact mul_le_mul h (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nonneg h n) (sq_nonneg _))
      (mul_nonneg (pow_nonneg nonneg _) (sq_nonneg _)) (pow_nonneg hx₀ _)
  exact ⟨fun i t n => (fromF i t n).trans (increase pF (le_max_left _ _) n),
    fun i t n => (fromE i t n).trans (increase pE (le_max_right _ _) n)⟩

end ChaplyginBlowup.Seed
