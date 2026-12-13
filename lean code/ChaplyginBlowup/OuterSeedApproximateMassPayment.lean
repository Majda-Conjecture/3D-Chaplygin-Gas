import ChaplyginBlowup.OuterSeedApproximateMassCost
import ChaplyginBlowup.OuterSharpSeedPhysicalRadius

/-! Pay the original mass-residual term of the finite seed sum and insert
it into the common-radius estimates for that same sound and velocity. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem seed_mass_geometric_tail {freq : ℝ} (hf : 2 ≤ freq) (N : ℕ) :
    ∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N) ≤ 2 := by
  have hi : freq⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hf
  have hp : 0 ≤ freq⁻¹ := (inv_pos.mpr (zero_lt_two.trans_le hf)).le
  calc
    _ ≤ ∑ k ∈ Finset.Icc N (2*N), (1/2:ℝ)^(k-N) :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hp hi _
    _ = ∑ i ∈ (Finset.Icc N (2*N)).image (fun k => k-N), (1/2:ℝ)^i := by
      apply (Finset.sum_image ?_).symm
      intro a ha b hb e
      change a-N = b-N at e
      obtain ⟨ha,_⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb,_⟩ := Finset.mem_Icc.mp hb
      omega
    _ ≤ ∑ i ∈ Finset.range (N+1), (1/2:ℝ)^i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro i hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      have := Finset.mem_Icc.mp hk
      apply Finset.mem_range.mpr
      omega
    _ ≤ 2 := sum_geometric_two_le _

set_option maxHeartbeats 5000000 in
/-- The cutoff-frequency condition pays the mass cost uniformly in the
truncation length. It suffices that each normalized scalar coefficient is
bounded by μ λ, as follows from the manuscript frequency threshold. -/
theorem PreparedFiniteSeedHistory.approximate_mass_paid_at_frequency
    {X τ μ speed A Q At Qt B R P r M Mt : ℝ} {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ}
    {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {support : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support)
    {freq d : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hτ : τ ≤ 6) (hf : max 2 (12/d) ≤ freq) (hN : 2 ≤ N) :
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let E (k : ℕ) := soundProfileCoefficientWithin S N k W φ V
    let v (z : SpaceTime) := (U z).fst
    let c (z : SpaceTime) := (U z).snd
    (∀ z ∈ O, d ≤ c z) →
    (∀ k ∈ Finset.Icc N (2*N), ∀ z ∈ O, ∀ θ : ℝ, |(E k (z,θ)).snd| ≤ μ*freq) →
    T*lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤ 1 ∧
      Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ Real.exp 1 := by
  intro T S O W U E v c low coeff
  have two := (le_max_left _ _).trans hf
  have pos := zero_lt_two.trans_le two
  have one := one_le_two.trans two
  have freqD := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hf)
  have wn (k : ℕ) := pow_nonneg (inv_nonneg.mpr pos.le) k
  have mf := mul_nonneg hμ.le pos.le
  obtain ⟨_,cost⟩ := data.approximate_mass_cost_from_coefficients pos hd low
  obtain ⟨_,_,pay⟩ := cost (fun _ => μ*freq) (fun _ _ => mf) coeff
  apply pay
  have order : (freq⁻¹)^N ≤ (freq⁻¹)^2 :=
    pow_le_pow_of_le_one (inv_nonneg.mpr pos.le) (inv_le_one_of_one_le₀ one) hN
  have sum : (∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N)*(μ*freq)) ≤ 2*(μ*freq) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (seed_mass_geometric_tail two N) mf
  have non : 0 ≤ ∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N)*(μ*freq) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (wn _) mf
  have tbound : T ≤ 6/μ := div_le_div_of_nonneg_right hτ hμ.le
  have Kbound := div_le_div_of_nonneg_right (mul_le_mul order sum non (wn 2)) hd.le
  calc
    _ ≤ (6/μ)*((freq⁻¹)^2*(2*(μ*freq))/d) :=
      mul_le_mul tbound Kbound (div_nonneg (mul_nonneg (wn _) non) hd.le) (by positivity)
    _ = 12/(freq*d) := by field_simp; ring
    _ ≤ 1 := (div_le_one (mul_pos pos hd)).mpr freqD

set_option maxHeartbeats 6500000 in
/-- Use the exact finite-sum residual, its original frequency and the same
approximate state when imposing both low-order physical weight margins. -/
theorem exists_seed_approximate_weight_radius
    {d D C Cinv κmin Aphys : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hi : 0 ≤ Cinv) (hκ : 0 < κmin) (hA : 1 ≤ Aphys) (k : ℕ) :
    ∃ Xmin : ℝ, 2 ≤ Xmin ∧ ∀ {X τ μ freq aw : ℝ}, Xmin ≤ X → 0 < τ → τ ≤ 6 → 0 < μ → μ ≤ 1 →
    max 2 (12/d) ≤ freq → |aw| ≤ (3:ℝ)/2 → ∀ {N : ℕ}, 2 ≤ N →
    ∀ {speed A Q At Qt B R P r M Mt : ℝ} {w : Flow} {φ : SpaceTime → ℝ}
      {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {support : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let v (z : SpaceTime) := (U z).fst
    let c (z : SpaceTime) := (U z).snd
    let E (j : ℕ) := soundProfileCoefficientWithin S N j W φ V
    (∀ z ∈ O, d ≤ c z) →
    (∀ j ∈ Finset.Icc N (2*N), ∀ z ∈ O, ∀ θ : ℝ, |(E j (z,θ)).snd| ≤ μ*freq) →
    (∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ Aphys*μ) →
    (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ Aphys*μ*X^k) →
    let Rwt := μ⁻¹*X^(3*k+1)
    let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient aw Rwt z.2⟫
    max (max 1 T) (2+Aphys*(1+T)) ≤ Rwt ∧ ∀ κ : ℝ, κmin ≤ κ →
      ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*
        ((cap*|aw|/2)*Real.sqrt T/Rwt) ≤ 1/4 ∧
      Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*lpNorm
        (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  obtain ⟨Xmin,x2,radius⟩ := exists_seed_radius_at_physical_mach_power hd hD hC hi hκ
    (Real.exp_pos 1).le (zero_le_one.trans hA) k
  refine ⟨Xmin,x2,?_⟩
  intro X τ μ freq aw hx ht t6 hμ hu hf haw N hN speed A Q At Qt B R P r M Mt w φ m a P₂ V support data
    T S O W U v c E lower bounds vel grad Rwt cap β
  have pick := radius hx hμ hu (div_pos ht hμ).le (div_le_div_of_nonneg_right t6 hμ.le) haw
  have mass := data.approximate_mass_paid_at_frequency hd hμ t6 hf hN lower bounds
  exact ⟨pick.1,fun κ hk => pick.2 c v κ hk vel grad (mass.1.trans hA) mass.2⟩

end ChaplyginBlowup.Seed
