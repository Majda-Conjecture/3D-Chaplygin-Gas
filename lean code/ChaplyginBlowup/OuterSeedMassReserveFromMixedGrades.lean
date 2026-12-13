import ChaplyginBlowup.OuterSeedMassAtProfileFrequency
import ChaplyginBlowup.SeedPhysicalProfileFirstJet

/-! The first jets of the selected finite profiles bound the actual mass
residual before the Newton step. Retain the inverse frequency in the
integrated bound, so the approximate field leaves a strict reserve. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 6000000 in
theorem PreparedFiniteSeedHistory.mass_reserve_from_mixed_profiles
    {speed A Q At Qt B Rn P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt)
    (N b q : ℕ) (hN : 2 ≤ N) (hb : 1 ≤ b) :
    ∃ p : ℕ, ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ 6 → 0 < μ → μ ≤ 1 → X^p ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let v (z : SpaceTime) := (U z).fst
    let c (z : SpaceTime) := (U z).snd
    let γ := relativeMassResidual (fun z => (c z)⁻¹) v
    48 ≤ freq ∧ (∀ z ∈ S, ‖U z-W z‖ ≤ μ/6 ∧ c z ∈ Icc (1/2:ℝ) (13/6)) ∧
    T*lpNorm γ ⊤ (slabVolume T) ≤ 24/freq ∧
    ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ 24/freq := by
  obtain ⟨A₀,one,parent⟩ := PreparedFiniteSeedHistory.parent_phase_first_derivatives
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := Rn) (P := P) hr hM hMt
  let n := ((Finset.Icc 1 N).card:ℝ)
  let J (x : ℝ) := max A₀ (x^(q*2+3))
  have budget : HasSeedScalePowerBound J :=
    (HasSeedScalePowerBound.const A₀).max (HasSeedScalePowerBound.coordinate.pow (q*2+3))
  have bound := (HasSeedScalePowerBound.const 48).max
    ((HasSeedScalePowerBound.const (24*(n+n^2))).mul (budget.pow 3))
  obtain ⟨p,pay⟩ := bound
  refine ⟨p,?_⟩
  intro X τ μ freq hX hτ τ6 hm hu gate w φ m a P₂ V K data grades T S W U v c γ
  have hp := div_pos hτ hm
  have H : 1 ≤ J X := one.trans (le_max_left _ _)
  have paid : max 48 (24*(n+n^2)*(J X)^3) ≤ freq :=
    (le_abs_self _).trans ((pay X hX).trans gate)
  have frequency : 48 ≤ freq := (le_max_left _ _).trans paid
  have hf : 1 ≤ freq := (by norm_num : (1:ℝ) ≤ 48).trans frequency
  have hfpos := zero_lt_one.trans_le hf
  have nd : 0 ≤ n := Nat.cast_nonneg _
  have six : 6*n*J X ≤ freq := by
    apply le_trans _ ((le_max_right _ _).trans paid)
    exact mul_le_mul (by nlinarith only [nd,sq_nonneg n]) (le_self_pow₀ H (by decide))
      (zero_le_one.trans H) (by positivity)
  have properties := data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := properties
  have jets (j : ℕ) (hj : j ∈ Finset.Icc 1 N) (z : SpaceTime) (hz : z ∈ S) (θ : ℝ) :
      ‖V j (z,θ)‖ ≤ μ*J X ∧
      ‖fderivWithin ℝ (V j) (S ×ˢ (univ : Set ℝ)) (z,θ)‖ ≤ μ*J X := by
    have hj' := Finset.mem_Icc.mp hj
    have h := (grades j hj'.1 hj'.2).closed_first_jet hp hX hm.le hu hb
      (regular j hj).1 (z,θ) ⟨hz,mem_univ _⟩
    have grow := mul_le_mul_of_nonneg_left (le_max_right A₀ (X^(q*2+3))) hm.le
    exact ⟨h.1.1.trans grow,h.1.2.trans grow⟩
  have state (z : SpaceTime) (hz : z ∈ S) : ‖U z-W z‖ ≤ μ/6 ∧ c z ∈ Icc (1/2:ℝ) (13/6) :=
    data.phase_sum_at_positive_sound hm.le hu hf six z hz.1 (fun j hj => (jets j hj z hz (freq*φ z)).1)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have sub : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  obtain ⟨_,cost⟩ := data.approximate_mass_cost_from_coefficients hfpos (by norm_num : (0:ℝ) < 1/2)
    (fun z hz => (state z (sub hz)).2.1)
  have coefficient (k : ℕ) (_ : k ∈ Finset.Icc N (2*N)) (z : SpaceTime) (hz : z ∈ O) (θ : ℝ) :
      |(soundProfileCoefficientWithin S N k W φ V (z,θ)).snd| ≤ μ*freq := by
    obtain ⟨w₀,w₁,ph₁⟩ := parent hτ hm hu data z (sub hz)
    have f := finite_seed_residual_coefficient_bound S N k W φ V (z,θ) hm.le hu H
      (w₀.trans (le_max_left _ _)) (w₁.trans (le_max_left _ _)) (ph₁.trans (le_max_left _ _))
      (fun j hj => jets j hj z (sub hz) θ)
    exact (le_max_right _ _).trans (f.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans paid) hm.le))
  obtain ⟨slab,integral,_⟩ := cost (fun _ => μ*freq) (fun _ _ => mul_nonneg hm.le hfpos.le) coefficient
  let M := (freq⁻¹)^N*(∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N)*(μ*freq))/(1/2:ℝ)
  have hM₀ : 0 ≤ M := by
    dsimp only [M]
    positivity
  have sum : (∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N)*(μ*freq)) ≤ 2*(μ*freq) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (seed_mass_geometric_tail (by linarith only [frequency]) N)
      (mul_nonneg hm.le hfpos.le)
  have hM₁ : M ≤ (freq⁻¹)^2*(2*(μ*freq))/(1/2:ℝ) := by
    dsimp only [M]
    exact div_le_div_of_nonneg_right (mul_le_mul
      (pow_le_pow_of_le_one (inv_nonneg.mpr hfpos.le) (inv_le_one_of_one_le₀ hf) hN) sum
      (Finset.sum_nonneg fun k _ => by positivity) (by positivity)) (by norm_num)
  have amount : T*M ≤ 24/freq := calc
    _ ≤ (6/μ)*((freq⁻¹)^2*(2*(μ*freq))/(1/2:ℝ)) :=
      mul_le_mul (div_le_div_of_nonneg_right τ6 hm.le) hM₁ hM₀ (by positivity)
    _ = _ := by field_simp; ring
  exact ⟨frequency,state,(mul_le_mul_of_nonneg_left slab hp.le).trans amount,integral.trans amount⟩

end ChaplyginBlowup.Seed
