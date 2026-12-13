import ChaplyginBlowup.OuterSeedFiniteVelocityDrift
import ChaplyginBlowup.OuterSeedLeadingVelocityFirstJet
import ChaplyginBlowup.SeedPhysicalProfileFirstJet

/-! The frequency pays the tail of the same finite Mach expansion. The weight
radius exponent is a fixed numerical constant before the cutoff is chosen. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem PreparedFiniteSeedHistory.finite_weight_radius_from_completed_profiles
    {d D C Cinv κmin speed A Q At Qt B Rn P r M Mt : ℝ}
    (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C) (hi : 0 ≤ Cinv) (hκ : 0 < κmin)
    (hA : 0 < A) (hQ : 0 < Q) (hAt : 0 < At) (hQt : 0 < Qt)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ Xmin Av : ℝ, 2 ≤ Xmin ∧ 1 ≤ Av ∧ ∀ N b k : ℕ, 2 ≤ N → 1 ≤ b → ∃ q : ℕ,
    ∀ {X τ μ freq aw : ℝ}, Xmin ≤ X → 0 < τ → τ ≤ 6 → 0 < μ → μ ≤ 1 → X^q ≤ freq →
    |aw| ≤ (3:ℝ)/2 → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {support : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V support →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b k (V j)) →
    let T := τ/μ
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let v (z : SpaceTime) := (U z).fst
    let c (z : SpaceTime) := (U z).snd
    let R := μ⁻¹*X^9034
    let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient aw R z.2⟫
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space), ‖v z‖ ≤ Av*μ ∧
      ‖velocityJacobian v z‖ ≤ (Av*μ)*X^(3011:ℕ)) ∧
    max (max 1 T) (2+speed*T) ≤ R ∧
    ∀ κ : ℝ, κmin ≤ κ →
      ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*
        ((cap*|aw|/2)*Real.sqrt T/R) ≤ 1/4 ∧
      Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*
        lpNorm (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  obtain ⟨X₁,_,first⟩ := PreparedFiniteSeedHistory.leading_velocity_first_jet hA hQ hAt hQt
  obtain ⟨X₂,Av,base,v1,radius⟩ := PreparedFiniteSeedHistory.finite_velocity_weight_radius
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (Rn := Rn) (P := P)
    hd hD hC hi hκ hr hM hMt 3011
  refine ⟨max X₁ X₂,Av,base.trans (le_max_right _ _),v1,?_⟩
  intro N b k hN hb
  obtain ⟨q,gate⟩ := radius N (k*2+3) hN
  refine ⟨q,?_⟩
  intro X τ μ freq aw hx ht t6 hm hu hf haw w φ m a P₂ V support hist mixed
  have x₂ := (le_max_right _ _).trans hx
  have x1 := (le_max_left _ _).trans hx
  have lead := first x1 ht hm hu hist
  have chosen := gate x₂ ht t6 hm hu hf haw hist
  apply chosen (fun z hz => lead z hz (freq*φ z))
  intro j hj z hz θ
  have smooth := hist
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,_⟩ := smooth
  have mem := Finset.mem_Icc.mp hj
  exact ((mixed j mem.1 mem.2).closed_first_jet (div_pos ht hm) (base.trans x₂) hm.le hu hb
    (reg j hj).1 (z,θ) ⟨⟨Ioo_subset_Icc_self hz.1,mem_univ _⟩,mem_univ _⟩).1

/-- The fixed radius pays the radius hypothesis of the error payoff at
the same Mach-dependent frequency. -/
theorem finite_seed_weight_radius_at_mach {μ X freq Rm : ℝ} (hx : 1 ≤ X)
    (hxf : X ≤ freq) (hr : 0 ≤ Rm) (rel : μ = freq^(-Rm)) :
    μ⁻¹*X^(9034:ℕ) ≤ freq^((9034:ℝ)*(1+Rm)) := by
  have hf := hx.trans hxf
  have hf₀ := zero_lt_one.trans_le hf
  have inv : μ⁻¹ = freq^Rm := by rw [rel,Real.rpow_neg hf₀.le,inv_inv]
  rw [inv]
  calc
    _ ≤ freq^Rm*freq^(9034:ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hx) hxf _) (Real.rpow_nonneg hf₀.le _)
    _ = freq^(Rm+(9034:ℝ)) := by
      rw [Real.rpow_add hf₀]
      exact congrArg (fun y : ℝ => freq^Rm*y) (Real.rpow_natCast freq 9034).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hf (by linarith only [hr])

end ChaplyginBlowup.Seed
