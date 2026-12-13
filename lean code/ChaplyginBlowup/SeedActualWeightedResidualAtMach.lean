import ChaplyginBlowup.SeedActualFiniteInitialAtMach
import ChaplyginBlowup.SeedPreparedWeightedResidualCylinders

/-! The Mach-selected initial Fourier data and the two weighted cylinders
use one finite phase sum. All frequency exponents precede the Mach choice. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic Angle Sobolev

private theorem physical_radius_covers {X τ μ speed : ℝ} (hs : 2 ≤ speed) (hx : 3+speed ≤ X)
    (hμ : 0 < μ) (small : μ ≤ 1) (slow : τ ≤ 1) :
    2+speed*(τ/μ) < μ⁻¹*X^(9034:ℕ) := by
  have one : 1 ≤ X := (show 1 ≤ 3+speed by linarith only [hs]).trans hx
  have size : 2*μ+speed*τ < X := calc
    _ ≤ 2*1+speed*1 := add_le_add (mul_le_mul_of_nonneg_left small zero_le_two)
      (mul_le_mul_of_nonneg_left slow (zero_le_two.trans hs))
    _ < 3+speed := by linarith only
    _ ≤ X := hx
  have larger : X ≤ X^(9034:ℕ) := (pow_one X).symm.le.trans
    (pow_le_pow_right₀ one (by decide : 1 ≤ (9034:ℕ)))
  calc
    _ = (2*μ+speed*τ)/μ := by field_simp [hμ.ne'] <;> ring
    _ < X^(9034:ℕ)/μ := (div_lt_div_iff_of_pos_right hμ).mpr (size.trans_le larger)
    _ = _ := by rw [div_eq_mul_inv,mul_comm]

theorem exists_actualSeed_weighted_residual_at_mach (N b d : ℕ) (hN : 2 ≤ N) (hb : 2 ≤ b)
    {s η : ℝ} (hs : 0 < s) (hsd : s < d) (hη : 0 < η) :
    ∃ speed A Q At Qt B Rn P r M Mt D : ℝ, ∃ q p k : ℕ,
      2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < Rn ∧
      1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < D ∧
    ∀ {L Rm : ℝ}, 0 < L → 10*(p:ℝ) ≤ L → (k:ℝ) ≤ L → 0 < Rm → s/Rm ≤ η/(1+η) →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1/2 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    let X := μ^(-1/(Rm*L))
    let freq := X^L
    let τ := 6*X^(-(498:ℝ))
    2 ≤ X ∧ 1 ≤ freq ∧ freq=μ^(-1/Rm) ∧ 0 < τ ∧ τ ≤ 1 ∧ X^k ≤ freq ∧
    ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
      (V : ℕ → SoundProfile) (K : Set Space),
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K ∧
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) ∧
    let T := τ/μ
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    (∃ vBudget cBudget : ℝ,
      (∀ i : Fin 3, HasNormAtMost s (fun x => (U (0,x)).fst i) vBudget) ∧
      HasNormAtMost s (fun x => (U (0,x)).snd-1) cBudget ∧
      HasNormAtMost s (fun x => ((U (0,x)).snd)⁻¹-1) cBudget ∧
      3*vBudget+cBudget ≤ D*μ^(1/(1+η))) ∧
    let R := μ⁻¹*X^(9034:ℕ)
    2+speed*T < R ∧ ∀ aw ∈ Ioo (1:ℝ) (3/2),
      FiniteSeedWeightedCylinders T freq X k N aw R W φ V := by
  obtain ⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,D,q,p,hspeed,hA,hQ,hAt,hQt,hB,hRn,hP,hr,hM,hMt,hD,select⟩ :=
    exists_actualSeed_finite_initial_at_mach N b d hN hs hsd hη
  obtain ⟨k,cylinders⟩ := PreparedFiniteSeedHistory.weighted_residual_cylinders N q hN
    (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hspeed hB hRn hr hM hMt
  refine ⟨speed,A,Q,At,Qt,B,Rn,P,r,M,Mt,D,q,p,k,hspeed,hA,hQ,hAt,hQt,hB,hRn,hP,hr,hM,hMt,hD,?_⟩
  intro L Rm hL hp hk hRm ratio
  obtain ⟨μ₀,small,cap,data⟩ := select hL hp hRm ratio
  obtain ⟨δ,hδ,_,_,large⟩ := exists_seedMachRange (X₀ := 3+speed) (τ₀ := 1) (μseed := 1)
    (by linarith only [hspeed]) zero_lt_one zero_lt_one hL hRm
  refine ⟨min μ₀ δ,lt_min small hδ,(min_le_left _ _).trans cap,?_⟩
  intro μ hμ leμ X freq τ
  obtain ⟨hx,hf,rel,hτ,hτ₁,w,φ,m,a,P₂,V,K,hist,grades,vBudget,cBudget,vInit,cInit,ρInit,hInit⟩ :=
    data μ hμ (leμ.trans (min_le_left _ _))
  have gate : X^k ≤ freq := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hx) hk
  have unit : μ ≤ 1 := ((leμ.trans (min_le_left _ _)).trans cap).trans (by norm_num)
  have hR := physical_radius_covers hspeed (large μ hμ (leμ.trans (min_le_right _ _))).1 hμ unit hτ₁
  refine ⟨hx,hf,rel,hτ,hτ₁,gate,w,φ,m,a,P₂,V,K,hist,grades,⟨vBudget,cBudget,vInit,cInit,ρInit,hInit⟩,hR,?_⟩
  intro aw haw
  have exponent : aw/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith only [haw.1],by linarith only [haw.2]⟩
  apply cylinders X hx hτ hμ unit hf exponent hR hist
  intro j hj
  obtain ⟨h₁,hN'⟩ := Finset.mem_Icc.mp hj
  exact fun t i hi a l => grades j h₁ hN' t i (hi.trans hb) a l

end ChaplyginBlowup.Seed
