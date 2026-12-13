import ChaplyginBlowup.SeedActualFiniteProfileMachGrades
import ChaplyginBlowup.SeedInitialTensorBoundsOnHistory
import ChaplyginBlowup.SeedPreparedInitialFourier

/-! The same constructed family supplies the all-time Mach bounds, the
initial tensors for exact correction, and the Fourier estimate for the
finite physical ansatz, including its reciprocal density. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Angle Sobolev

theorem exists_actualSeed_finite_initial_fourier (N b d : ℕ) (hN : 2 ≤ N) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt C₀ C : ℝ, ∃ q p : ℕ,
      0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧
      0 ≤ B ∧ 0 < R ∧ 1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < C₀ ∧ 0 < C ∧
    ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ →
    ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
      (V : ℕ → SoundProfile) (K : Set Space),
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) ∧
    let J (i : ℕ) := Finset.Icc i N
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))
    let F (j : ℕ) (y : Space × ℝ) := V j ((0,y.1),y.2)
    let Bv := μ*X^p
    let Bc := μ^2*X^p
    (∀ j ∈ J 1, ∀ (i : Fin 3) n, n ≤ d+1 →
      eLpNorm (iteratedFDeriv ℝ n (fun y => (F j y).fst i)) 2 ν ≤ ENNReal.ofReal Bv) ∧
    (∀ j ∈ J 2, ∀ n ≤ d+1, (∀ y, ‖iteratedFDeriv ℝ n (fun y => (F j y).snd) y‖ ≤ Bc) ∧
      eLpNorm (iteratedFDeriv ℝ n (fun y => (F j y).snd)) 2 ν ≤ ENNReal.ofReal Bc) ∧
    ∀ {freq : ℝ}, 1 ≤ freq → ((J 2).card:ℝ)*Bc*(freq⁻¹)^2 ≤ 1/2 →
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ k ∈ J 1, (freq⁻¹)^k • V k (phaseGraph freq φ z)
    (∀ i : Fin 3, HasNormAtMost s (fun x => (U (0,x)).fst i) (μ*C₀+C*((J 1).card:ℝ)*Bv*freq^(s-1))) ∧
    HasNormAtMost s (fun x => (U (0,x)).snd-1) (C*((J 2).card:ℝ)*Bc*freq^(s-2)) ∧
    HasNormAtMost s (fun x => ((U (0,x)).snd)⁻¹-1) (C*((J 2).card:ℝ)*Bc*freq^(s-2)) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,q,ht,hm,hspeed,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,choose⟩ :=
    exists_actualSeed_finite_profile_mach_grades N b hN
  obtain ⟨p,tensors⟩ := PreparedFiniteSeedHistory.initial_tensor_bounds_from_mixed_profiles d q
  obtain ⟨C₀,C,hC₀,hC,graph⟩ := PreparedFiniteSeedHistory.initial_fourier hs d hsd
  refine ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C₀,C,q,p,ht,hm,hspeed,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,
    hC₀,hC,?_⟩
  intro X hX τ μ hτ leτ hμ leμ
  obtain ⟨w,φ,m,a,P₂,V,K,hist,grades⟩ := choose X hX hτ leτ hμ leμ
  have x₁ := one_le_two.trans hX
  have x₀ := zero_le_one.trans x₁
  obtain ⟨velocity,sound⟩ := tensors hX hτ hμ hist (fun j hj => (grades j (Finset.mem_Icc.mp hj).1
    (Finset.mem_Icc.mp hj).2).mono x₁ hμ.le (Nat.zero_le b) le_rfl)
  refine ⟨w,φ,m,a,P₂,V,K,hist,grades,velocity,sound,?_⟩
  intro freq hf small
  exact graph hX hτ hμ hist hf (mul_nonneg hμ.le (pow_nonneg x₀ _)) (mul_nonneg (sq_nonneg μ) (pow_nonneg x₀ _))
    velocity sound small

end ChaplyginBlowup.Seed
