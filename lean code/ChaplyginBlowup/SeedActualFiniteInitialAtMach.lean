import ChaplyginBlowup.SeedActualFiniteInitialFourier
import ChaplyginBlowup.SeedFiniteInitialMachBudget
import ChaplyginBlowup.SeedMachRange

/-! Choose the physical space scale, frequency and slow time as in the seed
construction. The prepared family supplies the initial tensors for its own
finite graph, so the resulting Fourier estimate holds for every sufficiently
small Mach number. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic Angle Sobolev

theorem exists_actualSeed_finite_initial_at_mach (N b d : ℕ) (hN : 2 ≤ N)
    {s η : ℝ} (hs : 0 < s) (hsd : s < d) (hη : 0 < η) :
    ∃ speed A Q At Qt B R P r M Mt D : ℝ, ∃ q p : ℕ,
      2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
      1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < D ∧
    ∀ {L Rm : ℝ}, 0 < L → 10*(p:ℝ) ≤ L → 0 < Rm → s/Rm ≤ η/(1+η) →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1/2 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    let X := μ^(-1/(Rm*L))
    let freq := X^L
    let τ := 6*X^(-(498:ℝ))
    2 ≤ X ∧ 1 ≤ freq ∧ freq=μ^(-1/Rm) ∧ 0 < τ ∧ τ ≤ 1 ∧
    ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
      (V : ℕ → SoundProfile) (K : Set Space),
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) ∧
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∃ vBudget cBudget : ℝ,
      (∀ i : Fin 3, HasNormAtMost s (fun x => (U (0,x)).fst i) vBudget) ∧
      HasNormAtMost s (fun x => (U (0,x)).snd-1) cBudget ∧
      HasNormAtMost s (fun x => ((U (0,x)).snd)⁻¹-1) cBudget ∧
      3*vBudget+cBudget ≤ D*μ^(1/(1+η)) := by
  obtain ⟨τ₀,μs,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C₀,C,q,p,ht,hm,hspeed,hA,hQ,hAt,hQt,hB,hR,hP,hr,
    hM,hMt,hC₀,hC,choose⟩ := exists_actualSeed_finite_initial_fourier N b d hN hs hsd
  let nv : ℝ := (Finset.Icc 1 N).card
  let nc : ℝ := (Finset.Icc 2 N).card
  have vn : 0 ≤ nv := Nat.cast_nonneg _
  have cn : 0 ≤ nc := Nat.cast_nonneg _
  let D := 2*(3*(C₀+C*nv)+C*nc)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨speed,A,Q,At,Qt,B,R,P,r,M,Mt,D,q,p,hspeed,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,hD,?_⟩
  intro L Rm hL covers hRm ratio
  have denom : 0 < 2*(nc+1) := by positivity
  obtain ⟨μ₀,h₀,cap,unit,scales⟩ := exists_seedMachRange (X₀ := 2) le_rfl ht
    (lt_min hm (one_div_pos.mpr denom)) hL hRm
  refine ⟨μ₀,h₀,unit,?_⟩
  intro μ hμ leμ X freq τ
  obtain ⟨hx,hf,hτ,τs,τunit,_,rel,_,_,cost⟩ := scales μ hμ leμ
  obtain ⟨w,φ,m,a,P₂,V,K,hist,grades,_,_,fourier⟩ :=
    choose X hx hτ τs hμ ((leμ.trans cap).trans (min_le_left _ _))
  have hp : X^p ≤ freq := calc
    X^p = X^(p:ℝ) := (Real.rpow_natCast X p).symm
    _ ≤ freq^(1/10:ℝ) := cost p covers
    _ ≤ freq^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
    _ = freq := Real.rpow_one freq
  have small : (nc+1)*μ ≤ 1/2 := calc
    _ = (μ*(2*(nc+1)))/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ((le_div_iff₀ denom).mp ((leμ.trans cap).trans (min_le_right _ _)))
      (by norm_num)
  have hu : μ ≤ 1 := (leμ.trans unit).trans (by norm_num)
  obtain ⟨margin,budget⟩ := finite_initial_fourier_mach_budget hs.le hη hRm ratio hμ hu hf rel hp hC₀.le hC.le vn cn small
  obtain ⟨velocity,sound,density⟩ := fourier hf margin
  exact ⟨hx,hf,rel,hτ,τunit,w,φ,m,a,P₂,V,K,hist,grades,_,_,velocity,sound,density,budget⟩

end ChaplyginBlowup.Seed
