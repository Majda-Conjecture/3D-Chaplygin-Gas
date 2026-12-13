import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import ChaplyginBlowup.SeedInitialDataFromFiniteProfiles
import ChaplyginBlowup.SeedBaseInitialSobolevBound

/-! Initial physical Fourier estimates for the specified finite seed history
in the supplement's formula `eq:round7-seed-formal-initial-Hs`. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic Sobolev

private theorem initialBase_component_norm (s : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ X ≥ 2, ∀ μ ≥ 0, ∀ i : Fin 3,
      HasNormAtMost s (fun x => μ * (seedBaseField X x i)) (μ*A) := by
  obtain ⟨A,hA,bound⟩ := exists_initial_seedBase_hsSq_bound s
  refine ⟨A,hA,?_⟩
  intro X hX μ hμ i
  let f (x : Space) := μ * seedBaseField X x i
  have smooth : ContDiff ℝ ∞ f := contDiff_const.mul
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (seedBaseField_contDiff X))
  have compact : HasCompactSupport f := (seedBaseField_compactSupport X).comp_left
    (g := fun v : Space => μ * v i) (by simp)
  have hB := mul_nonneg hμ hA.le
  apply hasNormAtMost_of_compact_hsSq_half_le hB smooth compact
  refine (ENNReal.rpow_le_rpow (bound X hX μ i) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq hB]

/-- At the initial endpoint the velocity includes the base flow charged to its own
uniform budget. Both scalar bounds refer to the same finite physical ansatz. -/
theorem PreparedFiniteSeedHistory.initial_fourier {s : ℝ} (hs : 0 < s) (q : ℕ) (hsq : s < q) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {X τ μ speed A Q At Qt B R P r M Mt : ℝ}, 2 ≤ X → 0 < τ → 0 < μ →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
        {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      ∀ {freq Bv Bc : ℝ}, 1 ≤ freq → 0 ≤ Bv → 0 ≤ Bc →
      let J (j : ℕ) := Finset.Icc j N
      let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) Angle.period))
      let F (j : ℕ) (y : Space × ℝ) := V j ((0,y.1),y.2)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let U (z : SpaceTime) := W z + ∑ j ∈ J 1, (freq⁻¹)^j • V j (phaseGraph freq φ z)
      (∀ j ∈ J 1, ∀ (i : Fin 3) k, k ≤ q+1 →
        eLpNorm (iteratedFDeriv ℝ k (fun y => (F j y).fst i)) 2 ν ≤ ENNReal.ofReal Bv) →
      (∀ j ∈ J 2, ∀ k ≤ q+1, (∀ y, ‖iteratedFDeriv ℝ k (fun y => (F j y).snd) y‖ ≤ Bc) ∧
        eLpNorm (iteratedFDeriv ℝ k (fun y => (F j y).snd)) 2 ν ≤ ENNReal.ofReal Bc) →
      ((J 2).card:ℝ)*Bc*(freq⁻¹)^2 ≤ 1/2 →
      (∀ i : Fin 3, HasNormAtMost s (fun x => (U (0,x)).fst i)
        (μ*C₀+C*((J 1).card:ℝ)*Bv*freq^(s-1))) ∧
      HasNormAtMost s (fun x => (U (0,x)).snd-1) (C*((J 2).card:ℝ)*Bc*freq^(s-2)) ∧
      HasNormAtMost s (fun x => ((U (0,x)).snd)⁻¹-1) (C*((J 2).card:ℝ)*Bc*freq^(s-2)) := by
  obtain ⟨C₀,hC₀,base⟩ := initialBase_component_norm s
  obtain ⟨C,hC,graph⟩ := exists_seed_initialData_fourier_of_finiteProfiles Angle.period_pos hs q hsq
  refine ⟨C₀,C,hC₀,hC,?_⟩
  intro X τ μ speed A Q At Qt B R P r M Mt hX hτ hμ N w φ m a P₂ V K data
    freq Bv Bc hf hv hc J ν F W U vjets cjets small
  obtain ⟨_,_,_,_,baseInit,densityInit,_,_,_,_,_,_,_,phaseInit,_,_,_,_,one,_,_,_,_,_,_,hK,profiles,_⟩ := data
  have hT := (div_pos hτ hμ).le
  have hi : (0:ℝ) ∈ Icc 0 (τ/μ) := ⟨le_rfl,hT⟩
  have rest (x : Space) : (W (0,x)).snd = 1 := by simp only [W,densityInit,inv_one]
  have first (x : Space) (θ : ℝ) : (F 1 (x,θ)).snd = 0 := by simp only [F,one]
  obtain ⟨osc,sound,density⟩ := graph hT hf hv hc N W φ V hK phaseInit rest first
    (fun j hj => ⟨(profiles j hj).1,(fun x => (profiles j hj).2.1 (0,x) ⟨hi,mem_univ x⟩),
       fun x θ hx => (profiles j hj).2.2 0 hi x hx θ⟩) vjets cjets small
  refine ⟨?_,sound,density⟩
  intro i
  have baseNorm : HasNormAtMost s (fun x => (W (0,x)).fst i) (μ*C₀) := by
    simpa only [W,baseInit,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul] using base X hX μ hμ.le i
  have extra : HasNormAtMost s (fun x => (U (0,x)).fst i-(W (0,x)).fst i)
      (C*((J 1).card:ℝ)*Bv*freq^(s-1)) := osc i
  have he : ((fun x : Space => (W (0,x)).fst i) +
      (fun x => (U (0,x)).fst i-(W (0,x)).fst i)) = (fun x => (U (0,x)).fst i) := by
    funext x
    simp only [Pi.add_apply]
    abel
  simpa only [he] using baseNorm.add extra

end ChaplyginBlowup.Seed
