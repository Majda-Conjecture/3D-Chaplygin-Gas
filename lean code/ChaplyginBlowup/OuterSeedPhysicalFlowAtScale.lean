import ChaplyginBlowup.OuterSeedBaseFlowUniformGeometry
import ChaplyginBlowup.OuterSeedFlowFromProfileJets
import ChaplyginBlowup.SeedPhysicalProfileFirstJet

/-! The flux of the actual truncated seed gives a distortion bound with
the exponent of the first two profiles, independent of the tail exponent. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 7500000 in
theorem PreparedFiniteSeedHistory.physical_flow_distortion_at_scale
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ J D : ℝ≥0, 1 ≤ J ∧ 1 ≤ D ∧
    ∀ {X τ μ freq : ℝ}, 2 ≤ X → 0 < τ → τ ≤ 6 → 0 < μ → μ ≤ 1 → 1 ≤ freq →
    ∀ {N b q qHead : ℕ}, 2 ≤ N → 1 ≤ b →
    ((Finset.Icc 3 N).card:ℝ)*X^(q*2+3) ≤ freq →
    6*(D:ℝ)*(2*X^qHead+1) ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    let I := Icc (0:ℝ) (τ/μ)
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    (∀ j ∈ Finset.Icc 1 2, ∀ z ∈ Ω, ‖V j z‖ ≤ μ*X^qHead ∧
      ‖fderivWithin ℝ (V j) Ω z‖ ≤ μ*X^qHead) →
    let U (z : SpaceTime) := w.v z.1 z.2+
      ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • (V j (phaseGraph freq φ z)).fst
    let Kflow := J*Real.toNNReal (1+6*(D:ℝ)*(2*X^qHead+1)*Real.exp 1)
    ∃ Ψ : ℝ → Space ≃ₜ Space,
      (∀ x, Ψ 0 x = x) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => Ψ s x) (U (t,Ψ t x)) I t) ∧
      ∀ t ∈ I, LipschitzWith Kflow (Ψ t : Space → Space) ∧
        LipschitzWith Kflow ((Ψ t).symm : Space → Space) := by
  obtain ⟨J,L,hJ,parent⟩ := PreparedFiniteSeedHistory.base_flow_uniform_geometry
    (speed := speed) (A := A) (R₀ := Q) (At := At) (Rt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let D := L+J*max 1 J
  have D1 : 1 ≤ D := hJ.trans
    ((le_mul_of_one_le_right (by positivity : 0 ≤ J) (le_max_left _ _)).trans (le_add_of_nonneg_left (by positivity : 0 ≤ L)))
  refine ⟨J,D,hJ,D1,?_⟩
  intro X τ μ freq hx ht short hm hu hf N b q qHead hN hb tail head w φ m a P₂ V K data grades I S Ω headJets U Kflow
  let T := τ/μ
  let v (z : SpaceTime) := w.v z.1 z.2
  let l := innerSL ℝ (axis 0)
  have hT : 0 < T := div_pos ht hm
  have hp := zero_lt_one.trans_le hf
  have xp := zero_lt_two.trans_le hx
  have lnorm : ‖l‖ ≤ 1 := by
    dsimp only [l]
    rw [innerSL_apply_norm]
    simp [axis]
  obtain ⟨Φ,cv,flow,start,fwd,phase,lip,invNorm,invLip,kernel,_⟩ := parent hx ht short hm hu hN data
  let C₁ : ℝ≥0 := ⟨μ*X^qHead,by positivity⟩
  let C₃ : ℝ≥0 := ⟨μ*X^(q*2+3),by positivity⟩
  have fam := data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := fam
  have jets (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ContDiffOn ℝ 1 (V j) Ω ∧
      ∀ e ∈ Ω, ‖V j e‖ ≤ ↑(if j ≤ 2 then C₁ else C₃) ∧
        ‖fderivWithin ℝ (V j) Ω e‖ ≤ ↑(if j ≤ 2 then C₁ else C₃) := by
    have scope := Finset.mem_Icc.mp hj
    refine ⟨(regular j hj).1.of_le (by simp),?_⟩
    intro e he
    by_cases low : j ≤ 2
    · rw [if_pos low]
      exact headJets j (Finset.mem_Icc.mpr ⟨scope.1,low⟩) e he
    · rw [if_neg low]
      exact ((grades j scope.1 scope.2).closed_first_jet hT hx hm.le hu hb (regular j hj).1 e he).1
  obtain ⟨Ψ,init,ode,distortion⟩ := exists_physical_seedFlow_from_closed_profile_jets
    hT hf hN V l lnorm v φ Φ J L C₁ C₃ cv flow start
    (fun t ht => (fwd t ht).differentiable (by simp)) phase lip invNorm invLip kernel jets
  let n := ((Finset.Icc 3 N).card:ℝ)
  let rate := 2*freq⁻¹*((D*C₁:ℝ≥0):ℝ)+n*(freq⁻¹)^2*((D*C₃:ℝ≥0):ℝ)
  have hRate : 0 ≤ rate := by dsimp only [rate,n]; positivity
  have paid : freq*rate ≤ μ*(D:ℝ)*(2*X^qHead+1) := by
    have ht1 : n*X^(q*2+3)/freq ≤ 1 := (div_le_one hp).mpr tail
    calc
      _ = μ*(D:ℝ)*(2*X^qHead+n*X^(q*2+3)/freq) := by
        change freq*(2*freq⁻¹*((D:ℝ)*(μ*X^qHead))+n*(freq⁻¹)^2*((D:ℝ)*(μ*X^(q*2+3)))) =
          μ*(D:ℝ)*(2*X^qHead+n*X^(q*2+3)/freq)
        field_simp [hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl ht1) (by positivity)
  have angle : max 1 ‖freq • l‖ ≤ freq := by
    apply max_le hf
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left lnorm hp.le).trans_eq (mul_one _)
  refine ⟨Ψ,init,ode,?_⟩
  intro t tt
  have tμ : μ*t ≤ 6 := by
    rw [mul_comm]
    exact ((le_div_iff₀ hm).mp tt.2).trans short
  have ne : 0 ≤ rate*t := mul_nonneg hRate tt.1
  have cap : freq*(rate*t) ≤ 6*(D:ℝ)*(2*X^qHead+1) := calc
    _ = (freq*rate)*t := by ring
    _ ≤ (μ*(D:ℝ)*(2*X^qHead+1))*t := mul_le_mul_of_nonneg_right paid tt.1
    _ = (μ*t)*((D:ℝ)*(2*X^qHead+1)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right tμ (by positivity)).trans_eq (by ring)
  have small : rate*t ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    simpa only [one_mul,mul_one,mul_comm freq (rate*t)] using cap.trans head
  have core : max 1 ‖freq • l‖*(rate*t)*Real.exp (rate*t) ≤
      6*(D:ℝ)*(2*X^qHead+1)*Real.exp 1 := by
    exact mul_le_mul ((mul_le_mul_of_nonneg_right angle ne).trans cap)
      (Real.exp_le_exp.mpr small) (Real.exp_nonneg _) (by positivity)
  have ordered : J*Real.toNNReal (1+max 1 ‖freq • l‖*(rate*t)*Real.exp (rate*t)) ≤ Kflow :=
    mul_le_mul_of_nonneg_left (Real.toNNReal_mono (add_le_add le_rfl core)) (by positivity)
  obtain ⟨fwd,back⟩ := distortion t tt
  exact ⟨fwd.weaken ordered,back.weaken ordered⟩

end ChaplyginBlowup.Seed
