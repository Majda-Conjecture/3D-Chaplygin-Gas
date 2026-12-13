import ChaplyginBlowup.SeedClosedNewtonSolution
import ChaplyginBlowup.SeedCenterFromCompletedFirstTensors

/-! The actual closed Newton solution and the first two physical jets of
its own finite history give the small slow-time center remainder. -/
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxRecDepth 6500 in
theorem PreparedFiniteSeedHistory.corrected_center_from_actual_tensors
    {speed A Q At Qt B Rn P r M Mt : ℝ}
    (hB : 0 ≤ B) (hR : 0 < Rn) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X τ μ freq aw R err : ℝ} {N b q q₀ : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
    {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K) →
    2 ≤ X → 0 < τ → 0 < μ → μ ≤ 1 → 1 ≤ freq → 1 ≤ N → 1 ≤ b → 1 ≤ q₀ →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ b q (V j)) →
    1 ≤ R → 0 ≤ err → R*err ≤ μ^2*freq⁻¹ →
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∀ seed : ClosedSeedNewtonSolution U (τ/μ) aw R err q₀,
    let F := ((Finset.Icc 2 N).card:ℝ)*(4*X^(q*2))+1
    let rem (s : ℝ) := let t := s/μ
      μ⁻¹ • fderiv ℝ (seed.flow.v t) 0 - (μ⁻¹ • fderiv ℝ (w.v t) 0 +
        (μ⁻¹*(angularWidth X)⁻¹) • (innerSL ℝ (m (t,0))).smulRight (a (t,0)))
    ContDiffOn ℝ 1 rem (Icc 0 τ) ∧ ∀ s ∈ Icc 0 τ,
      ‖rem s‖ ≤ C*F*freq⁻¹ ∧ ‖derivWithin rem (Icc 0 τ) s‖ ≤ C*F*freq⁻¹ := by
  obtain ⟨C,hC,center⟩ := PreparedFiniteSeedHistory.corrected_center_C1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  refine ⟨C,hC,?_⟩
  intro X τ μ freq aw R err N b q q₀ w φ m a P₂ V K data hx hτ hm hu hf hn hb hq
    grades wr en pay W U seed F rem
  let F₀ := ((Finset.Icc 2 N).card:ℝ)*(4*X^(q*2))
  have non : 0 ≤ F₀ := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (zero_le_two.trans hx) _))
  have f1 : 1 ≤ F := by change 1 ≤ F₀+1; linarith only [non]
  have f0 : F₀ ≤ F := le_add_of_nonneg_right zero_le_one
  have hsmall : err ≤ F*μ^2*freq⁻¹ := calc
    err ≤ μ^2*freq⁻¹ := (le_mul_of_one_le_left en wr).trans pay
    _ ≤ F*μ^2*freq⁻¹ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) f1)
      (inv_nonneg.mpr (zero_le_one.trans hf))
  have sums := data.center_sums_from_completed_tensors hτ hm hb grades
  apply center (freq := freq) (α := aw) (radius := R) (bound := err) (F := F) data
    hx hτ hm hu hn hf (zero_le_one.trans f1) seed.flow seed.jet seed.closedSmooth
    (fun t ht x => seed.physicalError ⟨t,ht⟩ x) (seed.timeDerivative 0) ?_ ?_ hsmall
  · intro i j t ht
    exact seed.weightedPointwise i.castSucc [j] (by simpa only [List.length_cons,List.length_nil] using hq) ⟨t,ht⟩ 0
  · intro t ht
    obtain ⟨v,vt⟩ := sums t ht
    exact ⟨v.trans (mul_le_mul_of_nonneg_right f0 hm.le),vt.trans (mul_le_mul_of_nonneg_right f0 (sq_nonneg μ))⟩

end ChaplyginBlowup.Seed
