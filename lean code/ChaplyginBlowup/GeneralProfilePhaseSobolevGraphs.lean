import ChaplyginBlowup.GeneralProfilePhaseTimeTrace
import ChaplyginBlowup.ClosedSlabPhysicalScaledGraph

/-! The same weighted phase graph produces its genuine Sobolev
element at every order. Only the time layers up to `q` contribute to
its norm, with `q = 2` for the state and `q = 1` for the remainder. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight
open Sobolev (angularFourierFactor)

private theorem phase_graph_weight_le_of_order {A R : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    {m n : ℕ} (hmn : m ≤ n) : weight m A R ≤ weight n A R := by
  have hcast : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hmn
  have hfact : (m.factorial:ℝ) ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hmn
  unfold weight
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_right₀ hR hmn)
      (pow_le_pow_left₀ (by positivity) hfact 2) (sq_nonneg _) (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcast 16) hA))
    (Real.exp_nonneg _) (by positivity)

set_option maxHeartbeats 13000000 in
/-- The manuscript's closed graph estimate after the cylinder bounds
on its scaled time profiles. The separately bounded highest slice
is used solely to ensure strong time continuity. -/
theorem exists_scaledSlabSobolevGraphs_of_periodicPhase
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {T p A H R G D freq : ℝ} (hT : 0 < T) (hp : 0 < p) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (hR : 1 ≤ R) (hG : 0 ≤ G) (hD : 0 ≤ D) (hf : 1 ≤ freq) (q : ℕ)
    (φ : SpaceTime → ℝ) (F : SpaceTime × ℝ → E) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let U := F ∘ phaseGraph freq φ
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    let A' := (2:ℝ)^15*A
    let C := Real.sqrt (2/p+2*p)*(H*R*Real.exp A')
    let Q := max 1 (G*(D*(4*R)+2)*Real.exp A')
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) p) →
    (∀ (t : I) n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n A G) →
    (∀ i ≤ q, ∀ (t : I) n,
      let P := ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[i]) F
      eLpNorm (iteratedFDeriv ℝ n (fun y : Space × ℝ => P ((t,y.1),y.2))) 2 ν ≤
        ENNReal.ofReal (H*weight n A R)) →
    ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
    (∀ (t : I) m, let J := iteratedFDeriv ℝ m (profileSlabTimeSlice T U (q+1) t)
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ M m) →
    ∃ states : ∀ j, scaledSlabSobolevGraph E hT.le (zero_lt_one.trans_le hf) q j,
      (∀ j (t : I), (scaledSlabSobolevValue (K := E) hT.le (zero_lt_one.trans_le hf) q j t (states j) :
        Space → E) =ᵐ[volume] fun x => U (t,x)) ∧
      ∀ j, ‖states j‖ ≤ angularFourierFactor*(2:ℝ)^j*(C*weight j A' Q) := by
  intro I S Ω U ν A' C Q hφ hF hPer hPhase hNorm M hM hExtra
  let Q₀ := G*(D*(4*R)+2)*Real.exp A'
  have hQ₀ : 0 ≤ Q₀ := by dsimp only [Q₀]; positivity
  have hQ : 1 ≤ Q := le_max_left _ _
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hfpos := zero_lt_one.trans_le hf
  let B (i m : ℕ) := if i ≤ q then freq^(i+m)*(C*weight m A' Q) else M m
  have hB (i : ℕ) (_ : i ≤ q+1) (m : ℕ) : 0 ≤ B i m := by
    by_cases hi : i ≤ q
    · rw [show B i m = freq^(i+m)*(C*weight m A' Q) from if_pos hi]
      unfold weight
      have := zero_le_one.trans hQ
      positivity
    · rw [show B i m = M m from if_neg hi]
      exact hM m
  have hGraph : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (hφ.const_smul freq)
  have hU : ContDiffOn ℝ ∞ U S := hF.comp hGraph (fun _ hs => ⟨hs,mem_univ _⟩)
  have hJet (i : ℕ) (hi : i ≤ q+1) (t : I) (m : ℕ) :
      let J := iteratedFDeriv ℝ m (profileSlabTimeSlice T U i t)
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ B i m := by
    dsimp only
    by_cases hiq : i ≤ q
    · rw [show B i m = freq^(i+m)*(C*weight m A' Q) from if_pos hiq]
      have h := profilePhaseGraph_closedPhysicalSlice_spatialJets_l2 hT hp hA hH hR hG hD hf φ F t i m
        hφ hF hPer (hPhase t) (hNorm i hiq t)
      refine ⟨h.1,h.2.trans ?_⟩
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) (pow_nonneg hfpos.le _)
      change weight m A' Q₀ ≤ weight m A' Q
      unfold weight
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ₀ (le_max_right _ _) _) (sq_nonneg _))
        (Real.exp_nonneg _)
    · have hej : i = q+1 := by omega
      rw [show B i m = M m from if_neg hiq,hej]
      exact hExtra t m
  have hOrders (j : ℕ) : ∃ state : scaledSlabSobolevGraph E hT.le hfpos q j,
      (∀ t : I, (scaledSlabSobolevValue (K := E) hT.le hfpos q j t state : Space → E) =ᵐ[volume]
        fun x => U (t,x)) ∧ ‖state‖ ≤ angularFourierFactor*(2:ℝ)^j*(C*weight j A' Q) := by
    have hCj : 0 ≤ C*weight j A' Q := by
      unfold weight
      have := zero_le_one.trans hQ
      positivity
    apply exists_scaledSlabSobolevGraph_of_actualSlices hT hfpos hCj q j U hU B hB hJet
    intro i hi m hm
    rw [show B i m = freq^(i+m)*(C*weight m A' Q) from if_pos hi]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (phase_graph_weight_le_of_order hA' hQ (hm.trans (Nat.sub_le _ _))) hC)
      (pow_nonneg hfpos.le _)
  choose states hRead hSize using hOrders
  exact ⟨states,hRead,hSize⟩

end ChaplyginBlowup.Acoustic
