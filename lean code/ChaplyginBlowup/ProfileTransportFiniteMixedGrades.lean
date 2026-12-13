import ChaplyginBlowup.ProfileTransportTimeStepWeight
import Mathlib.Data.Nat.Choose.Sum

/-! Iterate the physical time-transport recurrence with the total grade
bounded. The budget for a label time jet drops by exactly one at each
step, and the derivative weight absorbs one spatial order. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 26000000 in
theorem exists_profile_transport_finiteMixedGrades_le_weight : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
      {ν : Measure X} {p : ℝ≥0∞} (_hp : 1 ≤ p) {T : ℝ} (_hT : 0 < T)
      {O : Set (Space × ℝ)} (hO : IsOpen O) (label : X → Space × ℝ)
      (hLabel : Continuous label) (hIn : ∀ x, label x ∈ O)
      (u : ℕ → ℝ × (Space × ℝ) → E) (A : ℝ × (Space × ℝ) → (Space × ℝ))
      (N : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) {a R θ C H : ℝ},
      0 ≤ a → 1 ≤ R → 0 < θ → θ ≤ 1 → 0 ≤ C → 0 ≤ H →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ O
      let P (z : ℝ × (Space × ℝ)) := (ContinuousLinearMap.apply ℝ E) (A z)
      (∀ j ≤ N, ContDiffOn ℝ ∞ (u j) S) → ContDiffOn ℝ ∞ A S →
      (∀ j < N, EqOn (u (j+1)) (fun z => derivWithin (fun s => u j (s,z.2)) I z.1 -
        P z (fderiv ℝ (fun x => u j (z.1,x)) z.2)) S) →
      let bJ (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun r => P (r,x)) I t
      let uJ (j k : ℕ) (x : Space × ℝ) := iteratedDerivWithin k (fun r => u j (r,x)) I t
      let J (j k m : ℕ) (x : X) := q • orderedWordJet transverseLabelAngleAxis (uJ j k) (label x) m
      (∀ k < N, ∀ m x, ‖orderedWordJet transverseLabelAngleAxis (bJ k) (label x) m‖ ≤ C*weight m a R) →
      (∀ k ≤ N, ∀ m, MemLp (J 0 k m) p ν ∧ lpNorm (J 0 k m) p ν ≤ H*weight m a R) →
      let aJ : ℕ → ℝ := Nat.rec a (fun _ b => b+θ*(1+b))
      let rJ : ℕ → ℝ := Nat.rec R (fun _ r => 8*r)
      let K (j : ℕ) := 4*rJ j*Real.exp (Cshift*(1+aJ j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec H (fun j h => h*(1+(2:ℝ)^N*(3*C*K j)))
      ∀ j k, j+k ≤ N → ∀ m, MemLp (J j k m) p ν ∧
        lpNorm (J j k m) p ν ≤ HJ j*weight m (aJ j) (rJ j) := by
  obtain ⟨Cshift,hCshift,hStep⟩ := exists_profile_transport_timeStep_le_weight (E := E)
  refine ⟨Cshift,hCshift,?_⟩
  intro X _ _ _ _ ν p hp T hT O hO label hLabel hIn u A N t q a R θ C H ha hR hθ hθ₁ hC hH
    I S P hu hA hEq bJ uJ J hB hBase aJ rJ K HJ
  have hAmono (j : ℕ) : a ≤ aJ j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      change a ≤ aJ j+θ*(1+aJ j)
      have : 0 ≤ aJ j := ha.trans ih
      exact ih.trans (le_add_of_nonneg_right (by positivity))
  have hRmono (j : ℕ) : R ≤ rJ j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      change R ≤ 8*rJ j
      have : 1 ≤ rJ j := hR.trans ih
      linarith
  have hR₀ (j : ℕ) : 0 ≤ rJ j := zero_le_one.trans (hR.trans (hRmono j))
  have hK (j : ℕ) : 0 ≤ K j := by
    have := hR.trans (hRmono j)
    dsimp only [K]
    positivity
  have hHJ (j : ℕ) : 0 ≤ HJ j := by
    induction j with
    | zero => exact hH
    | succ j ih =>
      change 0 ≤ HJ j*(1+(2:ℝ)^N*(3*C*K j))
      exact mul_nonneg ih (by have := hK j; positivity)
  intro j
  induction j with
  | zero => intro k hk m; exact hBase k (by simpa using hk) m
  | succ j ih =>
    intro k hk m
    have hj : j < N := by omega
    have hPrev (l : ℕ) (hl : l ≤ k+1) (m : ℕ) := ih l (by omega) m
    have hMon (m : ℕ) : weight m a R ≤ weight m (aJ (j+1)) (rJ (j+1)) := by
      have h₁ := hAmono (j+1)
      have h₂ := hRmono (j+1)
      have h₃ := hR₀ (j+1)
      unfold weight
      gcongr
    have hBc (l : ℕ) (hl : l ≤ k) (m : ℕ) (x : X) :
        ‖orderedWordJet transverseLabelAngleAxis (bJ l) (label x) m‖ ≤ C*weight m (aJ (j+1)) (rJ (j+1)) :=
      (hB l (by omega) m x).trans (mul_le_mul_of_nonneg_left (hMon m) hC)
    obtain ⟨hMem,hNorm⟩ := hStep hp hT hO label hLabel hIn (u j) (u (j+1)) A k t q
      (a := aJ j) (R := rJ j) (θ := θ) (fun _ => C) (fun _ => HJ j)
      (ha.trans (hAmono j)) (hR.trans (hRmono j)) hθ hθ₁ (fun _ _ => hC) (fun _ _ => hHJ j)
      (hu j (by omega)) hA (hEq j hj) hBc hPrev m
    refine ⟨hMem,hNorm.trans (mul_le_mul_of_nonneg_right ?_ (by unfold weight; have := hR₀ (j+1); positivity))⟩
    have hChoose : (∑ l ∈ range (k+1), (k.choose l:ℝ)) = (2:ℝ)^k := by
      exact_mod_cast Nat.sum_range_choose k
    have hCst : 0 ≤ 3*C*(K j*HJ j) := by have := hK j; have := hHJ j; positivity
    change HJ j + ∑ l ∈ range (k+1), (k.choose l:ℝ)*(3*C*(K j*HJ j)) ≤ HJ (j+1)
    rw [← sum_mul,hChoose]
    have hPow : (2:ℝ)^k ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ HJ j+(2:ℝ)^N*(3*C*(K j*HJ j)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hPow hCst)
      _ = HJ (j+1) := by change _ = HJ j*(1+(2:ℝ)^N*(3*C*K j)); ring

end ChaplyginBlowup.Ray
