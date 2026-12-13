import ChaplyginBlowup.ManuscriptPacketFrequencyPayment

/-! Fix the physical derivative order and the loss in the exact
correction before choosing the truncation and the new frequency. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem manuscriptPacket_cutoff_pays_exactCorrection {C : ℝ} (hC : 0 ≤ C)
    (q bStar bLin : ℕ) :
    let b := max (q+6) (max (bStar+6) (bLin+10))
    let D := (1+(Real.log 2)⁻¹)*C
    let Nmin := max 6 (max ⌈D⌉₊ (⌈D⌉₊+q+20))
    q+6 ≤ b ∧ bStar+6 ≤ b ∧ bLin+10 ≤ b ∧ 0 ≤ D ∧
    ∀ N ≥ Nmin, 6 ≤ N ∧ D+(q:ℝ)+20 ≤ N ∧ ∀ freq : ℝ, 2 ≤ freq →
      let G := 1+Real.log freq
      C*G ≤ (N:ℝ)*Real.log freq ∧
      Real.exp (-((N:ℝ)*Real.log freq)+C*G) ≤ freq^(-(N:ℝ)+D) := by
  intro b D Nmin
  have hLog := Real.log_nonneg one_le_two
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),hD,?_⟩
  intro N hN
  have hSix : 6 ≤ N := (le_max_left _ _).trans hN
  have hNC : ⌈D⌉₊ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hGap : ⌈D⌉₊+q+20 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hCN : D ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNC)
  have hGap' : (⌈D⌉₊:ℝ)+(q:ℝ)+20 ≤ N := by exact_mod_cast hGap
  refine ⟨hSix,(add_le_add (add_le_add (Nat.le_ceil D) le_rfl) le_rfl).trans hGap',?_⟩
  intro freq hf
  exact packetCorrectionFrequency_payment hC le_rfl N hCN hf

end ChaplyginBlowup.Acoustic
