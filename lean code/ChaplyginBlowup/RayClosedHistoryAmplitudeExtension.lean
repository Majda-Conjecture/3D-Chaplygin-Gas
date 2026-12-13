import ChaplyginBlowup.RayForwardEvolution
import ChaplyginBlowup.ClosedIntervalDerivExtension

/-! Continue the history amplitude across the activation time using
the same material covector on the full closed particle interval. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

theorem extend_amplitude_from_history_of_closed_rates {L S : ℝ} (hL : 0 < L) (hLS : L ≤ S)
    {M : ℝ → Space →L[ℝ] Space} {m past : ℝ → Space}
    (hM : ContinuousOn M (Icc 0 S))
    (hm : ∀ t ∈ Icc 0 S, HasDerivWithinAt m (-((M t).adjoint (m t))) (Icc 0 S) t)
    (nonzero : ∀ t ∈ Icc 0 S, m t ≠ 0)
    (rate : ∀ t ∈ Icc 0 L, HasDerivAt past (amplitudeRhs (M t) (m t) (past t)) t)
    (tangent : ∀ t ∈ Icc 0 L, ⟪m t,past t⟫_ℝ = 0) :
    ∃ u : ℝ → Space, EqOn u past (Icc 0 L) ∧
      (∀ t ∈ Icc 0 S, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t) ∧
      ∀ t ∈ Icc 0 S, ⟪m t,u t⟫_ℝ = 0 := by
  obtain ⟨n,same,rates⟩ := exists_derivExtension_Icc (hL.trans_le hLS) hm
  have inside : Icc (0:ℝ) L ⊆ Icc 0 S := Icc_subset_Icc_right hLS
  obtain ⟨u,old,du,orth⟩ := extend_amplitude_from_history (show L ∈ Icc 0 S from ⟨hL.le,hLS⟩) hM
    (fun t ht => by rw [same ht]; exact rates t ht)
    (fun t ht => same ht ▸ nonzero t ht)
    (fun t ht => by rw [same (inside ht)]; exact rate t ht)
    (fun t ht => by rw [same (inside ht)]; exact tangent t ht)
  exact ⟨u,old,fun t ht => by simpa only [same ht] using du t ht,
    fun t ht => by simpa only [same ht] using orth t ht⟩

end ChaplyginBlowup.Ray
