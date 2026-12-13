import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement
import ChaplyginBlowup.CoupledEnergyRepresentation

/-! The same weak solution on the original physical background. -/
noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem IsWeakChaplyginPair.of_closed_background_eqOn {T : ℝ} {C c f g p : SpaceTime → ℝ}
    {V v F w : SpaceTime → Space} (h : IsWeakChaplyginPair T C V f F p w)
    (hC : EqOn C c (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hV : EqOn V v (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hf : f =ᵐ[slabVolume T] g) : IsWeakChaplyginPair T c v g F p w := by
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hs : O ⊆ Icc (0:ℝ) T ×ˢ (univ : Set Space) := prod_mono Ioo_subset_Icc_self Subset.rfl
  obtain ⟨hDc,_,hJac,_,_,_,_⟩ := physical_coefficients_eqOn_of_closed_background hC hV
  have hc := hC.mono hs
  have hv := hV.mono hs
  have hDiv : EqOn (spatialDivergence V) (spatialDivergence v) O := by
    intro z hz
    simp only [spatialDivergence,eq_spatial_slice_of_eqOn hv hz.1]
  constructor
  · apply h.1.congr_slab EventuallyEq.rfl
    · rw [← slabVolume_eq_prod]
      exact ae_slab_of_forall_interior fun z hz => by simp only [hc hz,hv hz]
    · rw [← slabVolume_eq_prod]
      filter_upwards [hf,ae_slab_of_forall_interior (P := fun z => z ∈ O) (fun _ hz => hz)] with z he hz
      simp only [he,hDiv hz,materialDerivative,hDc hz,hv hz,hc hz]
  · intro φ
    have hl : (∫ z, ⟪w z,transportTest v φ z⟫ ∂slabVolume T) =
        ∫ z, ⟪w z,transportTest V φ z⟫ ∂slabVolume T := by
      apply integral_congr_ae
      exact ae_slab_of_forall_interior fun z hz => by simp only [transportTest,materialDerivative,hv hz,hDiv hz]
    rw [hl,h.2 φ]
    apply integral_congr_ae
    exact ae_slab_of_forall_interior fun z hz => by simp only [hJac hz,hc hz]

end ChaplyginBlowup.Acoustic
