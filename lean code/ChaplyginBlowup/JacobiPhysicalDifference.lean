import ChaplyginBlowup.JacobiOrdinaryKinematics

/-! Transport the difference of two displacement solutions without
selecting a new physical representative of either velocity. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem normalisedJacobi_eq_of_pullback {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    {f : MassSlabL2 T ρ} {y : TimeL2 T SpatialL2}
    (hy : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      y t a = pullNormalised X ρ f (t,a)) : L f = y := by
  apply Lp.ext
  filter_upwards [hL f,hy] with t hf ht
  apply Lp.ext
  filter_upwards [hf,ht] with a hfa hta
  exact hfa.trans hta.symm

set_option maxHeartbeats 3600000 in
def PhysicalJacobiKinematics.sub {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    {η θ dη dθ : TimeL2 T SpatialL2} {u w : MassSlabL2 T ρ}
    (Z : PhysicalJacobiKinematics X v ρ η dη u) (W : PhysicalJacobiKinematics X v ρ θ dθ w) :
    PhysicalJacobiKinematics X v ρ (η-θ) (dη-dθ) (u-w) := by
  have hξ : L (Z.ξ-W.ξ) = η-θ := by
    rw [map_sub,normalisedJacobi_eq_of_pullback L hL Z.ξ_pullback,
      normalisedJacobi_eq_of_pullback L hL W.ξ_pullback]
  have hDξ : L (Z.Dξ-W.Dξ) = dη-dθ := by
    rw [map_sub,normalisedJacobi_eq_of_pullback L hL Z.Dξ_pullback,
      normalisedJacobi_eq_of_pullback L hL W.Dξ_pullback]
  refine ⟨Z.ξ-W.ξ,Z.Dξ-W.Dξ,?_,?_,?_,?_,?_⟩
  · rw [← hξ,L.norm_map]
  · rw [← hDξ,L.norm_map]
  · simpa only [hξ] using hL (Z.ξ-W.ξ)
  · simpa only [hDξ] using hL (Z.Dξ-W.Dξ)
  · filter_upwards [Z.velocity_ae,W.velocity_ae,Lp.coeFn_sub u w,Lp.coeFn_sub Z.ξ W.ξ,
      Lp.coeFn_sub Z.Dξ W.Dξ] with z hz hw hu hξ hDξ
    simp only [hu,hξ,hDξ,Pi.sub_apply,map_sub,hz,hw]
    abel

end ChaplyginBlowup.Acoustic
