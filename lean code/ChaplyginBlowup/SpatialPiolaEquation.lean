import ChaplyginBlowup.SlabSpatialPiolaProjection
import ChaplyginBlowup.SlabSpatialTimeIntegral
import ChaplyginBlowup.FixedProjectionHighOrderOperators

/-! Transfer the actual Piola equation and its coercivity to the spatial Sobolev setting. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Variational

open Acoustic TimeSobolev

set_option maxHeartbeats 4400000 in
/-- The same operator and the same solution in the spatial Bochner presentation
have the differentiated equation whenever their actual commutators are controlled. -/
theorem exists_spatialPiolaWeakDerivatives {T : ℝ} (hT : 0 < T)
    (A : SlabEndomorphism T)
    (B : List Space → HilbertSpatialL2 (TimeL2 T Space) →L[ℝ] HilbertSpatialL2 (TimeL2 T Space))
    (hB₀ : ∀ y : TimeL2 T SpatialL2, B [] (slabSpatialSlices T y) = slabSpatialSlices T (A y))
    (n : ℕ)
    (hDiff : ∀ l : List Space, l.length < n → ∀ e : Space,
      ∃ D : ℝ, 0 ≤ D ∧
        (∀ h ∈ Ioc (0 : ℝ) 1, ∀ u : HilbertSpatialL2 (TimeL2 T Space),
          ‖spatialDifferenceCommutator e h (B l) u‖ ≤ D * ‖u‖) ∧
        ∀ u : HilbertSpatialL2 (TimeL2 T Space), Tendsto
          (fun i => spatialDifferenceCommutator e (differenceStep i) (B l) u) atTop (𝓝 (B (e :: l) u)))
    {κ : ℝ} (hκ : 0 < κ)
    (hCo : ∀ y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal, κ * ‖y‖ ^ 2 ≤ ⟪A y,y⟫)
    {y g : TimeL2 T SpatialL2} (hy : y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal)
    (hEq : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (A y) =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection g)
    (d : List Space → HilbertSpatialL2 (TimeL2 T Space))
    (hd₀ : d [] = slabSpatialSlices T g) (hd : HasSpatialWeakDerivativesTo n d) :
    let W := slabSpatialPiolaSubspace hT
    ∃ u : List Space → HilbertSpatialL2 (TimeL2 T Space), u [] = slabSpatialSlices T y ∧
      HasSpatialWeakDerivativesTo n u ∧ ∀ l : List Space, l.length ≤ n →
        let G := d l - spatialWeakCommutator B u l
        u l ∈ W ∧ W.starProjection (B [] (u l)) = W.starProjection G ∧
          κ * ‖u l‖ ≤ ‖W.starProjection G‖ := by
  intro W
  let E := slabSpatialSlices T
  let V := meanZeroTimeSubspace hT.le PiolaSolenoidal
  have hW : E y ∈ W := by
    apply (mem_slabSpatialPiolaSubspace hT (E y)).mpr
    rw [E.symm_apply_apply]
    exact hy
  have hCo' (q : HilbertSpatialL2 (TimeL2 T Space)) (hq : q ∈ W) : κ * ‖q‖ ^ 2 ≤ ⟪B [] q,q⟫ := by
    obtain ⟨v,rfl⟩ := E.surjective q
    have hv : v ∈ V := by
      have he := (mem_slabSpatialPiolaSubspace hT (E v)).mp hq
      rwa [E.symm_apply_apply] at he
    rw [hB₀ v,E.norm_map,E.inner_map_map]
    exact hCo v hv
  have he : W.starProjection (B [] (E y)) = W.starProjection (d []) := by
    rw [hB₀ y,hd₀,← slabSpatialPiolaSubspace_starProjection hT,← slabSpatialPiolaSubspace_starProjection hT,hEq]
  exact exists_fixedProjection_spatialWeakDerivatives_of_commutators n W
    (slabSpatialPiola_projection_translate hT) B hDiff hκ hCo' d hd hW he

end ChaplyginBlowup.Variational
