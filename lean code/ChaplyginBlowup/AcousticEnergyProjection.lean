import ChaplyginBlowup.AcousticGradientConstraint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Orthogonal projection of acoustic energy acts only on the velocity component. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

local notation "L²s" => Lp ℝ 2 (volume : Measure Space)

def acousticScalarInsert : L²s →L[ℝ] EnergySpace :=
  (energyPairMap.comp (inl ℝ ℝ Space)).compLpL 2 (volume : Measure Space)

def acousticVectorInsert : SpatialL2 →L[ℝ] EnergySpace :=
  (energyPairMap.comp (inr ℝ ℝ Space)).compLpL 2 (volume : Measure Space)

theorem acousticScalarL2_ae (u : EnergySpace) :
    acousticScalarL2 u =ᵐ[volume] fun x => (WithLp.ofLp (u x)).1 :=
  (WithLp.fstL 2 ℝ ℝ Space).coeFn_compLpL u

theorem acousticVectorL2_ae (u : EnergySpace) :
    acousticVectorL2 u =ᵐ[volume] fun x => (WithLp.ofLp (u x)).2 :=
  (WithLp.sndL 2 ℝ ℝ Space).coeFn_compLpL u

theorem acousticScalarInsert_ae (a : L²s) :
    acousticScalarInsert a =ᵐ[volume] fun x => energyPairMap (a x,0) :=
  (energyPairMap.comp (inl ℝ ℝ Space)).coeFn_compLpL a

theorem acousticVectorInsert_ae (b : SpatialL2) :
    acousticVectorInsert b =ᵐ[volume] fun x => energyPairMap (0,b x) :=
  (energyPairMap.comp (inr ℝ ℝ Space)).coeFn_compLpL b

theorem acousticScalarL2_insert (a : L²s) (b : SpatialL2) :
    acousticScalarL2 (acousticScalarInsert a + acousticVectorInsert b) = a := by
  apply Lp.ext
  filter_upwards [acousticScalarL2_ae (acousticScalarInsert a + acousticVectorInsert b),
    Lp.coeFn_add (acousticScalarInsert a) (acousticVectorInsert b),
    acousticScalarInsert_ae a,acousticVectorInsert_ae b] with x h₀ h₁ h₂ h₃
  rw [h₀,h₁,Pi.add_apply,h₂,h₃]
  change a x + 0 = a x
  exact add_zero _

theorem acousticVectorL2_insert (a : L²s) (b : SpatialL2) :
    acousticVectorL2 (acousticScalarInsert a + acousticVectorInsert b) = b := by
  apply Lp.ext
  filter_upwards [acousticVectorL2_ae (acousticScalarInsert a + acousticVectorInsert b),
    Lp.coeFn_add (acousticScalarInsert a) (acousticVectorInsert b),
    acousticScalarInsert_ae a,acousticVectorInsert_ae b] with x h₀ h₁ h₂ h₃
  rw [h₀,h₁,Pi.add_apply,h₂,h₃]
  change 0 + b x = b x
  exact zero_add _

set_option maxHeartbeats 1500000 in
theorem acoustic_inner_split (u v : EnergySpace) :
    ⟪u,v⟫ = ⟪acousticScalarL2 u,acousticScalarL2 v⟫ + ⟪acousticVectorL2 u,acousticVectorL2 v⟫ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_add
    (L2.integrable_inner (𝕜 := ℝ) (acousticScalarL2 u) (acousticScalarL2 v))
    (L2.integrable_inner (𝕜 := ℝ) (acousticVectorL2 u) (acousticVectorL2 v))]
  apply integral_congr_ae
  filter_upwards [acousticScalarL2_ae u,acousticScalarL2_ae v,acousticVectorL2_ae u,
    acousticVectorL2_ae v] with x h₀ h₁ h₂ h₃
  rw [h₀,h₁,h₂,h₃,WithLp.prod_inner_apply]

set_option maxHeartbeats 1500000 in
theorem acousticGradientProjection_split (u : EnergySpace) :
    AcousticGradientConstraint.starProjection u =
      acousticScalarInsert (acousticScalarL2 u) +
        acousticVectorInsert (projection volume (acousticVectorL2 u)) := by
  let v := acousticScalarInsert (acousticScalarL2 u) +
    acousticVectorInsert (projection volume (acousticVectorL2 u))
  have hs : acousticScalarL2 v = acousticScalarL2 u := acousticScalarL2_insert _ _
  have hv : acousticVectorL2 v = projection volume (acousticVectorL2 u) := acousticVectorL2_insert _ _
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (mem_acousticGradientConstraint_iff v).2 (hv.symm ▸ projection_mem _)
  · intro w hw
    have hgw := (mem_acousticGradientConstraint_iff w).1 hw
    rw [acoustic_inner_split,map_sub,map_sub,hs,hv,sub_self,inner_zero_left,zero_add]
    exact (gradientSpace volume).starProjection_inner_eq_zero _ _ hgw

theorem acousticScalarL2_project (u : EnergySpace) :
    acousticScalarL2 (AcousticGradientConstraint.starProjection u) = acousticScalarL2 u := by
  rw [acousticGradientProjection_split,acousticScalarL2_insert]

theorem acousticVectorL2_project (u : EnergySpace) :
    acousticVectorL2 (AcousticGradientConstraint.starProjection u) =
      projection volume (acousticVectorL2 u) := by
  rw [acousticGradientProjection_split,acousticVectorL2_insert]

end ChaplyginBlowup.Acoustic
