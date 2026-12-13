import ChaplyginBlowup.AcousticMollifiedForcing
import ChaplyginBlowup.AcousticKineticNorm

/-! The two actual acoustic fluxes act on the same Hilbert energy pair. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

/-- The scalar potential flux and the vector pressure flux, in energy-pair order. -/
def acousticFluxPairMap (c : ℝ) (v : Space) :
    WithLp 2 (ℝ × Space) →L[ℝ] WithLp 2 (ℝ × Space) :=
  energyPairMap.comp (((scalarFluxMap c v).prod (vectorFluxMap c v)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toContinuousLinearMap)

theorem acousticFluxPairMap_apply (c p : ℝ) (v q : Space) :
    acousticFluxPairMap c v (energyPairMap (p,q)) =
      energyPairMap (scalarFlux c v q p,vectorFlux c v q p) := rfl

/-- Pairing the two fluxes preserves exactly the regularity of the prescribed coefficients. -/
theorem acousticFluxPairMap_contDiff {k : ℕ∞ω} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ k c) (hnc : ∀ z, c z ≠ 0) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun z => acousticFluxPairMap (c z) (v z)) := by
  let P : (((ℝ × Space) →L[ℝ] ℝ) × ((ℝ × Space) →L[ℝ] Space)) ≃L[ℝ]
      ((ℝ × Space) →L[ℝ] (ℝ × Space)) := ContinuousLinearMap.prodL ℝ
  have hP : ContDiff ℝ k (fun z => (scalarFluxMap (c z) (v z)).prod (vectorFluxMap (c z) (v z))) :=
    P.toContinuousLinearMap.contDiff.comp
      ((scalarFluxMap_contDiff hc hv).prodMk (vectorFluxMap_contDiff hc hnc hv))
  exact (contDiff_const (c := energyPairMap)).clm_comp
    (hP.clm_comp (contDiff_const (c := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toContinuousLinearMap)))

end ChaplyginBlowup.Acoustic
