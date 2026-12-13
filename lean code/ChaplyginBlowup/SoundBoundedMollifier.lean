import ChaplyginBlowup.SpatialMollifierJetFields
import ChaplyginBlowup.SoundJetFormula
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The actual spatial convolution as a continuous linear map from the
energy Hilbert space to bounded continuous physical fields. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

def soundMollifiedField (n : ℕ) (u : List Space → L²) (l : List Space) : Space → AcousticFibre :=
  spatialMollifierJetField n [] (u l)

theorem soundMollifiedField_fderiv (n : ℕ) (u : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) (l : List Space) (a x : Space) :
    fderiv ℝ (soundMollifiedField n u l) x a = soundMollifiedField n u (a::l) x := by
  rw [soundMollifiedField,spatialMollifierJetField_fderiv]
  have he := spatialMollifierJetField_of_weakDerivatives n [a] (fun j => u (j++l))
    (fun j e => hu (j++l) e)
  exact congrFun he x

theorem soundMollifiedField_ae (n : ℕ) (u : List Space → L²) (l : List Space) :
    (spatialMollifier n (u l) : Space → AcousticFibre) =ᵐ[volume] soundMollifiedField n u l := by
  simpa only [soundMollifiedField,spatialMollifierJet_nil] using spatialMollifierJetField_ae n [] (u l)

set_option maxHeartbeats 7200000 in
def soundBoundedMollifier (n : ℕ) : L² →L[ℝ] Cᵇ := by
  let J := spatialMollifier n (K := AcousticFibre)
  let f (u : L²) := spatialMollifierJetField n [] u
  let K := lpNorm (spatialMollifierJetKernel n []) 2 (volume : Measure Space)
  have hC (u : L²) : Continuous (f u) := (spatialMollifierJetField_smooth n [] u).continuous
  have hR (u : L²) : (J u : Space → AcousticFibre) =ᵐ[volume] f u := by
    simpa only [J,spatialMollifierJet_nil] using spatialMollifierJetField_ae n [] u
  have hB (u : L²) (x : Space) : ‖f u x‖ ≤ K*‖u‖ :=
    spatialMollifierJetField_norm_le n [] u x
  let F (u : L²) : Cᵇ := BoundedContinuousFunction.ofNormedAddCommGroup
    (f u) (hC u) (K*‖u‖) (hB u)
  have hAdd (u v : L²) : F (u+v) = F u+F v := by
    apply BoundedContinuousFunction.ext
    intro x
    change f (u+v) x = f u x+f v x
    have hJ : (J (u+v) : Space → AcousticFibre) =ᵐ[volume] fun y => J u y+J v y := by
      rw [map_add]
      exact Lp.coeFn_add (J u) (J v)
    have hAe : f (u+v) =ᵐ[(volume : Measure Space)] f u+f v := by
      filter_upwards [hR (u+v),hR u,hR v,hJ] with y hy hu hv he
      simp only [Pi.add_apply]
      rw [← hy,← hu,← hv,he]
    exact congrFun (Measure.eq_of_ae_eq hAe (hC _) ((hC u).add (hC v))) x
  have hSmul (r : ℝ) (u : L²) : F (r • u) = r • F u := by
    apply BoundedContinuousFunction.ext
    intro x
    change f (r • u) x = r • f u x
    have hJ : (J (r • u) : Space → AcousticFibre) =ᵐ[volume] fun y => r • J u y := by
      rw [map_smul]
      exact Lp.coeFn_smul r (J u)
    have hAe : f (r • u) =ᵐ[(volume : Measure Space)] r • f u := by
      filter_upwards [hR (r • u),hR u,hJ] with y hy hu he
      simp only [Pi.smul_apply]
      rw [← hy,← hu,he]
    exact congrFun (Measure.eq_of_ae_eq hAe (hC _) ((hC u).const_smul _)) x
  exact LinearMap.mkContinuous
    { toFun := F, map_add' := hAdd, map_smul' := hSmul } K (fun u =>
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hC u)
        (mul_nonneg lpNorm_nonneg (norm_nonneg _)) (hB u))

theorem soundBoundedMollifier_apply (n : ℕ) (u : L²) (x : Space) :
    soundBoundedMollifier n u x = spatialMollifierJetField n [] u x := rfl

theorem soundBoundedMollifier_ae (n : ℕ) (u : L²) :
    (spatialMollifier n u : Space → AcousticFibre) =ᵐ[volume] soundBoundedMollifier n u := by
  simpa only [spatialMollifierJet_nil,show (soundBoundedMollifier n u : Space → AcousticFibre) =
    spatialMollifierJetField n [] u from rfl] using spatialMollifierJetField_ae n [] u

theorem hasFDerivAt_soundMollifiedTrajectory (n : ℕ) (u : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l)))
    (l : List (Fin 3)) (x : Space) :
    HasFDerivAt (soundBoundedMollifier n (u (l.map axis)) : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => soundBoundedMollifier n (u ((i::l).map axis)) x)) x := by
  let F : Space → AcousticFibre := soundBoundedMollifier n (u (l.map axis))
  have hF : DifferentiableAt ℝ F x :=
    (spatialMollifierJetField_smooth n [] (u (l.map axis))).differentiable (by simp) x
  have he : fderiv ℝ F x =
      soundSpatialDifferential (fun i => soundBoundedMollifier n (u ((i::l).map axis)) x) := by
    apply soundSpatialDifferential_eq_of_axes
    intro i
    exact soundMollifiedField_fderiv n u hu (l.map axis) (axis i) x
  exact he ▸ hF.hasFDerivAt

end ChaplyginBlowup.Acoustic
