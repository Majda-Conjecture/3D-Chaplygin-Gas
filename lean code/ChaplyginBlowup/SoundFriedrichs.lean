import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.SpatialMollifierTop
import ChaplyginBlowup.SpatialAverageWeakDerivative
import ChaplyginBlowup.FriedrichsQuadraticODE
import Mathlib.MeasureTheory.Function.Holder

/-! The physical mollified Chaplygin equations have a bounded linear
part and a genuinely bilinear quadratic part on the actual L² space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre
local notation "L∞" => Lp AcousticFibre (⊤:ℝ≥0∞) (volume : Measure Space)

private def constantSoundState : L∞ :=
  (memLp_top_const soundRest).toLp (fun _ : Space => soundRest)

private def soundCoefficientProduct (i : Fin 3) :
    L∞ →L[ℝ] L² →L[ℝ] L² :=
  (soundPrincipal (axis i)).holderL (volume : Measure Space) ⊤ 2 2

def soundFriedrichsLinear (n : ℕ) : L² →L[ℝ] L² :=
  (spatialMollifier n).comp
    (∑ i : Fin 3, (soundCoefficientProduct i constantSoundState).comp
      (spatialMollifierDerivative n (axis i)))

def soundFriedrichsQuadratic (n : ℕ) : L² →L[ℝ] L² →L[ℝ] L² :=
  (compL ℝ L² L² L² (spatialMollifier n)).comp
    (∑ i : Fin 3, (soundCoefficientProduct i).bilinearComp
      (spatialMollifierTop n) (spatialMollifierDerivative n (axis i)))

def soundFriedrichsDirection (n : ℕ) (i : Fin 3) (u : L²) : L² :=
  soundCoefficientProduct i (constantSoundState+spatialMollifierTop n u)
    (spatialMollifierDerivative n (axis i) u)

/-- The derivative of the actual regularized principal term before
the final mollification. The variation has no constant rest state. -/
def soundFriedrichsLinearDirection (n : ℕ) (i : Fin 3) (u w : L²) : L² :=
  soundCoefficientProduct i (constantSoundState+spatialMollifierTop n u)
      (spatialMollifierDerivative n (axis i) w) +
    soundCoefficientProduct i (spatialMollifierTop n w)
      (spatialMollifierDerivative n (axis i) u)

set_option maxHeartbeats 3500000 in
theorem soundFriedrichsDirection_hasDerivAt (n : ℕ) (i : Fin 3)
    {u : ℝ → L²} {t : ℝ} {w : L²} (h : HasDerivAt u w t) :
    HasDerivAt (fun s => soundFriedrichsDirection n i (u s))
      (soundFriedrichsLinearDirection n i (u t) w) t := by
  let J : L² →L[ℝ] L∞ := spatialMollifierTop n
  let K : L² →L[ℝ] L² := spatialMollifierDerivative n (axis i)
  let B : L∞ →L[ℝ] L² →L[ℝ] L² := soundCoefficientProduct i
  let U (s : ℝ) : L∞ := constantSoundState + J (u s)
  let V (s : ℝ) : L² := K (u s)
  have hJ : HasDerivAt (fun s => J (u s)) (J w) t := J.hasFDerivAt.comp_hasDerivAt t h
  have hU : HasDerivAt U (J w) t := hJ.const_add constantSoundState
  have hV : HasDerivAt V (K w) t := K.hasFDerivAt.comp_hasDerivAt t h
  have hB : HasDerivAt (fun s => B (U s)) (B (J w)) t := B.hasFDerivAt.comp_hasDerivAt t hU
  change HasDerivAt (fun s => B (U s) (V s)) (B (U t) (K w) + B (J w) (V t)) t
  rw [add_comm (B (U t) (K w))]
  exact HasDerivAt.clm_apply hB hV

def soundRestAxisL2 (i : Fin 3) : L² →L[ℝ] L² :=
  (soundPrincipal (axis i) soundRest).compLpL 2 (volume : Measure Space)

private theorem soundCoefficientProduct_rest (i : Fin 3) (w : L²) :
    soundCoefficientProduct i constantSoundState w = soundRestAxisL2 i w := by
  apply Lp.ext
  filter_upwards [
    (soundPrincipal (axis i)).coeFn_holder (r := 2) constantSoundState w,
    (memLp_top_const soundRest).coeFn_toLp,
    (soundPrincipal (axis i) soundRest).coeFn_compLpL w] with x hx hRest hw
  change soundCoefficientProduct i constantSoundState w x = _ at hx
  change constantSoundState x = soundRest at hRest
  change soundRestAxisL2 i w x = _ at hw
  exact hx.trans (by rw [hRest,hw])

theorem soundFriedrichsDirection_scaling (n : ℕ) (i : Fin 3) (u : L²) (μ : ℝ) :
    soundFriedrichsDirection n i (μ • u) =
      μ^2 • soundFriedrichsDirection n i u +
        (μ-μ^2) • soundRestAxisL2 i (spatialMollifierDerivative n (axis i) u) := by
  simp only [soundFriedrichsDirection,map_smul,map_add,add_apply,smul_apply,smul_add,
    smul_smul,soundCoefficientProduct_rest]
  module

theorem soundFriedrichsLinearDirection_eq_oddDifference (n : ℕ) (i : Fin 3) (u w : L²) :
    soundFriedrichsLinearDirection n i u w =
      (1/2:ℝ) • (soundFriedrichsDirection n i (u+w)-soundFriedrichsDirection n i (u-w)) := by
  simp only [soundFriedrichsLinearDirection,soundFriedrichsDirection,map_add,map_sub,add_apply,sub_apply]
  module

theorem soundFriedrichsDirection_ae (n : ℕ) (i : Fin 3) (u : L²) :
    (soundFriedrichsDirection n i u : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPrincipal (axis i) (soundRest+spatialMollifier n u x)
        (spatialMollifierDerivative n (axis i) u x) := by
  let Z := constantSoundState+spatialMollifierTop n u
  let d := spatialMollifierDerivative n (axis i) u
  have h₀ : (constantSoundState : Space → AcousticFibre) =ᵐ[volume] fun _ => soundRest :=
    (memLp_top_const soundRest).coeFn_toLp
  filter_upwards [(soundPrincipal (axis i)).coeFn_holder (r := 2) Z d,
    Lp.coeFn_add constantSoundState (spatialMollifierTop n u),h₀,spatialMollifierTop_ae n u]
    with x h₁ h₂ h₃ h₄
  change soundFriedrichsDirection n i u x = _ at h₁
  change Z x = _ at h₂
  rw [h₁,h₂,Pi.add_apply,h₃,h₄]

theorem soundFriedrichs_sum_directions (n : ℕ) (u : L²) :
    soundFriedrichsLinear n u+soundFriedrichsQuadratic n u u =
      spatialMollifier n (∑ i : Fin 3, soundFriedrichsDirection n i u) := by
  simp only [soundFriedrichsLinear,soundFriedrichsQuadratic,soundFriedrichsDirection,
    comp_apply,compL_apply,bilinearComp_apply,sum_apply,map_add,add_apply,
    Finset.sum_add_distrib,comp_apply]

def soundFriedrichsClippedDrive (n : ℕ) (R : ℝ) (u : L²) : L² :=
  (∑ i : Fin 3, soundCoefficientProduct i constantSoundState (spatialMollifierDerivative n (axis i) u)) +
    (∑ i : Fin 3, soundCoefficientProduct i (spatialMollifierTop n (radialClip R u))
      (spatialMollifierDerivative n (axis i) (radialClip R u)))

theorem soundFriedrichsClippedDrive_continuous {R : ℝ} (hR : 0 < R) (n : ℕ) :
    Continuous (soundFriedrichsClippedDrive n R) := by
  let h := (radialClip_lipschitz (E := L²) hR).continuous
  unfold soundFriedrichsClippedDrive
  refine (continuous_finsetSum _ fun i _ => (soundCoefficientProduct i constantSoundState).continuous.comp
    (spatialMollifierDerivative n (axis i)).continuous).add
    (continuous_finsetSum _ fun i _ => ?_)
  exact ((soundCoefficientProduct i).continuous.comp ((spatialMollifierTop n).continuous.comp h)).clm_apply
    ((spatialMollifierDerivative n (axis i)).continuous.comp h)

theorem soundFriedrichsClippedDrive_mollifier (n : ℕ) (R : ℝ) (u : L²) :
    truncatedQuadraticField R (soundFriedrichsLinear n) (soundFriedrichsQuadratic n) u =
      spatialMollifier n (soundFriedrichsClippedDrive n R u) := by
  simp only [truncatedQuadraticField,soundFriedrichsLinear,soundFriedrichsQuadratic,soundFriedrichsClippedDrive,
    comp_apply,compL_apply,bilinearComp_apply,sum_apply,map_add]

theorem soundFriedrichsClippedDrive_eq {R : ℝ} (hR : 0 < R) (n : ℕ) (u : L²) (hu : ‖u‖ ≤ R) :
    soundFriedrichsClippedDrive n R u = ∑ i : Fin 3, soundFriedrichsDirection n i u := by
  simp only [soundFriedrichsClippedDrive,radialClip_eq_self hR hu,soundFriedrichsDirection,add_apply,map_add,
    Finset.sum_add_distrib]

theorem exists_soundFriedrichs_approximation {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (n : ℕ) (u₀ : L²) :
    ∃ u : ℝ → L², u 0 = spatialMollifier n u₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt u (truncatedQuadraticField R (soundFriedrichsLinear n)
        (soundFriedrichsQuadratic n) (u t)) t) ∧
      ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R →
        HasDerivAt u (spatialMollifier n (∑ i : Fin 3, soundFriedrichsDirection n i (u t))) t := by
  obtain ⟨u,h₀,hu,hD⟩ := exists_truncatedQuadraticEvolution hT hR (soundFriedrichsLinear n)
    (soundFriedrichsQuadratic n) (spatialMollifier n u₀)
  refine ⟨u,h₀,hu,fun t ht hr => ?_⟩
  simpa only [soundFriedrichs_sum_directions] using hD t ht hr

end ChaplyginBlowup.Acoustic
