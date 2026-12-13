import ChaplyginBlowup.SoundPhysicalRHSPath
import ChaplyginBlowup.SoundBoundedMollifier

/-! The differentiated Cauchy approximations converge to the actual
L² time derivative of the same physical solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 3200000 in
private theorem tendsto_spatialMollifier_of_tendsto {u : ℕ → L²} {v : L²}
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => spatialMollifier n (u n)) atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hBd (n : ℕ) : ‖spatialMollifier n (u n)-v‖ ≤
      ‖u n-v‖+‖spatialMollifier n v-v‖ := by
    let J : L² →L[ℝ] L² := spatialMollifier n
    have hJ : ‖J (u n-v)‖ ≤ ‖u n-v‖ := calc
      _ ≤ ‖J‖*‖u n-v‖ := J.le_opNorm _
      _ ≤ (1:ℝ)*‖u n-v‖ := mul_le_mul_of_nonneg_right
        (spatialMollifier_norm_le (K := AcousticFibre) n) (norm_nonneg _)
      _ = _ := one_mul _
    change ‖J (u n)-v‖ ≤ ‖u n-v‖+‖J v-v‖
    rw [show J (u n)-v = J (u n-v)+(J v-v) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add hJ le_rfl)
  have h₀ : Tendsto (fun n => ‖u n-v‖+‖spatialMollifier n v-v‖) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp h).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (spatialMollifier_tendsto v))
  exact squeeze_zero (fun _ => norm_nonneg _) hBd h₀

set_option maxHeartbeats 8400000 in
theorem soundMollifiedCauchy_timeJet_tendsto {T : ℝ}
    (U : ℕ → List Space → ℝ → L²)
    (Z : List (Fin 3) → TimeSobolev.Trace T Cᵇ) (V : List (Fin 3) → TimeSobolev.Trace T L²)
    (hU : ∀ n t l e, IsSpatialWeakDerivative e (U n l t) (U n (e::l) t))
    (hV : ∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t)
    (hZ : ∀ l (t : Icc (0:ℝ) T), Tendsto
      (fun n => soundBoundedMollifier n (U n (l.map axis) t)) atTop (𝓝 (Z l t)))
    (hL2 : ∀ l (t : Icc (0:ℝ) T), Tendsto
      (fun n => spatialMollifier n (U n (l.map axis) t)) atTop (𝓝 (V l t)))
    (D : List (Fin 3) → TimeSobolev.Trace T L²)
    (hD : ∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
      fun x => soundPhysicalRHS l (fun j => Z j t x))
    (l : List (Fin 3)) (t : Icc (0:ℝ) T) :
    Tendsto (fun n => spatialMollifierJet n (l.map axis) (soundMollifiedFlux n (U n [] t)))
      atTop (𝓝 (D l t)) := by
  let z (n : ℕ) (j : List (Fin 3)) := soundBoundedMollifier n (U n (j.map axis) t)
  let v (n : ℕ) (j : List (Fin 3)) := spatialMollifier n (U n (j.map axis) t)
  let F (n : ℕ) := soundMollifiedFluxJet n (U n [] t) (l.map axis)
  have hApprox (n : ℕ) : F n = soundPhysicalRHS_L2 l (z n) (v n) :=
    Lp.ext ((soundMollifiedFluxJet_ae_physical n (fun l => U n l t) (hU n t) l).trans
      (soundPhysicalRHS_L2_ae l (z n) (v n)
        (fun j => soundBoundedMollifier_ae n (U n (j.map axis) t))).symm)
  have hExact : D l t = soundPhysicalRHS_L2 l (fun j => Z j t) (fun j => V j t) :=
    Lp.ext ((hD l t).trans (soundPhysicalRHS_L2_ae l _ _ (fun j => hV j t)).symm)
  have hF : Tendsto F atTop (𝓝 (D l t)) := by
    rw [hExact]
    exact (tendsto_soundPhysicalRHS_L2 l z v _ _ (fun j => hZ j t) (fun j => hL2 j t)).congr'
      (Eventually.of_forall fun n => (hApprox n).symm)
  exact (tendsto_spatialMollifier_of_tendsto hF).congr' (Eventually.of_forall fun n =>
    (soundMollifiedFlux_jet n (U n [] t) (l.map axis)).symm)

end ChaplyginBlowup.Acoustic
