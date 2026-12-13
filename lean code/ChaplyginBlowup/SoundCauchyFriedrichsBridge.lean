import ChaplyginBlowup.SoundCauchyRegularisation
import ChaplyginBlowup.SoundFriedrichs
import ChaplyginBlowup.ClosedIntervalDerivExtension

/-! The Hilbert multiplication and Hölder realizations give exactly the
same double spatial mollification of the Chaplygin equation. -/

noncomputable section

open Set Filter MeasureTheory

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

theorem soundMollifiedFlux_eq_sum_friedrichs (n : ℕ) (u : H) :
    soundMollifiedFlux n u = ∑ i : Fin 3, soundFriedrichsDirection n i u := by
  unfold soundMollifiedFlux
  apply Finset.sum_congr rfl
  intro i _
  have he : spatialMollifierJet n [axis i] u = spatialMollifierDerivative n (axis i) u := by
    have h := spatialMollifierJet_weakDerivative n [] (axis i) u
    rw [spatialMollifierJet_nil] at h
    exact h.unique (spatialMollifier_hasWeakDerivative n (axis i) u)
  rw [he]
  apply Lp.ext
  have hRep := spatialMollifierJetField_ae n [] u
  rw [spatialMollifierJet_nil] at hRep
  filter_upwards [spatialCoefficientL2_ae (soundMollifiedCoefficientField_memLp n i u)
    (spatialMollifierDerivative n (axis i) u),soundFriedrichsDirection_ae n i u,hRep]
    with x h₁ h₂ h₃
  unfold soundMollifiedCoefficient
  rw [h₁,h₂,soundMollifiedCoefficientField,h₃]

theorem exists_soundFriedrichs_path_from_closed_Cauchy {T : ℝ} (hT : 0 < T) (n : ℕ)
    (Y : List Space → ℝ → H)
    (hY : ∀ l t, t ∈ Icc 0 T → HasDerivWithinAt (Y l)
      (spatialMollifierJet n l (soundMollifiedFlux n (Y [] t))) (Icc 0 T) t) :
    ∃ U : ℝ → List Space → H, (∀ l, EqOn (fun t => U t l) (Y l) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, ∀ l, HasDerivAt (fun s => U s l)
        (spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsDirection n i (U t []))) t := by
  choose W hW hD using fun l => exists_derivExtension_Icc hT (hY l)
  refine ⟨fun t l => W l t,hW,fun t ht l => ?_⟩
  change HasDerivAt (W l) (spatialMollifierJet n l
    (∑ i : Fin 3, soundFriedrichsDirection n i (W [] t))) t
  rw [hW [] ht,← soundMollifiedFlux_eq_sum_friedrichs]
  exact hD l t ht

end ChaplyginBlowup.Acoustic
