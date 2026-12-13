import ChaplyginBlowup.SoundCauchyOrderedFlux
import ChaplyginBlowup.SoundCauchyMollifiedEnergy

/-! The differentiated L² energy of the actual regularised solution
uses a single principal coefficient and the true Leibniz commutator. -/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

theorem soundMollifiedCauchyJet_l2_energy_le (n : ℕ) (u : List Space → H)
    (l : List Space) {M : ℝ}
    (hWeak : ∀ j e, IsSpatialWeakDerivative e (u j) (u (e::j))) (hM : 0 ≤ M)
    (hGrad : ∀ x, ‖fderiv ℝ (spatialMollifierJetField n [] (u [])) x‖ ≤ M) :
    let q := u l
    let C := soundMollifiedCommutator n (u []) l
    2*⟪q,spatialMollifierJet n l (soundMollifiedFlux n (u []))⟫ ≤
      (∑ i : Fin 3, ‖soundPrincipal (axis i)‖)*M*‖q‖^2 + 2*‖q‖*‖C‖ := by
  intro q C
  rw [soundMollifiedFlux_jet,soundMollifiedFluxJet_eq_principal_add n u hWeak l,
    map_add,inner_add_right,mul_add]
  apply add_le_add (soundMollifiedPrincipal_l2_energy_le n (u []) q hM hGrad)
  have hC : ⟪q,spatialMollifier n C⟫ ≤ ‖q‖*‖C‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (spatialMollifier_norm_apply_le n C) (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left hC zero_le_two).trans_eq (by ring)

theorem soundMollifiedCauchyJet_energy_derivative {n : ℕ} {Y : List Space → ℝ → H}
    {l : List Space} {t M : ℝ} {I : Set ℝ}
    (hY : HasDerivWithinAt (Y l)
      (spatialMollifierJet n l (soundMollifiedFlux n (Y [] t))) I t)
    (hWeak : ∀ j e, IsSpatialWeakDerivative e (Y j t) (Y (e::j) t))
    (hM : 0 ≤ M)
    (hGrad : ∀ x, ‖fderiv ℝ (spatialMollifierJetField n [] (Y [] t)) x‖ ≤ M) :
    let q := Y l t
    let C := soundMollifiedCommutator n (Y [] t) l
    let rate := 2*⟪q,spatialMollifierJet n l (soundMollifiedFlux n (Y [] t))⟫
    HasDerivWithinAt (fun s => ‖Y l s‖^2) rate I t ∧
      rate ≤ (∑ i : Fin 3, ‖soundPrincipal (axis i)‖)*M*‖q‖^2 + 2*‖q‖*‖C‖ :=
  ⟨hY.norm_sq,soundMollifiedCauchyJet_l2_energy_le n (fun j => Y j t) l hWeak hM hGrad⟩

end ChaplyginBlowup.Acoustic
