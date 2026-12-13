import ChaplyginBlowup.SoundMeanEnergy
import ChaplyginBlowup.SeedGevreyWordBudget
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! The actual lower matrix in the seed mean equation is linear in the
spatial gradient. Its factorial bound therefore costs one spatial jet. -/

noncomputable section

open Set Finset ContinuousLinearMap MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Seed

theorem sound_meanPrincipal_positiveJet_eq (Z : Space → AcousticFibre) (hZ : ContDiff ℝ ∞ Z)
    (rest : AcousticFibre) (i : Fin 3) (l : List (Fin 3)) (hl : l ≠ []) (x : Space) :
    orderedDerivative (l.map axis) (soundPrincipal (axis i) ∘ (fun y => rest+Z y)) x =
      soundPrincipal (axis i) (orderedDerivative (l.map axis) Z x) := by
  have hRest : ContDiffOn ℝ ∞ (fun _ : Space => rest) univ := contDiffOn_const
  have h := orderedDerivative_add isOpen_univ (l.map axis) hRest hZ.contDiffOn (mem_univ x)
  have hWord : l.map axis ≠ [] := by intro hn; exact hl (List.map_eq_nil_iff.mp hn)
  rw [orderedDerivative_map isOpen_univ _ (soundPrincipal (axis i))
    ((contDiff_const.add hZ).contDiffOn) (mem_univ x),Function.comp_apply,h]
  change soundPrincipal (axis i) (orderedDerivative (l.map axis) (fun _ : Space => rest) x+
    orderedDerivative (l.map axis) Z x) = _
  rw [orderedDerivative_const_nonempty rest (l.map axis) hWord,Pi.zero_apply,zero_add]

theorem norm_soundCoefficientOnSpatialL2_le_of_ae
    (U : HilbertSpatialL2 AcousticFibre →L[ℝ] HilbertSpatialL2 AcousticFibre)
    (A : Space → AcousticFibre →L[ℝ] AcousticFibre) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ‖A x‖ ≤ C)
    (hU : ∀ u : HilbertSpatialL2 AcousticFibre,
      (U u : Space → AcousticFibre) =ᵐ[volume] fun x => A x (u x)) : ‖U‖ ≤ C := by
  apply U.opNorm_le_bound hC
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hU u] with x hx
  rw [hx]
  exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _))

theorem sound_meanLower_jet_norm_le (U : Space → AcousticFibre) (hU : ContDiff ℝ ∞ U)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hJet : ∀ (l : List (Fin 3)), l ≠ [] → ∀ x,
      ‖orderedDerivative (l.map axis) U x‖ ≤ C*R^l.length*(l.length.factorial:ℝ)^2)
    (l : List (Fin 3)) (x : Space) :
    ‖orderedDerivative (l.map axis) (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ U) x‖ ≤
      ((∑ i : Fin 3, ‖(soundPrincipal (axis i)).flip‖)*(C*(4*R)))*
        (4*R)^l.length*(l.length.factorial:ℝ)^2 := by
  let L (i : Fin 3) := (soundPrincipal (axis i)).flip
  let Q (i : Fin 3) := L i ∘ directional (axis i) U
  have hQ (i : Fin 3) : ContDiff ℝ ∞ (directional (axis i) U) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ hU.contDiffOn)
  have hLower : (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ U) = fun y => ∑ i, Q i y := by
    funext y
    simp only [Q,L,Function.comp_apply,linearSoundLowerFromSpatialDerivative,
      _root_.sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
      directional]
  have hShift (i : Fin 3) : ‖orderedDerivative ((i::l).map axis) U x‖ ≤
      (C*(4*R))*(4*R)^l.length*(l.length.factorial:ℝ)^2 :=
    (hJet (i::l) (List.cons_ne_nil _ _) x).trans (seedGevrey_succ_factor_le hC hR l.length)
  have hTerm (i : Fin 3) : ‖orderedDerivative (l.map axis) (Q i) x‖ ≤
      ‖L i‖*((C*(4*R))*(4*R)^l.length*(l.length.factorial:ℝ)^2) := by
    rw [show Q i = L i ∘ directional (axis i) U from rfl,
      orderedDerivative_map isOpen_univ _ (L i) (hQ i).contDiffOn (mem_univ x),
      Function.comp_apply,orderedDerivative_directional isOpen_univ _ _ hU.contDiffOn (mem_univ x)]
    exact ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hShift i) (norm_nonneg _))
  rw [hLower,orderedDerivative_finset_sum isOpen_univ _ univ Q
    (fun i _ => ((L i).contDiff.comp (hQ i)).contDiffOn) (mem_univ x)]
  exact ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hTerm i)).trans_eq (by
    rw [← sum_mul]
    change (∑ i : Fin 3, ‖L i‖)*_ = _
    simp only [L]
    ring)

end ChaplyginBlowup.Acoustic
