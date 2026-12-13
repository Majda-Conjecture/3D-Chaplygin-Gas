import ChaplyginBlowup.SoundSpatialSupremum
import ChaplyginBlowup.SoundBoundedMollifier

/-! The physical Friedrichs coefficient is bounded uniformly in the
mollifier scale by the genuine low-order spatial energy. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open VectorPotential Sobolev

local notation "L²" => HilbertSpatialL2 AcousticFibre

theorem exists_smooth_soundField_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : List Space → Space → AcousticFibre),
      (∀ l, ContDiff ℝ ∞ (f l)) →
      (∀ l (i : Fin 3) x, fderiv ℝ (f l) x (axis i) = f (axis i :: l) x) →
      ∀ (u : List Space → L²), (∀ l, (u l : Space → AcousticFibre) =ᵐ[volume] f l) →
      ∀ l x, ‖f l x‖ ≤
        C*∑ i : Fin 3, (‖u l‖+2*‖u (axis i :: l)‖+‖u (axis i :: axis i :: l)‖) :=
  exists_smooth_soundField_bound_of_jets (fun i l => axis i :: l)

theorem exists_soundMollifiedField_uniform_sup :
    ∃ C : ℝ, 0 < C ∧ ∀ n (u : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l))) →
      ∀ l x, ‖soundMollifiedField n u l x‖ ≤
        C*∑ i : Fin 3, (‖u l‖+2*‖u (axis i :: l)‖+‖u (axis i :: axis i :: l)‖) := by
  obtain ⟨C,hC,hBound⟩ := exists_smooth_soundField_bound
  refine ⟨C,hC,fun n u hu l x => ?_⟩
  let J := spatialMollifier n (K := AcousticFibre)
  have h := hBound (soundMollifiedField n u)
    (fun l' => spatialMollifierJetField_smooth n [] (u l'))
    (fun l' i y => soundMollifiedField_fderiv n u hu l' (axis i) y)
    (fun l' => J (u l')) (soundMollifiedField_ae n u) l x
  have hJ (l' : List Space) : ‖J (u l')‖ ≤ ‖u l'‖ :=
    (J.le_of_opNorm_le (spatialMollifier_norm_le n) _).trans_eq (one_mul _)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Finset.sum_le_sum fun i _ => add_le_add
    (add_le_add (hJ l) (mul_le_mul_of_nonneg_left (hJ (axis i :: l)) (by norm_num)))
    (hJ (axis i :: axis i :: l))

end ChaplyginBlowup.Acoustic
