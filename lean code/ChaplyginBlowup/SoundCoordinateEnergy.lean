import ChaplyginBlowup.SoundMollifiedSobolev
import ChaplyginBlowup.SoundFriedrichsDerivativeRate
import ChaplyginBlowup.ProjectedSpatialMollifier

/-! The finite sum of genuine spatial L² derivatives controls every
coordinate derivative at that order and every pointwise value two
orders below it. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

def soundCoordinateEnergy (m : ℕ) (u : List Space → L²) : ℝ :=
  ∑ j ∈ Finset.range (m+1), ∑ I : Fin j → Fin 3, ‖u ((List.ofFn I).map axis)‖^2

theorem soundCoordinateEnergy_nonneg (m : ℕ) (u : List Space → L²) :
    0 ≤ soundCoordinateEnergy m u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem soundCoordinateEnergy_mono {m M : ℕ} (hm : m ≤ M) (u : List Space → L²) :
    soundCoordinateEnergy m u ≤ soundCoordinateEnergy M u := by
  unfold soundCoordinateEnergy
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
  exact fun j _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coordinateJet_norm_le_sqrt_energy {m : ℕ} (u : List Space → L²)
    (l : List (Fin 3)) (hl : l.length ≤ m) :
    ‖u (l.map axis)‖ ≤ Real.sqrt (soundCoordinateEnergy m u) := by
  let j := l.length
  let I : Fin j → Fin 3 := l.get
  have h : List.ofFn I = l := List.ofFn_get l
  have h₁ : ‖u (l.map axis)‖^2 ≤ ∑ J : Fin j → Fin 3, ‖u ((List.ofFn J).map axis)‖^2 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun J : Fin j → Fin 3 => ‖u ((List.ofFn J).map axis)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ I)
  have hj : j ∈ Finset.range (m+1) := Finset.mem_range.2 (Nat.lt_succ_of_le hl)
  apply Real.le_sqrt_of_sq_le
  exact h₁.trans (Finset.single_le_sum (f := fun k : ℕ =>
    ∑ J : Fin k → Fin 3, ‖u ((List.ofFn J).map axis)‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hj)

theorem sqrt_energy_spatialMollifier_le (n m : ℕ) (u : List Space → L²) :
    Real.sqrt (soundCoordinateEnergy m (fun l => spatialMollifier n (u l))) ≤
      Real.sqrt (soundCoordinateEnergy m u) := by
  apply Real.sqrt_le_sqrt
  unfold soundCoordinateEnergy
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro I _
  let v := u ((List.ofFn I).map axis)
  change ‖spatialMollifier n v‖^2 ≤ ‖v‖^2
  exact pow_le_pow_left₀ (norm_nonneg _) (spatialMollifier_norm_apply_le n v) 2

set_option maxHeartbeats 6300000 in
theorem exists_soundMollifiedField_bound_of_coordinateEnergy :
    ∃ C : ℝ, 0 < C ∧ ∀ n m (u : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e :: l))) →
      ∀ (l : List (Fin 3)), l.length+2 ≤ m → ∀ x,
        ‖soundMollifiedField n u (l.map axis) x‖ ≤ C*Real.sqrt (soundCoordinateEnergy m u) := by
  obtain ⟨C,hC,hBound⟩ := exists_soundMollifiedField_uniform_sup
  refine ⟨12*C,by positivity,?_⟩
  intro n m u hu l hl x
  let E := Real.sqrt (soundCoordinateEnergy m u)
  have h₀ : ‖u (l.map axis)‖ ≤ E := coordinateJet_norm_le_sqrt_energy u l (by omega)
  have h₁ (i : Fin 3) : ‖u (axis i :: l.map axis)‖ ≤ E :=
    coordinateJet_norm_le_sqrt_energy u (i :: l) (by simp only [List.length_cons]; omega)
  have h₂ (i : Fin 3) : ‖u (axis i :: axis i :: l.map axis)‖ ≤ E :=
    coordinateJet_norm_le_sqrt_energy u (i :: i :: l) (by simp only [List.length_cons]; omega)
  apply (hBound n u hu (l.map axis) x).trans
  calc
    _ ≤ C*∑ _i : Fin 3, (E+2*E+E) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Finset.sum_le_sum fun i _ => add_le_add
        (add_le_add h₀ (mul_le_mul_of_nonneg_left (h₁ i) (by norm_num))) (h₂ i)
    _ = _ := by change _ = (12*C)*E; simp only [Fin.sum_univ_three]; ring

end ChaplyginBlowup.Acoustic
