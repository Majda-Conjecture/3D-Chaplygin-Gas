import ChaplyginBlowup.SeedBaseCauchyJets
import ChaplyginBlowup.SeedGevreyFromCoordinateJets
import ChaplyginBlowup.OpenAIGeometry.UnshiftedGevreyConvolution

/-! Prepare the actual datum for the finite Gevrey energy on the same
Cauchy flow. The sum over words uses a fixed smaller radius. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

theorem seedBaseCauchyJet_smul (μ X : ℝ) (l : List Space) :
    seedBaseCauchyJet μ X l = μ • seedBaseCauchyJet 1 X l := by
  apply Lp.ext
  filter_upwards [seedBaseCauchyJet_ae μ X l,seedBaseCauchyJet_ae 1 X l,
    Lp.coeFn_smul μ (seedBaseCauchyJet 1 X l)] with x hμ h₁ hScale
  rw [hμ,hScale]
  change orderedDerivative l (seedBaseCauchyPerturbation μ X) x = μ • seedBaseCauchyJet 1 X l x
  rw [h₁,seedBaseCauchyPerturbation_ordered,seedBaseCauchyPerturbation_ordered,one_smul,← map_smul]
  simp only [Prod.smul_mk,smul_zero]

set_option maxHeartbeats 6800000 in
theorem exists_seedBaseCauchyJet_coordinateGrowth :
    ∃ A R : ℝ, 0 ≤ A ∧ 1 ≤ R ∧ ∀ X ≥ 2, ∀ l : List (Fin 3),
      ‖seedBaseCauchyJet 1 X (l.map axis)‖ ≤ A*R^l.length*(l.length.factorial:ℝ)^2 := by
  obtain ⟨A,R,hA,hR,hCoord⟩ := exists_seedBaseField_spatialDerivativeL2_uniform
  let Q := max 1 R
  refine ⟨2*A,Q,by positivity,le_max_left _ _,?_⟩
  intro X hX l
  let C := A*Q^l.length*(l.length.factorial:ℝ)^2
  have hQ : 0 ≤ Q := zero_le_one.trans (le_max_left ..)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h := seedBaseCauchyJet_norm_sq 1 X hX l.get
  rw [List.ofFn_get,one_pow,one_mul] at h
  have hEach (i : Fin 3) :
      lpNorm (fun x => (iteratedFDeriv ℝ l.length (fun y => seedBaseField X y i) x)
        (fun j => axis (l.get j))) 2 (volume : Measure Space) ≤ C :=
    (hCoord X hX i l.length l.get).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR.le (le_max_right 1 R) l.length) hA) (sq_nonneg _))
  have hSq : ‖seedBaseCauchyJet 1 X (l.map axis)‖^2 ≤ (2*C)^2 := by
    rw [h]
    calc
      _ ≤ ∑ _i : Fin 3,C^2 := sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hEach i) 2
      _ = 3*C^2 := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      _ ≤ _ := by nlinarith only [sq_nonneg C]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq).trans_eq (by dsimp only [C]; ring)

theorem exists_seedBaseCauchyJet_finiteGevrey (b : ℕ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ X ≥ 2, ∀ N,
      gevreyPartialNorm b N r (fun l => seedBaseCauchyJet 1 X (l.map axis)) ≤ M := by
  obtain ⟨A,R,hA,hR,hJet⟩ := exists_seedBaseCauchyJet_coordinateGrowth
  let J := ∑ j ∈ range (b+1), ∑ _ : Fin j → Fin 3, (1:ℝ)
  let B := J*A*(4*R)^b*(b.factorial:ℝ)^2
  let r := (2*(12*R))⁻¹
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hJ : 0 ≤ J := sum_nonneg fun j _ => sum_nonneg fun _ _ => zero_le_one
  have h4R : 0 < 4*R := mul_pos (by norm_num) hR'
  have h12R : 0 < 12*R := mul_pos (by norm_num) hR'
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg hJ hA) (pow_nonneg h4R.le b)) (sq_nonneg _)
  have hr : 0 < r := inv_pos.mpr (mul_pos (by norm_num) h12R)
  refine ⟨r,2*B+1,hr,by linarith only [hB],?_⟩
  intro X hX N
  let U (l : List (Fin 3)) := seedBaseCauchyJet 1 X (l.map axis)
  have h := gevrey_series_of_derivative_bound hB h12R
    (gevreyCoordinateNorm_nonneg b · U)
    (fun n => gevreyCoordinateNorm_le_of_jet_growth b n U hA hR (hJet X hX))
  have h0 (n : ℕ) : 0 ≤ seedGevreyWeight r n*gevreyCoordinateNorm b n U := by
    exact mul_nonneg (OpenAIWord.weight_pos hr n).le (gevreyCoordinateNorm_nonneg b n U)
  exact ((h.1.sum_le_tsum (range (N+1)) (fun n _ => h0 n)).trans h.2).trans
    (le_add_of_nonneg_right zero_le_one)

end ChaplyginBlowup.Seed
