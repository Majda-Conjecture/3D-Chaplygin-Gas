import ChaplyginBlowup.SeedFriedrichsLinearizedRadiusLoss

/-! The exact prepared time derivative is quadratic in the seed
amplitude, with a norm bound independent of the Friedrichs scale. -/

noncomputable section

open Finset ContinuousLinearMap

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 8500000 in
theorem preparedFriedrichsTimeJet_eq_lowerTerm (n : ℕ) (u : List Space → L²)
    (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l)))
    (hRest : (∑ i : Fin 3, soundRestAxisL2 i (u [axis i])) = 0) (l : List Space) :
    let J := spatialMollifier (K := AcousticFibre) n
    let U (k : List Space) := J (u k)
    soundFriedrichsTimeJet n (U []) l =
      J (∑ i : Fin 3, friedrichsLinearizedLowerTerm n i U U l) := by
  intro J U
  have hU (k : List Space) (e : Space) : IsSpatialWeakDerivative e (U k) (U (e::k)) :=
    (hu k e).spatialTranslationAverage _ _ _
  have hSum : (∑ i : Fin 3, soundFriedrichsLinearDirection n i (U []) (U [])) =
      (1/2:ℝ) • ∑ i : Fin 3, soundFriedrichsDirection n i (J ((2:ℝ) • u [])) := by
    have h₂ : U []+U [] = J ((2:ℝ) • u []) := by simp only [U,two_smul,map_add]
    have hZero (i : Fin 3) : soundFriedrichsDirection n i 0 = 0 := by
      unfold soundFriedrichsDirection
      rw [map_zero (spatialMollifierDerivative n (axis i)),map_zero]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [soundFriedrichsLinearDirection_eq_oddDifference,h₂,sub_self,hZero,sub_zero]
  have hScale := soundFriedrichsTimeJet_prepared_scaling n u (hu []) hRest 2 l
  have hOdd :
      J (∑ i : Fin 3, linearizedFriedrichsSpatialDirection n i U U l) =
        (2:ℝ) • soundFriedrichsTimeJet n (U []) l := by
    let P : L² →L[ℝ] L² := spatialMollifierJet n l
    have h := congrArg (fun y : L² => P y) hSum
    change P (∑ i : Fin 3, soundFriedrichsLinearDirection n i (U []) (U [])) = _ at h
    rw [show P (∑ i : Fin 3, soundFriedrichsLinearDirection n i (U []) (U [])) =
      J (∑ i : Fin 3, linearizedFriedrichsSpatialDirection n i U U l) from
      spatialMollifierJet_soundFriedrichsLinear n U U hU hU l,map_smul] at h
    change _ = (1/2:ℝ) • soundFriedrichsTimeJet n (J ((2:ℝ) • u [])) l at h
    rw [hScale,smul_smul,show (1/2:ℝ)*2^2 = 2 by norm_num] at h
    exact h
  have hSplit (i : Fin 3) : linearizedFriedrichsSpatialDirection n i U U l =
      differentiatedFriedrichsDirection n i U l+friedrichsLinearizedLowerTerm n i U U l :=
    linearizedFriedrichsSpatialDirection_split n i U U l
  simp only [hSplit,Finset.sum_add_distrib,map_add] at hOdd
  have hMain : soundFriedrichsTimeJet n (U []) l = J (∑ i : Fin 3, differentiatedFriedrichsDirection n i U l) :=
    spatialMollifierJet_soundFriedrichs n U hU l
  rw [← hMain] at hOdd
  change soundFriedrichsTimeJet n (U []) l +
    J (∑ i : Fin 3, friedrichsLinearizedLowerTerm n i U U l) =
      (2:ℝ) • soundFriedrichsTimeJet n (U []) l at hOdd
  rw [two_smul] at hOdd
  exact (add_left_cancel hOdd).symm

set_option maxHeartbeats 10500000 in
theorem exists_preparedFriedrichsTimeJet_initialGevrey_bound (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N (u : List Space → L²) {r : ℝ}, 0 < r →
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∑ i : Fin 3, soundRestAxisL2 i (u [axis i])) = 0 →
      ∀ μ : ℝ, let B (z : List Space → L²) :=
        ∑ m ∈ range (N+1), seedGevreyWeight r m*coordinateWordSum (friedrichsDerivativeBlock b z) m
      B (soundFriedrichsTimeJet n (spatialMollifier n (μ • u []))) ≤
        C*μ^2*(∑ i : Fin 3, B (fun l => u (l++[axis i])))*B u := by
  obtain ⟨C,hC,hLower⟩ := exists_friedrichsLinearizedLowerTerm_weighted_bound b hb
  refine ⟨C,hC,?_⟩
  intro n N u r hr hu hRest μ B
  let J := spatialMollifier (K := AcousticFibre) n
  let U (l : List Space) := J (u l)
  let V := soundFriedrichsTimeJet n (J (μ • u []))
  let F (i : Fin 3) (l : List Space) := friedrichsLinearizedLowerTerm n i U U l
  have hU (l : List Space) (e : Space) : IsSpatialWeakDerivative e (U l) (U (e::l)) :=
    (hu l e).spatialTranslationAverage _ _ _
  have hWord (l : List Space) : ‖V l‖ ≤ μ^2*∑ i : Fin 3, ‖F i l‖ := by
    change ‖soundFriedrichsTimeJet n (J (μ • u [])) l‖ ≤ _
    rw [soundFriedrichsTimeJet_prepared_scaling n u (hu []) hRest,
      preparedFriedrichsTimeJet_eq_lowerTerm n u hu hRest l,
      norm_smul,Real.norm_of_nonneg (sq_nonneg μ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg μ)
    exact (((J.le_of_opNorm_le (spatialMollifier_norm_le n) _).trans_eq (one_mul _)).trans (norm_sum_le _ _))
  let VJ : Finset (Σ j : ℕ, Fin j → Fin 3) := (range (b+1)).sigma fun _ => univ
  have hBlock (I : List (Fin 3)) : friedrichsDerivativeBlock b V I ≤
      μ^2*(∑ j ∈ range (b+1), ∑ J' : Fin j → Fin 3, ∑ i : Fin 3, ‖F i ((List.ofFn J'++I).map axis)‖) := by
    let H (p : Σ j : ℕ, Fin j → Fin 3) := ‖V ((List.ofFn p.2++I).map axis)‖
    have hSq : Real.sqrt (∑ p ∈ VJ, (H p)^2) ≤ ∑ p ∈ VJ, H p := by
      have h := Real.sqrt_le_sqrt
        (Finset.sum_sq_le_sq_sum_of_nonneg (s := VJ) (f := H) (fun _ _ => norm_nonneg _))
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
    have he : friedrichsDerivativeBlock b V I = Real.sqrt (∑ p ∈ VJ, (H p)^2) := by
      simp only [VJ,Finset.sum_sigma',H,List.map_append,friedrichsDerivativeBlock,soundCoordinateEnergy]
    rw [he]
    refine hSq.trans ?_
    have hTerms : (∑ j ∈ range (b+1), ∑ J' : Fin j → Fin 3, ∑ i : Fin 3, ‖F i ((List.ofFn J'++I).map axis)‖) =
        ∑ p ∈ VJ, ∑ i : Fin 3, ‖F i ((List.ofFn p.2++I).map axis)‖ :=
      Finset.sum_sigma' (range (b+1)) (fun j => (univ : Finset (Fin j → Fin 3)))
        (fun _ J' => ∑ i : Fin 3, ‖F i ((List.ofFn J'++I).map axis)‖)
    rw [hTerms,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    unfold H
    exact hWord _
  have hBound :
      B V ≤ μ^2*(∑ m ∈ range (N+1), seedGevreyWeight r m*∑ I : Fin m → Fin 3,
        ∑ j ∈ range (b+1), ∑ J' : Fin j → Fin 3, ∑ i : Fin 3, ‖F i ((List.ofFn J'++List.ofFn I).map axis)‖) := by
    unfold B coordinateWordSum
    refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun I _ => hBlock (List.ofFn I)) (OpenAIWord.weight_pos hr m).le).trans_eq ?_
    simp only [Finset.mul_sum,mul_left_comm]
  have hContract (z : List Space → L²) : B (fun l => J (z l)) ≤ B z := by
    unfold B coordinateWordSum
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun I _ => ?_) (OpenAIWord.weight_pos hr m).le
    exact sqrt_energy_spatialMollifier_le n b (fun l => z (l++(List.ofFn I).map axis))
  have hBu := hContract u
  have hBgrad : (∑ i : Fin 3, B (fun l => U (l++[axis i]))) ≤ ∑ i : Fin 3, B (fun l => u (l++[axis i])) :=
    Finset.sum_le_sum fun i _ => hContract _
  have hB₀ (z : List Space → L²) : 0 ≤ B z := by
    exact Finset.sum_nonneg fun m _ => mul_nonneg (OpenAIWord.weight_pos hr m).le
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hEstimate := hLower n N U U hU hU r hr
  have hGradNon : 0 ≤ C*(∑ i : Fin 3, B (fun l => u (l++[axis i]))) :=
    mul_nonneg hC.le (Finset.sum_nonneg fun i _ => hB₀ (fun l => u (l++[axis i])))
  apply hBound.trans
  calc
    _ ≤ μ^2*(C*(∑ i : Fin 3, B (fun l => U (l++[axis i])))*B U) :=
      mul_le_mul_of_nonneg_left hEstimate (sq_nonneg μ)
    _ ≤ μ^2*(C*(∑ i : Fin 3, B (fun l => u (l++[axis i])))*B u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hBgrad hC.le)
        hBu (hB₀ U) hGradNon) (sq_nonneg μ)
    _ = _ := by ring

end ChaplyginBlowup.Seed
