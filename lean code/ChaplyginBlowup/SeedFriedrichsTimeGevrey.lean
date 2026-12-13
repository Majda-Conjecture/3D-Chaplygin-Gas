import ChaplyginBlowup.SeedFriedrichsLinearizedRadiusLoss
import ChaplyginBlowup.SeedFriedrichsGevreyUniform

/-! A common Gevrey time window for the time derivative of the
actual Friedrichs solution. All constants are independent of the
mollification index and the cutoff order. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 19500000 in
theorem exists_soundFriedrichs_uniform_finiteTimeGevrey (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N (U : ℝ → List Space → L²) {T r M G : ℝ},
      0 ≤ T → 0 < r → 0 ≤ M → 0 ≤ G →
      (∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (U t l) (U t (e::l))) →
      (∀ t ∈ Icc 0 T, HasDerivAt (fun s => U s []) (soundFriedrichsTimeJet n (U t []) []) t) →
      let B (R : ℝ) (u : List Space → L²) := ∑ m ∈ range (N+1),
        seedGevreyWeight R m*coordinateWordSum (friedrichsDerivativeBlock b u) m
      (∀ t ∈ Icc 0 T, ∀ R ∈ Ioc 0 r,
          B R (U t) ≤ M ∧ (∑ i : Fin 3, B R (fun l => U t (l++[axis i]))) ≤ G) →
      (2*C*M/r)*T ≤ Real.log 2 →
      ∀ t ∈ Icc 0 T, let ρ := r*Real.exp (-(2*C*M/r)*t)
        r/2 ≤ ρ ∧
          B ρ (soundFriedrichsTimeJet n (U t [])) ≤
            B r (soundFriedrichsTimeJet n (U 0 []))*Real.exp (C*G*t) := by
  obtain ⟨C₀,hC₀,hRate⟩ := exists_soundFriedrichs_timeBlock_energyRate b hb
  obtain ⟨C₁,hC₁,hOuter⟩ := exists_friedrichsBlockSource_weighted_loss b hb
  obtain ⟨C₂,hC₂,hLower⟩ := exists_friedrichsLinearizedLowerTerm_weighted_bound b hb
  let C := C₀+C₁+C₂
  have hC : 0 < C := by unfold C; positivity
  have hC₁' : C₁ ≤ C := by dsimp only [C]; linarith only [hC₀,hC₂]
  refine ⟨C,hC,?_⟩
  intro n N U T r M G hT hr hM hG hWeak hTime B hBudget hShort
  let K := 2*C*M/r
  let ρ (t : ℝ) := r*Real.exp (-K*t)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hR (t : ℝ) : 0 < ρ t := mul_pos hr (Real.exp_pos _)
  have hR₁ (t : ℝ) (ht : t ∈ Icc 0 T) : ρ t ≤ r := by
    have he := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hK ht.1] : -K*t ≤ 0)
    exact (mul_le_mul_of_nonneg_left he hr.le).trans_eq (mul_one _)
  have hR₂ (t : ℝ) (ht : t ∈ Icc 0 T) : r/2 ≤ ρ t := by
    have he := Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left ht.2 hK).trans hShort))
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
    change r/2 ≤ r*Real.exp (-K*t)
    rw [neg_mul,show r/2 = r*2⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left he hr.le
  let W (t : ℝ) := soundFriedrichsTimeJet n (U t [])
  let ι := Σ m : Fin (N+1), Fin m.val → Fin 3
  let m (j : ι) := j.1.val
  let E (j : ι) (t : ℝ) := soundCoordinateEnergy b (fun l => W t (l++(List.ofFn j.2).map axis))
  let D (j : ι) (t : ℝ) := deriv (E j) t
  let O (j : ι) (t : ℝ) := ∑ k ∈ range (b+1), ∑ J : Fin k → Fin 3, ∑ i : Fin 3,
    ‖friedrichsOuterCommutator n (U t) (W t) i (List.ofFn J) (List.ofFn j.2)‖
  let L (j : ι) (t : ℝ) := ∑ k ∈ range (b+1), ∑ J : Fin k → Fin 3, ∑ i : Fin 3,
    ‖friedrichsLinearizedLowerTerm n i (U t) (W t) ((List.ofFn J++List.ofFn j.2).map axis)‖
  let R (j : ι) (t : ℝ) := O j t+L j t
  let Z (j : ι) (t : ℝ) := seedGevreyWeight (ρ t) (m j)
  have hS (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∑ i : Fin 3, friedrichsDerivativeBlock b (U t) [i]) ≤ G := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hBudget t ht (ρ t) ⟨hR t,hR₁ t ht⟩).2
    unfold B
    calc
      _ = seedGevreyWeight (ρ t) 0*coordinateWordSum
          (friedrichsDerivativeBlock b (fun l => U t (l++[axis i]))) 0 := by
        simp [seedGevreyWeight,coordinateWordSum,friedrichsDerivativeBlock]
      _ ≤ _ := Finset.single_le_sum (f := fun k => seedGevreyWeight (ρ t) k*
        coordinateWordSum (friedrichsDerivativeBlock b (fun l => U t (l++[axis i]))) k)
        (fun k _ => mul_nonneg (OpenAIWord.weight_pos (hR t) k).le
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)) (mem_range.mpr (Nat.zero_lt_succ N))
  have hBlock (j : ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (E j) (D j t) t ∧
        D j t ≤ 2*(C₀*G)*E j t+2*R j t*Real.sqrt (E j t) := by
    obtain ⟨d,hd,hBd⟩ := hRate n U t (hWeak t ht) (hTime t ht) (List.ofFn j.2)
    have hd' : HasDerivAt (E j) d t := hd
    change HasDerivAt (E j) (deriv (E j) t) t ∧ deriv (E j) t ≤ _
    rw [hd'.deriv]
    refine ⟨hd',hBd.trans ?_⟩
    have he : 0 ≤ E j t := soundCoordinateEnergy_nonneg _ _
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS t ht)
      (by positivity : 0 ≤ 2*C₀)) he
    simpa only [R,O,L,Finset.sum_add_distrib,mul_assoc] using
      (add_le_add h (le_refl (2*R j t*Real.sqrt (E j t))))
  have hZ (R' t : ℝ) :
      (∑ j : ι, seedGevreyWeight R' (m j)*Real.sqrt (E j t)) = B R' (W t) := by
    exact sum_weighted_coordinateWords N (seedGevreyWeight R')
      (fun _ I => friedrichsDerivativeBlock b (W t) (List.ofFn I))
  have hLoss (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∑ j : ι, Z j t*R j t) ≤
        (C₂*G)*(∑ j : ι, Z j t*Real.sqrt (E j t))+
          K*(∑ j : ι, (m j:ℝ)*Z j t*Real.sqrt (E j t)) := by
    let Q := ∑ j : ι, (m j:ℝ)*Z j t*Real.sqrt (E j t)
    let X := ∑ j : ι, Z j t*Real.sqrt (E j t)
    have hWt (j : ι) : 0 ≤ Z j t := (OpenAIWord.weight_pos (hR t) _).le
    have hQ : 0 ≤ Q := sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hWt j)) (Real.sqrt_nonneg _)
    have hX : 0 ≤ X := sum_nonneg fun j _ => mul_nonneg (hWt j) (Real.sqrt_nonneg _)
    have hw := soundFriedrichsTimeJet_weakDerivative n (U t [])
    have hB := hBudget t ht (ρ t) ⟨hR t,hR₁ t ht⟩
    have hOuter' : (∑ j : ι, Z j t*O j t) ≤ C₁*(ρ t)⁻¹*B (ρ t) (U t)*Q := by
      let P (k : ℕ) (I : Fin k → Fin 3) := ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
        ‖friedrichsOuterCommutator n (U t) (W t) i (List.ofFn J) (List.ofFn I)‖
      have hO : (∑ j : ι, Z j t*O j t) =
          ∑ k ∈ range (N+1), seedGevreyWeight (ρ t) k*∑ I : Fin k → Fin 3, P k I :=
        sum_weighted_coordinateWords N (seedGevreyWeight (ρ t)) P
      have hD : Q = ∑ k ∈ range (N+1), (k:ℝ)*seedGevreyWeight (ρ t) k*
          coordinateWordSum (friedrichsDerivativeBlock b (W t)) k :=
        sum_weighted_coordinateWords N (fun k => (k:ℝ)*seedGevreyWeight (ρ t) k)
          (fun _ I => friedrichsDerivativeBlock b (W t) (List.ofFn I))
      rw [hO,hD]
      exact hOuter n N (U t) (W t) (hWeak t ht) hw (ρ t) (hR t)
    have hLower' : (∑ j : ι, Z j t*L j t) ≤
        C₂*(∑ i : Fin 3, B (ρ t) (fun l => U t (l++[axis i])))*X := by
      let P (k : ℕ) (I : Fin k → Fin 3) := ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
        ‖friedrichsLinearizedLowerTerm n i (U t) (W t) ((List.ofFn J++List.ofFn I).map axis)‖
      have hL : (∑ j : ι, Z j t*L j t) =
          ∑ k ∈ range (N+1), seedGevreyWeight (ρ t) k*∑ I : Fin k → Fin 3, P k I :=
        sum_weighted_coordinateWords N (seedGevreyWeight (ρ t)) P
      have hD : X = B (ρ t) (W t) := hZ (ρ t) t
      rw [hL,hD]
      exact hLower n N (U t) (W t) (hWeak t ht) hw (ρ t) (hR t)
    have hInv := (inv_le_inv₀ (hR t) (by positivity : (0:ℝ) < r/2)).mpr (hR₂ t ht)
    have hFactor : C₁*(ρ t)⁻¹*B (ρ t) (U t) ≤ K := by
      have hB₀ : 0 ≤ B (ρ t) (U t) := by unfold B ρ seedGevreyWeight coordinateWordSum friedrichsDerivativeBlock; positivity
      exact (mul_le_mul (mul_le_mul hC₁' hInv (inv_nonneg.mpr (hR t).le) hC.le) hB.1 hB₀
        (by positivity)).trans_eq (by unfold K; field_simp [hr.ne'] <;> ring)
    have hLowerBd := hLower'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB.2 hC₂.le) hX)
    have hOuterBd := hOuter'.trans (mul_le_mul_of_nonneg_right hFactor hQ)
    calc
      _ = (∑ j : ι, Z j t*O j t)+(∑ j : ι, Z j t*L j t) := by
        simp only [R,mul_add,Finset.sum_add_distrib]
      _ ≤ _ := (add_le_add hOuterBd hLowerBd).trans_eq (add_comm _ _)
  intro t ht
  have hGrowth := weighted_sqrt_energy_le_exp hr.le hK (mul_nonneg hC₀.le hG)
    (mul_nonneg hC₂.le hG) m E D R (fun _ _ _ => soundCoordinateEnergy_nonneg _ _)
    (fun j t _ => by unfold R O L; positivity) (fun j t ht => (hBlock j t ht).1)
    (fun j t ht => (hBlock j t ht).2) hLoss t ht
  change (∑ j : ι, seedGevreyWeight (ρ t) (m j)*Real.sqrt (E j t)) ≤ _ at hGrowth
  rw [hZ (ρ t) t,hZ r 0] at hGrowth
  refine ⟨hR₂ t ht,hGrowth.trans ?_⟩
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by unfold B seedGevreyWeight coordinateWordSum friedrichsDerivativeBlock; positivity)
  have hL : C₀+C₂ ≤ C := by dsimp only [C]; linarith only [hC₁]
  exact (show (C₀*G+C₂*G)*t = (C₀+C₂)*(G*t) by ring).le.trans
    ((mul_le_mul_of_nonneg_right hL (mul_nonneg hG ht.1)).trans_eq (by ring))

end ChaplyginBlowup.Seed
