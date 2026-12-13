import ChaplyginBlowup.SeedFriedrichsBlockRate
import ChaplyginBlowup.SeedFriedrichsRadiusLoss
import ChaplyginBlowup.SeedGevreySqrtEnergy

/-! A uniform slow-time Gevrey bound for the actual symmetric
Friedrichs solutions. The bound is simultaneous in the regularization
scale and the number of outer spatial derivatives. -/

noncomputable section

open Finset Set

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

theorem sum_coordinateWords (N : ℕ) (f : (m : ℕ) → (Fin m → Fin 3) → ℝ) :
    (∑ i : Σ m : Fin (N+1), Fin m.val → Fin 3, f i.1.val i.2) =
      ∑ m ∈ range (N+1), ∑ I : Fin m → Fin 3, f m I := by
  rw [Fintype.sum_sigma]
  exact Fin.sum_univ_eq_sum_range (fun m : ℕ => ∑ I : Fin m → Fin 3, f m I) (N+1)

theorem sum_weighted_coordinateWords (N : ℕ) (w : ℕ → ℝ) (f : (m : ℕ) → (Fin m → Fin 3) → ℝ) :
    (∑ i : Σ m : Fin (N+1), Fin m.val → Fin 3, w i.1.val*f i.1.val i.2) =
      ∑ m ∈ range (N+1), w m*∑ I : Fin m → Fin 3, f m I :=
  (sum_coordinateWords N (fun m I => w m*f m I)).trans
    (sum_congr rfl fun m _ => (Finset.mul_sum ..).symm)

private theorem derivativeBlock_wordSum_one (b : ℕ) (u : List Space → L²) :
    coordinateWordSum (friedrichsDerivativeBlock b u) 1 =
      ∑ i : Fin 3, friedrichsDerivativeBlock b u [i] := by
  rw [coordinateWordSum_succ]
  unfold coordinateWordSum
  simp

set_option maxHeartbeats 24000000 in
theorem exists_soundFriedrichs_uniform_finiteGevrey (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 1 ≤ N → ∀ (U : ℝ → List Space → L²),
      ∀ {T r M : ℝ}, 0 ≤ T → 0 < r → 0 < M →
      (∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (U t l) (U t (e::l))) →
      (∀ t ∈ Icc 0 T, ∀ l, HasDerivAt (fun s => U s l)
        (spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsDirection n i (U t []))) t) →
      let X (ρ t : ℝ) := ∑ m ∈ range (N+1), seedGevreyWeight ρ m*
        coordinateWordSum (friedrichsDerivativeBlock b (U t)) m
      X r 0 ≤ M → (9*C*M/r)*T ≤ Real.log 2 →
      ∀ t ∈ Icc 0 T, let ρ := r*Real.exp (-(8*C*M/r)*t)
        r/2 ≤ ρ ∧ X ρ t ≤ 2*M*Real.exp ((9*C*M/r)*t) ∧ X ρ t ≤ 4*M := by
  obtain ⟨C₀,hC₀,hBlock⟩ := exists_soundFriedrichs_block_energyRate b hb
  obtain ⟨C₁,hC₁,hOuter⟩ := exists_friedrichsBlockSource_weighted_loss b hb
  let C := 1+C₀+C₁
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC₀' : C₀ ≤ C := by dsimp only [C]; linarith
  have hC₁' : C₁ ≤ C := by dsimp only [C]; linarith
  refine ⟨C,hC,?_⟩
  intro n N hN U T r M hT hr hM hWeak hDiff X hInitial hTime
  let K := 8*C*M/r
  let L := 9*C*M/r
  let ρ (t : ℝ) := r*Real.exp (-K*t)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hKL : K < L := by
    apply (div_lt_div_iff_of_pos_right hr).mpr
    nlinarith only [mul_pos hC hM]
  have hBudget : 2*M*Real.exp (L*T) ≤ 4*M := by
    have he := Real.exp_le_exp.mpr hTime
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
  have hρ (t : ℝ) (ht : t ∈ Icc 0 T) : r/2 ≤ ρ t := by
    have hKtime : K*t ≤ Real.log 2 :=
      ((mul_le_mul_of_nonneg_left ht.2 hK.le).trans
        (mul_le_mul_of_nonneg_right hKL.le hT)).trans hTime
    have hb := Real.exp_le_exp.mpr (neg_le_neg hKtime)
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hb
    change r/2 ≤ r*Real.exp (-K*t)
    rw [neg_mul,show r/2 = r*2⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left hb hr.le
  have hρpos (t : ℝ) : 0 < ρ t := mul_pos hr (Real.exp_pos _)
  let ι := Σ m : Fin (N+1), Fin m.val → Fin 3
  let m (i : ι) := i.1.val
  let E (i : ι) (t : ℝ) := soundCoordinateEnergy b (fun l => U t (l++(List.ofFn i.2).map axis))
  let B (i : ι) (t : ℝ) := ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ k : Fin 3,
    ‖friedrichsOuterCommutator n (U t) (U t) k (List.ofFn J) (List.ofFn i.2)‖
  let W (i : ι) (t : ℝ) := seedGevreyWeight (ρ t) (m i)
  let d (i : ι) (t : ℝ) := deriv (E i) t
  let A (t : ℝ) := friedrichsDerivativeBlock b (U t)
  let S (t : ℝ) := ∑ j : Fin 3, A t [j]
  let D (t : ℝ) := ∑ i : ι, (m i:ℝ)*W i t*Real.sqrt (E i t)
  have hE (i : ι) (t : ℝ) : 0 ≤ E i t := soundCoordinateEnergy_nonneg _ _
  have hBw (i : ι) (t : ℝ) : 0 ≤ B i t := by unfold B; positivity
  have hX (t : ℝ) : (∑ i : ι, W i t*Real.sqrt (E i t)) = X (ρ t) t := by
    let F (k : ℕ) (I : Fin k → Fin 3) := friedrichsDerivativeBlock b (U t) (List.ofFn I)
    exact sum_weighted_coordinateWords N (seedGevreyWeight (ρ t)) F
  have hNote (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ i : ι, HasDerivAt (E i) (d i t) t ∧
        d i t ≤ 2*(C₀*S t)*E i t+2*B i t*Real.sqrt (E i t) := by
    intro i
    obtain ⟨v,hv,hb⟩ := hBlock n U t (hWeak t ht) (hDiff t ht) (List.ofFn i.2)
    have hD : HasDerivAt (E i) v t := hv
    have hd : deriv (E i) t = v := hD.deriv
    simp only [d,hd]
    exact ⟨hv,hb⟩
  have hRadius (t : ℝ) (ht : t ∈ Icc 0 T) :
      (ρ t)⁻¹ ≤ 2/r := by
    exact (inv_anti₀ (by positivity : 0 < r/2) (hρ t ht)).trans_eq (by field_simp [hr.ne'])
  have hThreshold (t : ℝ) (ht : t ∈ Icc 0 T) (hXbd : X (ρ t) t ≤ 4*M) :
      C₀*S t ≤ K ∧ C₁*(ρ t)⁻¹*X (ρ t) t ≤ K := by
    have h₁ : ρ t*S t ≤ X (ρ t) t := by
      have hm : 1 ∈ range (N+1) := mem_range.mpr (by omega)
      have h := Finset.single_le_sum (f := fun m =>
        seedGevreyWeight (ρ t) m*coordinateWordSum (A t) m)
        (fun m _ => mul_nonneg (OpenAIWord.weight_pos (hρpos t) m).le
          (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)) hm
      simpa only [S,derivativeBlock_wordSum_one,seedGevreyWeight,Nat.factorial_one,Nat.cast_one,
        pow_one,one_pow,div_one,A,X] using h
    have hS' : S t ≤ 8*M/r := by
      have hS₀ : 0 ≤ S t := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      apply (le_div_iff₀ hr).mpr
      have he := (mul_le_mul_of_nonneg_right (hρ t ht) hS₀).trans (h₁.trans hXbd)
      nlinarith only [he]
    have hp : 0 ≤ X (ρ t) t := by
      rw [← hX]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (OpenAIWord.weight_pos (hρpos t) _).le (Real.sqrt_nonneg _)
    constructor
    · exact (mul_le_mul hC₀' hS' (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hC.le).trans_eq
        (by dsimp only [K]; ring)
    · have he := mul_le_mul (mul_le_mul hC₁' (hRadius t ht) (by positivity) hC.le)
        hXbd hp (by positivity)
      exact he.trans_eq (by dsimp only [K]; ring)
  have hBnd (t : ℝ) (ht : t ∈ Icc 0 T) (hXbd : X (ρ t) t ≤ 4*M) :
      (∑ i : ι, W i t*B i t) ≤ K*D t := by
    have hD : 0 ≤ D t :=
      Finset.sum_nonneg fun i _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (OpenAIWord.weight_pos (hρpos t) _).le) (Real.sqrt_nonneg _)
    have hO := hOuter n N (U t) (U t) (hWeak t ht) (hWeak t ht) (ρ t) (hρpos t)
    have hBcalc : (∑ i : ι, W i t*B i t) = ∑ m ∈ range (N+1), seedGevreyWeight (ρ t) m*
        ∑ I : Fin m → Fin 3, ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
          ‖friedrichsOuterCommutator n (U t) (U t) i (List.ofFn J) (List.ofFn I)‖ := by
      let F (k : ℕ) (I : Fin k → Fin 3) :=
        ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
          ‖friedrichsOuterCommutator n (U t) (U t) i (List.ofFn J) (List.ofFn I)‖
      exact sum_weighted_coordinateWords N (seedGevreyWeight (ρ t)) F
    have hDcalc : D t = ∑ m ∈ range (N+1), (m:ℝ)*seedGevreyWeight (ρ t) m*
        coordinateWordSum (friedrichsDerivativeBlock b (U t)) m := by
      let F (k : ℕ) (I : Fin k → Fin 3) := friedrichsDerivativeBlock b (U t) (List.ofFn I)
      exact sum_weighted_coordinateWords N (fun k => (k:ℝ)*seedGevreyWeight (ρ t) k) F
    rw [hBcalc]
    exact (show _ ≤ C₁*(ρ t)⁻¹*X (ρ t) t*D t from by rw [hDcalc]; exact hO).trans
      (mul_le_mul_of_nonneg_right (hThreshold t ht hXbd).2 hD)
  have hStart : (∑ i : ι, W i 0*Real.sqrt (E i 0)) < 2*M := by
    rw [hX,show ρ 0 = r by simp [ρ]]
    exact hInitial.trans_lt (by linarith)
  have hEvol := weighted_sqrt_energy_bootstrap hr.le hK.le hK.le (by positivity : 0 < 2*M) hKL
    m E d B (fun i t _ => hE i t) (fun i t _ => hBw i t) (fun i t ht => (hNote t ht i).1)
    hStart hBudget (by
      intro t ht ht' i
      have hTh := (hThreshold t ht ((hX t).ge.trans ht')).1
      exact (hNote t ht i).2.trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTh zero_le_two) (hE i t)) le_rfl))
    (fun t ht hXbd => hBnd t ht ((hX t).ge.trans hXbd))
  intro t ht
  have hOut : (∑ i : ι, W i t*Real.sqrt (E i t)) ≤ 2*M*Real.exp (L*t) := hEvol t ht
  rw [hX t] at hOut
  refine ⟨hρ t ht,hOut,hOut.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (hK.le.trans hKL.le) )) (by positivity)).trans hBudget

end ChaplyginBlowup.Seed
