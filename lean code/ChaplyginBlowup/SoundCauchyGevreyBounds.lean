import ChaplyginBlowup.SeedFriedrichsTimeGevrey
import ChaplyginBlowup.SeedFriedrichsPreparedEnergy
import ChaplyginBlowup.SeedGevreyDerivativeRadius

/-! The shrinking-radius estimates use the same approximation for the
physical state and the prepared time derivative. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.Acoustic

open Seed

local notation "L²" => HilbertSpatialL2 AcousticFibre

theorem gevreyPartialNorm_eq_friedrichsBlocks {b N : ℕ} {r : ℝ}
    (U : List Space → L²) :
    gevreyPartialNorm b N r (fun I => U (I.map axis)) =
      ∑ m ∈ range (N+1), seedGevreyWeight r m*coordinateWordSum (friedrichsDerivativeBlock b U) m := by
  simp only [gevreyPartialNorm,gevreyCoordinateNorm,friedrichsDerivativeBlock,
    coordinateWordSum,soundCoordinateEnergy,List.map_append]

theorem gevreyPartialNorm_spatialMollifier_le (b N : ℕ) {r : ℝ} (hr : 0 < r)
    (U : List Space → L²) (n : ℕ) :
    gevreyPartialNorm b N r (fun I => spatialMollifier n (U (I.map axis))) ≤
      gevreyPartialNorm b N r (fun I => U (I.map axis)) := by
  unfold gevreyPartialNorm gevreyCoordinateNorm
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (OpenAIWord.weight_pos hr m).le
  apply Finset.sum_le_sum
  intro I _
  simpa only [soundCoordinateEnergy,List.map_append] using
    sqrt_energy_spatialMollifier_le n b (fun J => U (J++(List.ofFn I).map axis))

set_option maxHeartbeats 26000000 in
theorem exists_soundFriedrichs_approximation_preparedGevrey (b : ℕ) (hb : 3 ≤ b) :
    ∃ G D A : ℝ, 0 < G ∧ 0 < D ∧ 0 < A ∧
      ∀ {T r M μ : ℝ} (hT : 0 ≤ T), 0 < r → 0 < M → 0 < μ →
      (9*G*(μ*M)/r)*T ≤ Real.log 2 →
      (2*D*(4*μ*M)/(r/4))*T ≤ Real.log 2 →
      ∀ (u : List Space → L²),
        (∀ l d, IsSpatialWeakDerivative d (u l) (u (d::l))) →
        (∑ i : Fin 3, soundRestAxisL2 i (u [axis i])) = 0 →
        (∀ N, gevreyPartialNorm b N r (fun l => u (l.map axis)) ≤ M) →
        ∀ n (U : ℝ → List Space → L²),
          (∀ l, U 0 l = spatialMollifier n (μ • u l)) →
          (∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (U t l) (U t (e::l))) →
          (∀ t ∈ Icc 0 T, ∀ l, HasDerivAt (fun s => U s l)
            (spatialMollifierJet n l (∑ i : Fin 3, soundFriedrichsDirection n i (U t []))) t) →
          ∀ (t : Icc (0:ℝ) T) N,
            gevreyPartialNorm b N (r/2) (fun l => U t (l.map axis)) ≤ 4*μ*M ∧
            gevreyPartialNorm b N (r/8) (fun l => soundFriedrichsTimeJet n (U t []) (l.map axis)) ≤
              A*μ^2*(8*M/r)*M*Real.exp (D*(32*μ*M/r)*(t:ℝ)) := by
  obtain ⟨G,hG,hGevrey⟩ := exists_soundFriedrichs_uniform_finiteGevrey b hb
  obtain ⟨D,hD,hTime⟩ := exists_soundFriedrichs_uniform_finiteTimeGevrey b hb
  obtain ⟨A,hA,hInit⟩ := exists_preparedFriedrichsTimeJet_initialGevrey_bound b hb
  refine ⟨G,D,A,hG,hD,hA,?_⟩
  intro T r M μ hT hr hM hμ hWin hTWin u hu hRest hData n U hU₀ hUWeak hUD
  let u₀ (l : List Space) := μ • u l
  have hData₀ (N : ℕ) : gevreyPartialNorm b N r (fun l => u₀ (l.map axis)) ≤ μ*M := by
    unfold u₀
    rw [gevreyPartialNorm_smul,Real.norm_of_nonneg hμ.le]
    exact mul_le_mul_of_nonneg_left (hData N) hμ.le
  let I := Icc (0:ℝ) T
  let ρV (t : ℝ) := r*Real.exp (-(8*G*(μ*M)/r)*t)
  have hStart (N : ℕ) :
      (∑ m ∈ range (N+1), seedGevreyWeight r m*coordinateWordSum (friedrichsDerivativeBlock b (U 0)) m) ≤ μ*M := by
    rw [← gevreyPartialNorm_eq_friedrichsBlocks,
      show U 0 = (fun l => spatialMollifier n (u₀ l)) from funext hU₀]
    exact (gevreyPartialNorm_spatialMollifier_le b N hr u₀ n).trans (hData₀ N)
  have hUniform (N : ℕ) (hN : 1 ≤ N) (t : I) :
      r/2 ≤ ρV t ∧ gevreyPartialNorm b N (ρV t) (fun l => U t (l.map axis)) ≤ 4*(μ*M) := by
    obtain ⟨hR,_,hBound⟩ := hGevrey n N hN U hT hr (mul_pos hμ hM)
      hUWeak hUD (hStart N) hWin t t.property
    rw [gevreyPartialNorm_eq_friedrichsBlocks]
    exact ⟨hR,hBound⟩
  have hUG (N : ℕ) (t : I) : gevreyPartialNorm b N (r/2) (fun l => U t (l.map axis)) ≤ 4*μ*M := by
    obtain ⟨hR,hBound⟩ := hUniform (max N 1) (le_max_right _ _) t
    have he := (gevreyPartialNorm_mono b (le_max_left N 1) (by positivity : 0 ≤ r/2)
      (fun l => U t (l.map axis))).trans
      ((gevreyPartialNorm_mono_radius b (max N 1) (by positivity) hR _).trans hBound)
    exact he.trans_eq (by ring)
  let f (t : ℝ) (l : List (Fin 3)) := U t (l.map axis)
  let ρ (t : ℝ) := (r/4)*Real.exp (-(2*D*(4*μ*M)/(r/4))*t)
  have hρ (t : ℝ) : 0 < ρ t := mul_pos (by positivity) (Real.exp_pos _)
  have hBound (N : ℕ) (t : I) :
      r/8 ≤ ρ t ∧
      gevreyPartialNorm b N (ρ t) (fun l => soundFriedrichsTimeJet n (U t []) (l.map axis)) ≤
        A*μ^2*(8*M/r)*M*Real.exp (D*(32*μ*M/r)*(t:ℝ)) := by
    let B (R : ℝ) (z : List Space → L²) :=
      ∑ m ∈ range (N+1), seedGevreyWeight R m*coordinateWordSum (friedrichsDerivativeBlock b z) m
    have hB (R : ℝ) (z : List Space → L²) :
        B R z = gevreyPartialNorm b N R (fun l => z (l.map axis)) :=
      (gevreyPartialNorm_eq_friedrichsBlocks (b := b) (N := N) (r := R) z).symm
    have hBshift (R : ℝ) (z : List Space → L²) (i : Fin 3) :
        B R (fun l => z (l++[axis i])) =
          gevreyPartialNorm b N R (fun l => z ((l++[i]).map axis)) := by
      rw [hB]
      simp only [List.map_append,List.map_cons,List.map_nil]
    have hCoef (s : ℝ) (hs : s ∈ Icc 0 T) (R : ℝ) (hR : R ∈ Ioc 0 (r/4)) :
        B R (U s) ≤ 4*μ*M ∧
          (∑ i : Fin 3, B R (fun l => U s (l++[axis i]))) ≤ 32*μ*M/r := by
      let t' : I := ⟨s,hs⟩
      have hData' (k : ℕ) : gevreyPartialNorm b k (r/2) (f s) ≤ 4*μ*M :=
        (hUG k t').trans_eq (by ring)
      constructor
      · rw [hB]
        exact (gevreyPartialNorm_mono_radius b N hR.1.le (hR.2.trans (by linarith)) _).trans (hData' N)
      · simp only [hBshift]
        calc
          _ ≤ ∑ i : Fin 3, gevreyPartialNorm b N ((r/2)/2) (fun l => f s (l++[i])) :=
            Finset.sum_le_sum fun i _ => gevreyPartialNorm_mono_radius b N hR.1.le
              (hR.2.trans_eq (by ring)) _
          _ ≤ (4/(r/2))*gevreyPartialNorm b (N+1) (r/2) (f s) :=
            gevreyPartialNorm_derivative_half b N (by positivity) _
          _ ≤ _ := (mul_le_mul_of_nonneg_left (hData' _) (by positivity)).trans_eq
            (by field_simp [hr.ne'] <;> ring)
    have hD0 (k : ℕ) : gevreyPartialNorm b k (r/2) (fun l => u (l.map axis)) ≤ M :=
      (gevreyPartialNorm_mono_radius b k (by positivity) (by linarith) _).trans (hData k)
    have hInitGrad : (∑ i : Fin 3, B (r/4) (fun l => u (l++[axis i]))) ≤ 8*M/r := by
      simp only [hBshift]
      rw [show r/4 = (r/2)/2 by ring]
      exact ((gevreyPartialNorm_derivative_half b N (by positivity) (fun l => u (l.map axis))).trans
        (mul_le_mul_of_nonneg_left (hD0 _) (by positivity))).trans_eq
          (by field_simp [hr.ne'] <;> ring)
    have hInitB : B (r/4) u ≤ M := by
      rw [hB]
      exact (gevreyPartialNorm_mono_radius b N (by positivity) (by linarith) _).trans (hData N)
    have hInitB₀ : 0 ≤ B (r/4) u :=
      Finset.sum_nonneg fun k _ => mul_nonneg
        (OpenAIWord.weight_pos (div_pos hr (by norm_num : (0:ℝ) < 4)) k).le
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    have hInitial : B (r/4) (soundFriedrichsTimeJet n (U 0 [])) ≤ A*μ^2*(8*M/r)*M := by
      rw [hU₀ []]
      exact (hInit n N u (r := r/4) (by positivity) hu hRest μ).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hInitGrad (by positivity)) hInitB
          hInitB₀ (by positivity))
    have hMain := hTime n N U (T := T) (r := r/4) (M := 4*μ*M) (G := 32*μ*M/r) hT (by positivity : 0 < r/4)
      (by positivity : 0 ≤ 4*μ*M) (by positivity : 0 ≤ 32*μ*M/r)
      hUWeak (fun s hs => hUD s hs []) hCoef hTWin t t.property
    change (r/4)/2 ≤ ρ t ∧ B (ρ t) (soundFriedrichsTimeJet n (U t [])) ≤
      B (r/4) (soundFriedrichsTimeJet n (U 0 []))*Real.exp (D*(32*μ*M/r)*(t:ℝ)) at hMain
    rw [hB (ρ t) (soundFriedrichsTimeJet n (U t []))] at hMain
    exact ⟨(show r/8 = (r/4)/2 by ring).le.trans hMain.1,
      hMain.2.trans (mul_le_mul_of_nonneg_right hInitial (Real.exp_pos _).le)⟩
  intro t N
  exact ⟨hUG N t,(gevreyPartialNorm_mono_radius b N (by positivity) (hBound N t).1 _).trans (hBound N t).2⟩

end ChaplyginBlowup.Acoustic
