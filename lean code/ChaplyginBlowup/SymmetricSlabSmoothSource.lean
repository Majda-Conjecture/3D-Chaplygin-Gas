import ChaplyginBlowup.SymmetricSlabFiniteOrderApproximation
import ChaplyginBlowup.SymmetricSlabScaleBudget
import ChaplyginBlowup.SymmetricSlabStrongSolution

/-! The same evolving solution has all finite spatial orders for smooth
Sobolev data. Each order uses its own energy constant. The strong
convergence is the derivative interpolation used in the Euler
formalization, with the Chaplygin symmetric energy on the base level. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic Seed TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

private theorem norm_single_word_le {E : Type*} [NormedAddCommGroup E]
    (W : List (Fin 3) → E) (l : List (Fin 3)) :
    ‖W l‖ ≤ coordinateWordSum (fun j => ‖W j‖) l.length := by
  let i : Fin l.length → Fin 3 := l.get
  have h : ‖W (List.ofFn i)‖ ≤ coordinateWordSum (fun j => ‖W j‖) l.length :=
    Finset.single_le_sum (fun j _ => norm_nonneg (W (List.ofFn j))) (Finset.mem_univ i)
  simpa only [i,List.ofFn_get] using h

set_option maxHeartbeats 18500000 in
theorem exists_symmetricSlab_smoothSource {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K)
    (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i)
    (hB₀ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (A t i j w) (A t i j v+A t i (e::j) w))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (B t j w) (B t j v+B t (e::j) w))
    (F : List Space → ℝ → L²) (hFc : ContinuousOn (F []) (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, ∀ l e, IsSpatialWeakDerivative e (F l t) (F (e::l) t))
    (x : List Space → L²) (hx : ∀ l e, IsSpatialWeakDerivative e (x l) (x (e::l)))
    (a : Fin 3 → ℕ → ℝ) (b f : ℕ → ℝ)
    (ha : ∀ i m, 0 ≤ a i m) (hb : ∀ m, 0 ≤ b m) (hf : ∀ m, 0 ≤ f m)
    (hAn : ∀ t ∈ Icc 0 T, ∀ i m,
      coordinateWordSum (fun l : List (Fin 3) => ‖A t i (l.map axis)‖) m ≤ a i m)
    (hBn : ∀ t ∈ Icc 0 T, ∀ m,
      coordinateWordSum (fun l : List (Fin 3) => ‖B t (l.map axis)‖) m ≤ b m)
    (hFn : ∀ t ∈ Icc 0 T, ∀ m,
      coordinateWordSum (fun l : List (Fin 3) => ‖F (l.map axis) t‖) m ≤ f m) :
    ∃ (J : ℕ → List Space → ℝ → L²) (V : List (Fin 3) → Trace T L²),
      (∀ n l, J n l 0 = spatialMollifier n (x l)) ∧
      (∀ n t l e, IsSpatialWeakDerivative e (J n l t) (J n (e::l) t)) ∧
      (∀ n l t, t ∈ Icc 0 T → HasDerivAt (J n l)
        (S.regularised ⊤ n t (J n l t)+spatialMollifier n
          ((∑ i, spatialWeakCommutator (A t i) (fun j => spatialMollifierDerivative n (axis i) (J n j t)) l) +
            spatialWeakCommutator (B t) (fun j => spatialMollifier n (J n j t)) l + F l t)) t) ∧
      (∀ l, V l (leftEndpoint hT) = x (l.map axis)) ∧
      (∀ t l i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t)) ∧
      (∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (V []))
        ((∑ i, S.principalOperator t i (V [i] t))+S.lower t (V [] t)+F [] t) (Icc 0 T) t) ∧
      ∃ X : ℕ → List (Fin 3) → Trace T L²,
        (∀ n l t, X n l t = J n (l.map axis) t) ∧
        ∀ l, Tendsto (fun n => X n l) atTop (𝓝 (V l)) := by
  obtain ⟨J,hJi,hJw,hJD⟩ := S.exists_regularised_spatialJet_family hT A B hA₀ hB₀ hA hB F hFc (x [])
  have hJ₀ (n : ℕ) (l : List Space) : J n l 0 = spatialMollifier n (x l) :=
    (hJi n l).trans (spatialMollifierJet_eq_of_weakDerivativesTo n l.length x (fun k e _ => hx k e) l le_rfl)
  let R (n : ℕ) (t : ℝ) (l : List Space) :=
    (∑ i, spatialWeakCommutator (A t i) (fun j => spatialMollifierDerivative n (axis i) (J n j t)) l) +
      spatialWeakCommutator (B t) (fun j => spatialMollifier n (J n j t)) l + F l t
  have hD (n : ℕ) (l : List Space) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (J n l) (S.regularised ⊤ n t (J n l t)+spatialMollifier n (R n t l)) t :=
    hJD n l t ht (fun j e _ => hF t ht j e)
  let κ (m : ℕ) := ∑ i : Fin 3, ∑ j ∈ range (m+1),a i (j+1)
  let B₀ (m : ℕ) := ∑ j ∈ range (m+1),b j
  let G₀ (m : ℕ) := ∑ j ∈ range (m+1),f j
  let Q (m : ℕ) := ((seedWordPartial 1 m (fun j => x (j.map axis))+G₀ m*T)*
      Real.exp ((S.energyGrowth+B₀ m)*T))/seedGevreyWeight (Real.exp (-κ m*T)) m
  have hQ (m : ℕ) : 0 ≤ Q m := by
    apply div_nonneg
    · apply mul_nonneg _ (Real.exp_nonneg _)
      apply add_nonneg
      · exact Finset.sum_nonneg fun _ _ => mul_nonneg
          (OpenAIWord.weight_pos zero_lt_one _).le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      · exact mul_nonneg (Finset.sum_nonneg fun j _ => hf j) hT
    · exact (OpenAIWord.weight_pos (Real.exp_pos _) _).le
  have hBound (n : ℕ) (l : List (Fin 3)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖J n (l.map axis) t‖ ≤ Q l.length := by
    have hInit : seedWordPartial 1 l.length (fun k => J n (k.map axis) 0) ≤
        seedWordPartial 1 l.length (fun k => x (k.map axis)) := by
      apply seedWordPartial_le_of_pointwise_norm_le zero_lt_one
      intro k
      rw [hJ₀]
      exact spatialMollifier_norm_apply_le n _
    have hInt : (∫ _ in 0..T, G₀ l.length) = G₀ l.length*T := by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
    have h := S.regularised_spatialJet_terminal_bound l.length n A B F (J n)
      (fun s _ j e => hJw n s j e) a b (fun _ => G₀ l.length) ha hb continuous_const
      (fun _ _ => Finset.sum_nonneg fun m _ => hf m)
      (fun s hs i m _ => hAn s hs i m) (fun s hs m _ => hBn s hs m)
      (fun s hs => Finset.sum_le_sum fun m _ => hFn s hs m)
      hInit (fun j s _ hs => hD n j s hs) l t le_rfl ht
    simpa only [Q,hInt,κ,B₀] using h
  obtain ⟨C,hC,hScale⟩ := S.exists_regularised_scale_budget (fun s i => B s [axis i]) F
    (by intro s hs i u v h; simpa only [hB₀] using hB s hs [] (axis i) h)
    (fun s hs i => hF s hs [] (axis i)) J (fun n s _ l i => hJw n s l (axis i))
    (hb 1) (hQ 0) (hQ 1) (hQ 2) (hf 1)
    (fun s hs i => (norm_single_word_le (fun l => B s (l.map axis)) [i]).trans (hBn s hs 1))
    (fun n s hs => hBound n [] s hs) (fun n s hs i => hBound n [i] s hs)
    (fun n s hs i j => hBound n [j,i] s hs)
    (fun s hs i => (norm_single_word_le (fun l => F (l.map axis) s) [i]).trans (hFn s hs 1))
  have hCont (n : ℕ) (l : List Space) : ContinuousOn (J n l) (Icc 0 T) :=
    fun t ht => (hD n l t ht).continuousAt.continuousWithinAt
  have hBase (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (J n []) (S.regularised ⊤ n t (J n [] t)+spatialMollifier n (F [] t)) t := by
    simpa only [R,spatialWeakCommutator_nil,Finset.sum_const_zero,zero_add] using hD n [] t ht
  obtain ⟨V,hlim,hV₀,hWV,hVt⟩ := S.exists_regularised_strong_solution hT hC (F []) hFc
    J x (fun i => hx [] (axis i)) hJ₀ hCont (fun n s _ l i => hJw n s l (axis i)) Q hQ hBound hBase hScale
  exact ⟨J,V,hJ₀,hJw,hD,hV₀,hWV,hVt,
    fun n l => ⟨fun t => J n (l.map axis) t,continuousOn_iff_continuous_restrict.mp (hCont n (l.map axis))⟩,
    fun _ _ _ => rfl,hlim⟩

end ChaplyginBlowup.SymmetricSlabCoefficients
