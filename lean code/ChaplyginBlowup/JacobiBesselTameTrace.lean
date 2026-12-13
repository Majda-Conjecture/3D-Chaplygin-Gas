import ChaplyginBlowup.AcousticJacobiBesselTraceBound
import ChaplyginBlowup.WeakMultiplierTameNorm

/-! The gained Jacobi source uses the highest background norm only
on a fixed low norm of the acoustic field. The nondecaying weight
coefficient uses uniform derivatives instead. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap Filter
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz
open Sobolev (besselGradientL2 besselHessianL2)

local notation "CSpatialL2" => Sobolev.SpatialL2

set_option maxHeartbeats 20000000 in
theorem exists_jacobiBesselValue_tameTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ ℂ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T a R : ℝ} (hT : 0 ≤ T) {v : SpaceTime → Space} (i : Fin 3) {b m : ℕ}
      (hb : 4 ≤ b)
      (U : Bool × Fin 3 → Trace T CSpatialL2)
      (V : Bool × Fin 3 → List Space → Trace T CSpatialL2)
      (G : List Space → Trace T ScalarL2),
    (∀ j t, HasSpatialWeakDerivativesTo m (fun l => V j l t)) →
    (∀ j t, V j [] t = besselGradientL2 j.2 (U j t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => G l t)) →
    (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        ((besselGradientL2 j.2 (U j t)) x).re) →
    (∀ j, U j (leftEndpoint hT) = 0) →
    let Q (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    let Q₀ (j : Bool × Fin 3) (x : Space) :=
      (if j.1 then 0 else conjugatingLogGradient a R x i) • ContinuousLinearMap.id ℝ ℂ
    let q (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (l : List Space) :=
      orderedDerivative l (fun x => hilbertOperatorEntries B (Q j t x-Q₀ j x))
    ∀ (hQ : ∀ j t, ContDiff ℝ ∞ (Q j t)) (hQ₀ : ∀ j, ContDiff ℝ ∞ (Q₀ j))
      (s s₀ : Bool × Fin 3 → List Space → ℝ)
      (hs : ∀ j t l x, ‖orderedDerivative l (Q j t) x‖ ≤ s j l)
      (hs₀ : ∀ j l x, ‖orderedDerivative l (Q₀ j) x‖ ≤ s₀ j l),
    ∀ {S D A₀ A₁ U₀ U₁ : ℝ}, 0 ≤ S → 0 ≤ D → 0 < A₀ → 0 ≤ A₁ → 0 ≤ U₀ → 0 ≤ U₁ →
      (∀ j (l : List (Fin 3)), l.length ≤ b → s j (l.map axis) ≤ S) →
      (∀ j (l : List (Fin 3)), l ≠ [] → l.length ≤ m → s₀ j (l.map axis) ≤ D) →
      (∀ j t (l : List Space), l.length ≤ m → MemLp (q j t l) 2 (volume : Measure Space)) →
      (∀ j t (l : List (Fin 3)), l.length ≤ b → lpNorm (q j t (l.map axis)) 2 volume ≤ A₀) →
      (∀ j t (l : List (Fin 3)), l.length ≤ m → lpNorm (q j t (l.map axis)) 2 volume ≤ A₁) →
      (∀ j t k, k ≤ b → spatialWordMaximum (fun l => V j l t) k ≤ U₀) →
      (∀ j t k, k ≤ m → spatialWordMaximum (fun l => V j l t) k ≤ U₁) →
    let P := Complex.ofRealCLM.compLpL 2 (volume : Measure Space)
    let L := Complex.reCLM.compLpL 2 (volume : Measure Space)
    let M := 6*(S*U₁+(2:ℝ)^m*(C*(A₁*U₀+A₀*U₁)+(S+D)*U₁))
    ∃ F : Trace T CSpatialL2, G [] (leftEndpoint hT) = 0 ∧
      (∀ t, Sobolev.IsWeightedTransform m (P (G [] t)) (F t)) ∧
      ‖F‖ ≤ (2:ℝ)^m*(‖P‖*(‖L‖*M)) ∧
      ∀ J : List (Fin 3), J.length ≤ m → ‖G (J.map axis)‖ ≤ ‖L‖*M := by
  obtain ⟨K,hK,hTame⟩ := exists_tame_orderedSpatialMultiplier_commutator_norm B
  let C := K*(‖hilbertMatrixAction B‖+1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro T a R hT v i b m hb U V G hV hV₀ hG hG₀ hU₀x Q Q₀ q hQ hQ₀ s s₀ hs hs₀
    S D A₀ A₁ U₀ U₁ hS hD hA₀ hA₁ hU₀ hU₁ hS' hD' hMem hLow hHigh hVLow hVHigh P L M
  let X := C*(A₁*U₀+A₀*U₁)+(S+D)*U₁
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hM : 0 ≤ M := by change 0 ≤ 6*(S*U₁+(2:ℝ)^m*X); positivity
  have hControl (t : Icc (0:ℝ) T) (J : List (Fin 3)) (hJ : J.length ≤ m) :
      ∑ j : Bool × Fin 3, (s j [] * ‖V j (J.map axis) t‖ +
        ‖spatialWeakCommutator (spatialOrderedMultiplier (hQ j t) (s j) (hs j t))
          (fun l => V j l t) (J.map axis)‖) ≤ M := by
    have hBound (j : Bool × Fin 3) :
        s j [] * ‖V j (J.map axis) t‖ +
          ‖spatialWeakCommutator (spatialOrderedMultiplier (hQ j t) (s j) (hs j t))
            (fun l => V j l t) (J.map axis)‖ ≤ S*U₁+(2:ℝ)^m*X := by
      let W (l : List Space) := V j l t
      let A := spatialOrderedMultiplier (hQ j t) (s j) (hs j t)
      have hWord : ‖W (J.map axis)‖ ≤ U₁ := by
        have h := norm_weakWord_le_maximum W J.get
        rw [List.ofFn_get] at h
        exact h.trans (hVHigh j t _ hJ)
      refine add_le_add (mul_le_mul (hS' j [] (Nat.zero_le b)) hWord (norm_nonneg _) hS) ?_
      have hComm : ‖spatialWeakCommutator A W (J.map axis)‖ ≤ (2:ℝ)^J.length*X := by
        by_cases hJB : J.length ≤ b
        · refine (norm_spatialWeakCommutator_le_of_operatorBound A W J hS hU₁
            (fun j' _ hj' => (spatialOrderedMultiplier_norm_le (hQ j t) (s j) (hs j t) _).trans
              (hS' j j' (hj'.trans hJB))) (fun k hk => hVHigh j t k (hk.le.trans hJ))).trans ?_
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp only [X]
          calc
            _ ≤ (S+D)*U₁ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hU₁
            _ ≤ _ := le_add_of_nonneg_left (by positivity)
        · have hbJ : b < J.length := Nat.lt_of_not_ge hJB
          have hCommε {ε : ℝ} (hε : 0 < ε) :
              ‖spatialWeakCommutator A W (J.map axis)‖ ≤
                (2:ℝ)^J.length*(K*‖hilbertMatrixAction B‖*max (A₁*(U₀+ε)) (A₀*U₁))+
                  (2:ℝ)^J.length*D*U₁ :=
            hTame J b hb hbJ (hQ j t) (s j) (hs j t) (Q₀ j) (hQ₀ j) (s₀ j) (hs₀ j) W
              (fun l e hl => hV j t l e (by omega)) (fun l hl => hMem j t l (hl.trans hJ))
              hA₀ (add_pos_of_nonneg_of_pos hU₀ hε) (hLow j t)
              (fun k hk => (hVLow j t k hk).trans (le_add_of_nonneg_right hε.le))
              (fun l hl => hHigh j t l (hl.trans hJ))
              (fun k hk => hVHigh j t k (by omega)) hD
              (fun l hl hlen => hD' j l hl (hlen.trans hJ))
          let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
          have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          have hLim : Tendsto (fun n => A₁*(U₀+ε n)) atTop (𝓝 (A₁*U₀)) := by
            simpa only [add_zero] using ((tendsto_const_nhds (x := U₀)).add hε).const_mul A₁
          have hLim' := ((hLim.max (tendsto_const_nhds (x := A₀*U₁))).const_mul
            ((2:ℝ)^J.length*(K*‖hilbertMatrixAction B‖))).add
            (tendsto_const_nhds (x := (2:ℝ)^J.length*D*U₁))
          have hE := ge_of_tendsto' hLim' (fun n => by
            simpa only [mul_assoc] using hCommε (show 0 < ε n by dsimp only [ε]; positivity))
          refine hE.trans ?_
          have hMax : max (A₁*U₀) (A₀*U₁) ≤ A₁*U₀+A₀*U₁ :=
            max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
          have hC' : K*‖hilbertMatrixAction B‖ ≤ C :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le
          have hD'' : D*U₁ ≤ (S+D)*U₁ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hS) hU₁
          calc
            _ = (2:ℝ)^J.length*((K*‖hilbertMatrixAction B‖)*
                  max (A₁*U₀) (A₀*U₁)+D*U₁) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul hC' hMax (by positivity) hC.le) hD'') (by positivity)
      exact hComm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hJ) hX)
    refine (Finset.sum_le_sum fun j _ => hBound j).trans_eq ?_
    change (∑ _ : Bool × Fin 3, (S*U₁+(2:ℝ)^m*X)) = 6*(S*U₁+(2:ℝ)^m*X)
    norm_num [nsmul_eq_mul] <;> ring
  obtain ⟨F,hZero,hTrafo,hF⟩ := exists_jacobiBesselValue_weightedTrace_of_commutators hT hM i m U V G
    hV hV₀ hG hG₀ hU₀x hQ s hs hControl
  refine ⟨F,hZero,hTrafo,hF,?_⟩
  intro J hJ
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) hM)).mpr
  intro t
  have hLen : (J.map axis).length ≤ m := by simpa only [List.length_map] using hJ
  exact (norm_jacobiBesselValue_word_le_of_commutators i m (fun j => U j t)
    (fun j l => V j l t) (fun j => hV j t) (fun j => hV₀ j t) (fun l => G l t) (hG t) (hG₀ t)
    (fun j => hQ j t) s (fun j => hs j t) (J.map axis) hLen).trans
      (mul_le_mul_of_nonneg_left (hControl t J hJ) (norm_nonneg _))

set_option maxHeartbeats 15000000 in
/-- The actual value-source formula requires one fewer derivative of the
sound and acoustic velocity, including for the quantitative trace bound. -/
theorem exists_jacobiBesselValue_tameTrace_from_predecessor {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ ℂ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ {T a R : ℝ} (hT : 0 ≤ T) {v : SpaceTime → Space} (i : Fin 3)
      {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ (U : Bool × Fin 3 → List Space → Trace T CSpatialL2)
      (G : List Space → Trace T ScalarL2),
    (∀ j t, HasSpatialWeakDerivativesTo m (fun l => U j l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => G l t)) →
    (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), G [] t x =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        ((besselGradientL2 j.2 (U j [] t)) x).re) →
    (∀ j, U j [] (leftEndpoint hT) = 0) →
    let Q (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      jacobiBesselValueCoefficient a R v i j (t,x) • ContinuousLinearMap.id ℝ ℂ
    let Q₀ (j : Bool × Fin 3) (x : Space) :=
      (if j.1 then 0 else conjugatingLogGradient a R x i) • ContinuousLinearMap.id ℝ ℂ
    let q (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (l : List Space) :=
      orderedDerivative l (fun x => hilbertOperatorEntries B (Q j t x-Q₀ j x))
    ∀ (hQ : ∀ j t, ContDiff ℝ ∞ (Q j t)) (hQ₀ : ∀ j, ContDiff ℝ ∞ (Q₀ j))
      (s s₀ : Bool × Fin 3 → List Space → ℝ)
      (hs : ∀ j t l x, ‖orderedDerivative l (Q j t) x‖ ≤ s j l)
      (hs₀ : ∀ j l x, ‖orderedDerivative l (Q₀ j) x‖ ≤ s₀ j l),
    ∀ {S D A₀ A₁ U₀ U₁ : ℝ}, 0 ≤ S → 0 ≤ D → 0 < A₀ → 0 ≤ A₁ → 0 ≤ U₀ → 0 ≤ U₁ →
      (∀ j (l : List (Fin 3)), l.length ≤ b → s j (l.map axis) ≤ S) →
      (∀ j (l : List (Fin 3)), l ≠ [] → l.length ≤ m+1 → s₀ j (l.map axis) ≤ D) →
      (∀ j t (l : List Space), l.length ≤ m+1 → MemLp (q j t l) 2 (volume : Measure Space)) →
      (∀ j t (l : List (Fin 3)), l.length ≤ b → lpNorm (q j t (l.map axis)) 2 volume ≤ A₀) →
      (∀ j t (l : List (Fin 3)), l.length ≤ m+1 → lpNorm (q j t (l.map axis)) 2 volume ≤ A₁) →
      (∀ j t k, k ≤ b → spatialWordMaximum (fun l => U j l t) k ≤ U₀) →
      (∀ j t k, k ≤ m → spatialWordMaximum (fun l => U j l t) k ≤ U₁) →
    G [] (leftEndpoint hT) = 0 ∧
    ∀ J : List (Fin 3), J.length ≤ m+1 →
      ‖G (J.map axis)‖ ≤ K*(S*U₁+(2:ℝ)^(m+1)*(C*(A₁*U₀+A₀*U₁)+(S+D)*U₁)) := by
  obtain ⟨C,hC,hTame⟩ := exists_jacobiBesselValue_tameTrace B
  let c (i : Fin 3) := max ‖besselGradientL2 i‖ (∑ j : Fin 3, ‖besselHessianL2 j i‖)
  let K := 1+∑ i,c i
  let L := Complex.reCLM.compLpL 2 (volume : Measure Space)
  have hc (i : Fin 3) : 0 ≤ c i := (norm_nonneg _).trans (le_max_left _ _)
  have hK : 0 < K := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hc i)
  have hcK (i : Fin 3) : c i ≤ K := (Finset.single_le_sum (fun j _ => hc j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨C,6*(‖L‖+1)*K,hC,by positivity,?_⟩
  intro T a R hT v i b m hb hbm U G hU hG hG₀ h₀ Q Q₀ q hQ hQ₀ s s₀ hs hs₀
    S D A₀ A₁ U₀ U₁ hS hD hA₀ hA₁ hU₀ hU₁ hS' hD' hMem hLow hHigh hULow hUHigh
  choose V hV hV₀ _ hBound using fun j : Bool × Fin 3 =>
    exists_besselGradientTrace_wordMaximum hT m j.2 (U j) (hU j) (h₀ j)
  have hCap (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (k : ℕ) (hk : k ≤ m+1)
      {F : ℝ} (hF : 0 ≤ F) (hUF : spatialWordMaximum (fun l => U j l t) (min k m) ≤ F) :
      spatialWordMaximum (fun l => V j l t) k ≤ K*F :=
    (hBound j t k hk).trans (mul_le_mul (hcK j.2) hUF (spatialWordMaximum_nonneg _ _) hK.le)
  have hVL (j : Bool × Fin 3) (t : Icc (0:ℝ) T) (k : ℕ) (hk : k ≤ b) :
      spatialWordMaximum (fun l => V j l t) k ≤ K*U₀ := by
    have hkm := hk.trans hbm
    apply hCap j t k (hkm.trans (Nat.le_succ _)) hU₀
    rw [min_eq_left hkm]
    exact hULow j t k hk
  obtain ⟨_,hZ,_,_,hNorm⟩ := hTame hT i hb (fun j => U j []) V G hV hV₀ hG hG₀ h₀
    hQ hQ₀ s s₀ hs hs₀ hS hD hA₀ hA₁ (mul_nonneg hK.le hU₀) (mul_nonneg hK.le hU₁)
    hS' hD' hMem hLow hHigh hVL
    (fun j t k hk => hCap j t k hk hU₁ (hUHigh j t _ (min_le_right _ _)))
  refine ⟨hZ,?_⟩
  intro J hJ
  let F := S*U₁+(2:ℝ)^(m+1)*(C*(A₁*U₀+A₀*U₁)+(S+D)*U₁)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  calc
    ‖G (J.map axis)‖ ≤ ‖L‖*(6*(S*(K*U₁)+(2:ℝ)^(m+1)*
        (C*(A₁*(K*U₀)+A₀*(K*U₁))+(S+D)*(K*U₁)))) := hNorm J hJ
    _ = (6*‖L‖*K)*F := by dsimp only [F]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) (by norm_num)) hK.le) hF

end ChaplyginBlowup.Acoustic
